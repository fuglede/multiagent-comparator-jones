import ArborescentTopology.SeamLoops

/-!
# Normal forms for all torus and annulus loops and their exterior windings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch
open _root_.Path.Homotopic.Quotient

attribute [local instance] Branched.two_pos

theorem torus_word (i : Bool) (p : FundamentalGroup Torus (side i start)) :
    ∃ a b : ℤ, p = horizontal i ^ a * vertical i ^ b := by
  obtain ⟨c,h,r⟩ := Row.realize ((1,0) : ℤ × ℤ) (0,1)
  let d := evaluate h _ (classOf p)
  refine ⟨d.1,d.2,torus_injective _ (basis_injective h r _ ?_)⟩
  rw [class_mul,class_zpow,class_zpow,map_add,map_zsmul,map_zsmul,
    horizontal_value h r,vertical_value h r]
  change d = _
  ext <;> simp

theorem torus_free (i : Bool) {a b : ℤ} (e : horizontal i ^ a * vertical i ^ b = 1) :
    a = 0 ∧ b = 0 := by
  obtain ⟨c,h,r⟩ := Row.realize ((1,0) : ℤ × ℤ) (0,1)
  have f := congrArg (fun p => evaluate h _ (classOf p)) e
  simp only [class_mul,class_zpow,map_add,map_zsmul,horizontal_value h r,vertical_value h r,
    class_one,map_zero] at f
  simpa using Prod.mk.inj (show (a,b) = (0,0) by simpa [Prod.ext_iff] using f)

theorem annulus_word (p : FundamentalGroup Tube start) : ∃ k : ℤ, p = circle ^ k := by
  obtain ⟨a,b,t⟩ := torus_word false (FundamentalGroup.map (side false) start p)
  obtain ⟨c,h,r⟩ := Row.realize (1 : ℤ) 0
  have v : evaluate h _ (classOf (FundamentalGroup.map (side false) start p)) = 0 := by
    rw [evaluate_class]
    exact (integral_pull (h.pullback (side false).continuous) p.toPath h (side false) rfl).symm.trans
      ((r.belt_period false).zero.vanish _ _)
  rw [t,class_mul,class_zpow,class_zpow,map_add,map_zsmul,map_zsmul,
    horizontal_value h r,vertical_value h r] at v
  have m : a = 0 := by simpa using v
  rw [m,zpow_zero,one_mul,vertical,← map_zpow] at t
  exact ⟨b,belt_injective false _ t⟩

variable {X : Type} [TopologicalSpace X] {i : Torus → X} {v : V}

/-- Every primitive profile gives an integral character of the actual
exterior, with fixed values on the two explicit loops. -/
theorem exterior_winding (p : Profile i v) (k : Continuous i) (j : Bool) :
    ∃ w : First X (i (side j start)) →+ ℤ,
      w (classOf (FundamentalGroup.map ⟨i,k⟩ _ (horizontal j))) = -v.p ∧
      w (classOf (FundamentalGroup.map ⟨i,k⟩ _ (vertical j))) = v.q := by
  obtain ⟨c,h,u⟩ := p.extend (1 : ℤ)
  refine ⟨evaluate h _,?_⟩
  rw [← induced_class k,← induced_class k,evaluate_induced,evaluate_induced,
    horizontal_value _ u,vertical_value _ u]
  simp

theorem annulus_injective (p : Profile i v) (k : Continuous i) (a : v.q ≠ 0) (j : Bool) :
    Injects (k.comp (belt_embedding j).continuous) := by
  have := tube_extension.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Tube)
  apply injects_at start
  apply (injective_iff_map_eq_one _).mpr
  intro t d
  obtain ⟨b,rfl⟩ := annulus_word t
  obtain ⟨w,_,y⟩ := exterior_winding p k j
  rw [map_zpow] at d
  have m : (FundamentalGroup.map ⟨i,k⟩ _ (vertical j)) ^ b = 1 := d
  have e := congrArg (fun z => w (classOf z)) m
  simp only [class_zpow,map_zsmul,y,class_one,map_zero,zsmul_eq_mul,Int.cast_id] at e
  rw [(mul_eq_zero.mp e).resolve_right a,zpow_zero]

end Jones.Arborescent.Pillow.Geometry.Holonomy
