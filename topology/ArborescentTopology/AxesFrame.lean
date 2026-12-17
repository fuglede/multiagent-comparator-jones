import ArborescentTopology.OrientPass

/-!
# Straightening the two diagonals at a crossing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch

variable {K : Set RoundThree} {n : ℕ}

namespace LocalCrossing

variable {P : Projection K n} {x y : K}

def coord (t : I) := 2*t.val-1

theorem coord_inj : Function.Injective coord := by
  intro s t e
  unfold coord at e
  exact Subtype.ext (by linarith)

theorem coord_half : coord half = 0 := by norm_num [coord,half]

def axis (b : Bool) (t : I) : Plane := if b then (0,coord t) else (coord t,0)

theorem axis_half (b) : axis b half = 0 := by cases b <;> simp [axis,coord_half]

theorem axis_inj (b : Bool) : Function.Injective (axis b) := by
  intro s t e
  cases b
  · exact coord_inj (congrArg Prod.fst e)
  exact coord_inj (congrArg Prod.snd e)

def slant : Plane ≃ₜ Plane where
  toFun p := (p.1+p.2,p.1-p.2)
  invFun p := ((p.1+p.2)/2,(p.1-p.2)/2)
  left_inv p := by apply Prod.ext <;> simp only <;> ring
  right_inv p := by apply Prod.ext <;> simp only <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem slant_axis (b t) : slant (axis b t) = diagonal b t := by
  cases b <;> simp [slant,axis,coord,diagonal,Disk.side]

/-- A plane chart near zero and the two strands running on its axes. -/
structure Frame (P : Projection K n) (x y : K) where
  f : Bool → I → K
  cont : ∀ i, Continuous (f i)
  first : f false half = x
  second : f true half = y
  put : Plane → Boundary
  get : Boundary → Plane
  near : ∀ᶠ u in 𝓝 (0:Plane), get (put u) = u ∧ map put (𝓝 u) = 𝓝 (put u)
  draw : ∀ i t, P.project (f i t) = put (axis i t)
  trace : ∀ i t, get (P.project (f i t)) = axis i t

variable (F : Frame P x y)

theorem Frame.inj (i) : Function.Injective (F.f i) := by
  intro s t e
  apply axis_inj i
  rw [← F.trace,e,F.trace]

theorem Frame.center : F.put 0 = P.project x := by
  exact ((congrArg F.put (axis_half false)).symm.trans (F.draw _ _).symm).trans
    (congrArg P.project F.first)

theorem frame (P : Projection K n) (j : LocalCrossing K (view x.val)) :
    ∃ a b : K, a ≠ b ∧ P.project a = P.project x ∧ P.project b = P.project x ∧
      Nonempty (Frame P a b) := by
  obtain ⟨m,H,u,o,d,c,l⟩ := j
  let f (i t) : K := ⟨u i t,(l i t).1.1⟩
  let p := P.project x
  have v : (direction p).val = view x.val := P.project_view x
  have b : (direction p).val.2 ≠ 0 := by rwa [v]
  obtain ⟨g,h,w⟩ := chart p b
  let L := slant.trans H
  have k (i t) : read (P.project (f i t)) = L (axis i t) := by
    change (direction (P.project (f i t))).val.1 = H (slant _)
    rw [P.project_view,slant_axis]
    exact (l i t).2
  have r (i t) : P.project (f i t) ∈ side (direction p).val.2 := by
    change 0 ≤ (direction (P.project (f i t))).val.2 * (direction p).val.2
    rw [P.project_view,v]
    exact (l i t).1.2
  have z : L 0 = read p := by
    change H (slant (0,0)) = (direction p).val.1
    simp [slant,v,o]
  have same (i) : P.project (f i half) = P.project x :=
    side_inj b (r _ _) (show 0 ≤ (direction p).val.2 * (direction p).val.2 from mul_self_nonneg _)
      (by rw [k,axis_half,z])
  refine ⟨_,_,fun e => d (congrArg Subtype.val e),same false,same true,⟨f,
    fun i => (c i).subtype_mk _,rfl,rfl,g ∘ L,L.symm ∘ read,?_,?_,?_⟩⟩
  · rw [← z] at w
    filter_upwards [L.continuous.continuousAt.eventually w] with u a
    simp only [Function.comp_apply,a.1,Homeomorph.symm_apply_apply,← map_map,L.map_nhds_eq,a.2,and_self]
  · intro i t
    rw [Function.comp_apply,← k,h _ (r _ _)]
  intro i t
  rw [Function.comp_apply,k,Homeomorph.symm_apply_apply]

end LocalCrossing

end Jones.Arborescent.Pillow.Geometry.Screen
