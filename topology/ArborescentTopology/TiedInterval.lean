import ArborescentTopology.RegionDegrees

/-!
# Measuring the winding obstruction by differences between identified parameters
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

variable {ι : Type}

variable {α : Type}

/-- A compact curve obtained from an interval by identifying the indicated pairs. -/
structure Ties (A : Set Boundary) (α : Type) where
  run : I → Boundary
  cont : Continuous run
  covers : Set.range run = A
  l : α → I
  r : α → I
  cross : ∀ i, run (l i) = run (r i)
  enough : ∀ g : I → ℝ, (∀ i, g (l i) = g (r i)) → ∀ u v, run u = run v → g u = g v

variable (T : Ties A α)

theorem Ties.inside (x) : T.run x ∈ A := T.covers.subset (Set.mem_range_self _)

theorem Ties.extend {g : I → ℝ} (a : Continuous g) (b : ∀ i, g (T.l i) = g (T.r i)) :
    ∃ G : Boundary → ℝ, Continuous G ∧ ∀ x, G (T.run x) = g x := by
  have v := IsQuotientMap.of_surjective_continuous Set.rangeFactorization_surjective
    T.cont.rangeFactorization
  obtain ⟨f,c,h⟩ := Graph.factor v a fun x y e => T.enough g b x y (congrArg Subtype.val e)
  obtain ⟨u,d⟩ := ContinuousMap.exists_extension (isCompact_range T.cont).isClosed.isClosedEmbedding_subtypeVal
    (⟨f,c⟩ : C(Set.range T.run,ℝ))
  exact ⟨u,u.continuous,fun x => (DFunLike.congr_fun d (Set.rangeFactorization T.run x)).trans (h x)⟩

theorem Ties.read {f : Boundary → Angle} (a : ContinuousOn f A) :
    ∃ (g : I → ℝ) (v : α → ℤ), Continuous g ∧ (∀ t, phase (g t) = f (T.run t)) ∧
      ∀ i, g (T.l i) = g (T.r i) + 2 * v i := by
  let c : C(I,Angle) := ⟨f ∘ T.run,a.comp_continuous T.cont T.inside⟩
  obtain ⟨z,e⟩ := phase_quotient.surjective (c 0)
  let g := circle_cover.liftPath c z e.symm
  have d (t) : phase (g t) = f (T.run t) :=
    congrFun (circle_cover.liftPath_lifts c z e.symm) t
  have h (i) : phase (g (T.l i)) = phase (g (T.r i)) := by rw [d,d,T.cross]
  choose v u using fun i => phase_iff.mp (h i)
  exact ⟨g,v,g.continuous,d,u⟩

theorem balanced [Fintype ι] {u v : ι → ℝ} {a : ι → ℤ}
    (b : ∀ j, u j = v j + 2 * a j) (k : ι → ℤ) (e : ∑ j, k j * a j = 0) :
    ∑ j, k j • u j = ∑ j, k j • v j := by
  have t : ∑ j, (k j : ℝ) * a j = 0 := by exact_mod_cast e
  have p (j) : k j • u j = k j • v j + 2 * (k j * (a j : ℝ)) := by
    rw [b,zsmul_eq_mul,zsmul_eq_mul]
    ring
  simp only [p,Finset.sum_add_distrib,← Finset.mul_sum,t,mul_zero,add_zero]

include T in
theorem Ties.bound [Fintype ι] [Fintype α] (R : Regions A ι) :
    Fintype.card ι ≤ Fintype.card α := by
  choose g v a b d using fun i => T.read (R.on_set i)
  have f : LinearIndependent ℤ v := by
    refine Fintype.linearIndependent_iff.mpr fun k e => R.independent k ?_
    let u (t : I) := ∑ i, k i • g i t
    have c : Continuous u := continuous_finsetSum _ (fun i _ => (a i).zsmul _)
    have h (j) : u (T.l j) = u (T.r j) := by
      have m := congrFun e j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at m
      exact balanced (a := fun i => v i j) (fun i => d i j) k m
    obtain ⟨G,l,w⟩ := T.extend c h
    refine ⟨G,l,?_⟩
    intro x h
    obtain ⟨t,rfl⟩ := T.covers.symm.subset h
    rw [w]
    change phaseMap (∑ i, k i • g i t) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (map_zsmul phaseMap _ _).trans (congrArg (fun z => k i • z) (b i t))
  simpa only [Module.finrank_pi] using f.fintype_card_le_finrank

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
