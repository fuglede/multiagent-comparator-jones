import ArborescentTopology.Coherent

/-!
# Every circulation is a difference of region potentials
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical
open Module

variable {n : ℕ} {R : Type} {π : Equiv.Perm (Visit n)} {v : Visit n}

/-- Flow conservation, indexed by the outgoing visits. -/
def Balanced (π : Equiv.Perm (Visit n)) (x : Visit n → ℚ) :=
  ∀ i, x (i,false) + x (i,true) = x (π.symm (i,false)) + x (π.symm (i,true))

namespace PlanarData

variable (B : PlanarData π R) (c : Fin n → Bool)

def graph : Digraph R (Visit n) where
  tail v := (reverse (c v.1) (B.arm v true)).1
  head v := (reverse (c v.1) (B.arm v true)).2
  connected U k := by
    have d (v) : ((B.arm v true).1 ∈ U) = ((B.arm v true).2 ∈ U) := by
      have t := k v
      cases h : c v.1 <;> simp only [h,reverse,ite_true,ite_false,Bool.false_eq_true] at t
      · exact propext t
      exact propext t.symm
    rintro ⟨x,q⟩
    exact Set.eq_univ_of_forall (fun y => (B.constant (· ∈ U) d x y) ▸ q)

def changeSign (x : Visit n → ℚ) (v : Visit n) := adjust (c v.1) (x v)

variable {B c}

theorem Coherent.incoming (h : B.Coherent c) (x : Visit n → ℚ) (v : Visit n) :
    B.incoming (changeSign c x) v = adjust (c v.1) (x (π.symm v)) := by
  obtain ⟨w,rfl⟩ := π.surjective v
  rw [PlanarData.incoming,π.symm_apply_apply,changeSign,h w]
  cases B.twist w <;> cases c (π w).1 <;> simp [adjust]

theorem Coherent.at_end (h : B.Coherent c) (v : Visit n) :
    ((B.graph c).tail (π.symm v),(B.graph c).head (π.symm v)) =
      reverse (c v.1) (B.arm v false) := by
  obtain ⟨w,rfl⟩ := π.surjective v
  rw [π.symm_apply_apply,B.align]
  change reverse (c w.1) _ = _
  rw [h w]
  cases B.twist w <;> cases c (π w).1 <;> rfl

theorem Coherent.kernel (h : B.Coherent c) {x : Visit n → ℚ} (a : Balanced π x) :
    changeSign c x ∈ LinearMap.ker B.boundary := by
  apply LinearMap.mem_ker.mpr
  ext i
  change changeSign c x (i,false) + changeSign c x (i,true) -
    (B.incoming _ _ + B.incoming _ _) = 0
  rw [h.incoming,h.incoming]
  simp only [changeSign]
  cases c i <;> simp [adjust,a i]
  linarith [a i]

theorem Coherent.potential (h : B.Coherent c) (z : 0 < n) {x : Visit n → ℚ}
    (a : Balanced π x) : ∃ f : R → ℚ,
      ∀ v, f ((B.graph c).head v) - f ((B.graph c).tail v) = x v := by
  obtain ⟨f,t⟩ := (show changeSign c x ∈ LinearMap.range B.gradient by
    rw [B.exact ⟨0,z⟩];exact h.kernel a)
  refine ⟨f,fun v => ?_⟩
  have d : f (B.arm v true).2 - f (B.arm v true).1 = adjust (c v.1) (x v) := congrFun t v
  cases b : c v.1 <;> simp [b,graph,adjust,reverse] at d ⊢ <;> linarith

end PlanarData

end Jones.Arborescent.Pillow.Geometry.Screen
