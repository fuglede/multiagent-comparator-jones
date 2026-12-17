import ArborescentTopology.CableSites

/-!
# Each separate side of a band reads the original signed circuit
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set
open scoped Classical

namespace Bracket
namespace Model
namespace Ribbon

variable {x : ℝ} {α ι κ : Type}

open Sum Sampling

open Patch CircuitOrder

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {s : Fin n → Bool}
    {f : Visit n → Source} {b : Bool}

variable {D : Sampling.Plan (Event n m)} {g : Event n m × Bool → Source}
    {k : Event n m → Bool}

def Places.identify (h : Places D g k) (b : Bool) : Fin n ≃ D.Retained {b} :=
  Equiv.ofBijective (fun i => ⟨diag b i,(h.keep _ b).mpr ⟨i,rfl⟩⟩) (by
    constructor
    · intro i j w
      exact congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val w))
    intro a
    obtain ⟨j,t⟩ := (h.keep _ b).mp a.prop
    exact ⟨j,Subtype.ext t.symm⟩)

theorem Places.diag_marks (h : Places D g k) (b : Bool) :
    paths g b = D.paired {b} ∘ label (h.identify b) := by
  funext v
  change g (diag b v.1,v.2) = D.atMark (diag b v.1,v.2 ^^ !(D.positive (diag b v.1)))
  rw [h.diagonal,h.shape]
  simp [Sampling.sides]

theorem Places.part (h : Places D g k) (b : Bool)
    (w : ∀ i, D.signAt (diag b i) = s i) (q : Runs (paths g b) b π) :
    Move (D.pair.part b) (core π s) := by
  have t := h.diag_marks b
  have u : Function.Injective (paths g b) := by
    rw [t]
    exact (D.paired_inj _).comp (label _).injective
  have e : D.pair.part b = gauss {b} (D.paired {b}) (fun i => D.signAt i.val) := by
    unfold Sampling.Plan.pair Sampling.Plan.networkAt
    dsimp only
    congr 1
    exact Subsingleton.elim _ _
  rw [e]
  refine Move.trans (Move.symm ?_) (q.single u s)
  refine gauss_move (e:=h.identify b) (c:=s) (r:=fun i => D.signAt i.val)
    {b} ?_ u (D.paired_inj _) (fun i => (w i).symm)
  rw [t]
  exact ⟨fun _ => rfl,fun _ _ _ _ _ => Iff.rfl⟩

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
