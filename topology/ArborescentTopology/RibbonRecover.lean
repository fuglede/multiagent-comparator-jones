import ArborescentTopology.RibbonTurn

/-!
# Recovery of the projected knot polynomial from two closures of the band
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

def closure (C : OpenBand) (s : Bool) :=
  if s then C.positive else C.negative

def Represents (A : Network) (C : OpenBand) (s : Bool) (D : PairData) :=
  Move D.both (closure C s) ∧ ∀ i, Move (D.part i) A

variable {A B : Network} {C D : OpenBand} {U V : PairData} {s : Bool}

theorem Represents.transfer (h : Represents A C s U) (k : Represents B D s V)
    (p : EquivalentValue U V) (t : x ≠ 0) :
    (closure C s).value x * Squared B x = (closure D s).value x * Squared A x := by
  have g := p x t
  rwa [h.1.value t,k.1.value t,PairData.square h.2 t,PairData.square k.2 t] at g

def Tracks (A B : Network) (C D : OpenBand) :=
  ∀ s, ∃ U V, Represents A C s U ∧ Represents B D s V ∧ EquivalentValue U V

theorem Tracks.drop (h : Tracks A B C D) (n) : Agree n (Squared A) (Squared B) := by
  have w (s) : Ratio (n+1) (closure C s).value (closure D s).value (Squared A) (Squared B) := by
    obtain ⟨U,V,a,b,q⟩ := h s
    exact Agree.of_eq _ fun _ t => a.transfer b q t
  have p := w true
  have q := w false
  have t := (Order.factor p (Laurent.inv.pow 2)).sub (Order.factor q (Laurent.id.pow 2))
  apply Agree.symm
  apply Order.cancel ((squared B).sub (squared A)) Laurent.delta (by norm_num [delta])
  apply Order.strip_step (((squared B).sub (squared A)).mul Laurent.delta)
  refine t.congr ?_
  intro x v
  have r := C.skein v
  have s := D.skein v
  simp only [closure,Bool.false_eq_true,ite_true,ite_false]
  linear_combination -(Squared B x)*r + (Squared A x)*s

open Diagram

theorem Tracks.polynomial {n m : ℕ} {K L : Set RoundThree}
    {P : Projection K n} {Q : Projection L m} {a : IsCircle K} {b : IsCircle L}
    (h : Tracks (P.diagram a) (Q.diagram b) C D) :
    P.polynomial a = Q.polynomial b := by
  apply Agree.projection
  intro j
  exact Order.squares (P.diagram a).laurent (Q.diagram b).laurent
    (by rw [projection_one,projection_one];norm_num) (h.drop j)

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
