import ArborescentTopology.RibbonParity

/-!
# The two clasp resolutions cannot be interchanged in the comparison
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

variable {A B : Network} {C D : OpenBand} {U V : PairData} {s t : Bool}

def Matched (A B : Network) (C D : OpenBand) (s t : Bool) :=
  ∃ U V, Represents A C s U ∧ Represents B D t V ∧ EquivalentValue U V

theorem Matched.equal (p : Matched A B C D s t) (u : x ≠ 0) :
    (closure C s).value x * Squared B x = (closure D t).value x * Squared A x := by
  obtain ⟨_,_,h,k,q⟩ := p
  have g := q x u
  rwa [h.1.value u,k.1.value u,PairData.square h.2 u,PairData.square k.2 u] at g

theorem Matched.squares (p : Matched A B C D s t) :
    Squared A 1 = 4 ∧ Squared B 1 = 4 := by
  obtain ⟨U,V,h,k,_⟩ := p
  rw [← PairData.square h.2 one_ne_zero,← PairData.square k.2 one_ne_zero]
  norm_num [PairData.denom,U.knot,V.knot]

theorem OpenBand.same_one (C : OpenBand) : C.positive.value 1 = C.negative.value 1 := by
  have g := C.skein one_ne_zero
  norm_num at g
  exact sub_eq_zero.mp g

theorem no_swap (p : Matched A B C D true false) (q : Matched A B C D false true) : False := by
  let f (x : ℝ) :=
    (C.positive.value x+C.negative.value x)*Squared B x - (Squared B x+Squared A x)
  have l : Laurent f := ((C.positive.laurent.add C.negative.laurent).mul
    (squared B)).sub ((squared B).add (squared A))
  have g : Order 1 (fun x => f x * delta x) := by
    apply Order.strip_step (l.mul Laurent.delta)
    apply (Order.zero 2).congr
    intro x h
    have r := p.equal h
    have u := q.equal h
    simp only [closure,Bool.false_eq_true,ite_true,ite_false] at r u
    dsimp only [f]
    have v := C.skein h
    have w := D.skein h
    unfold delta at *
    linear_combination Squared B x*v + Squared A x*w + x⁻¹^2*u - x^2*r
  have m := (Order.cancel l Laurent.delta (by norm_num [delta]) g).vanish (by decide)
  unfold f at m
  rw [p.squares.1,p.squares.2,← C.same_one] at m
  exact C.nonunit (by linarith)

theorem aligned (p : (Matched A B C D false false ∧ Matched A B C D true true) ∨
    (Matched A B C D true false ∧ Matched A B C D false true)) : Tracks A B C D := by
  rcases p with ⟨l,r⟩|⟨l,r⟩
  · intro s
    cases s
    · exact l
    exact r
  exact (no_swap l r).elim

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
