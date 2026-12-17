import ArborescentTopology.BoardPatch

/-!
# Classifying the local coincidences of the projected tubular chart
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

variable {n m : ℕ}

open Patch CircuitOrder

open Cabling Cabling.Twists

variable {R : Route n} {u : Visit n → ℝ} {a d r : ℝ} {c : Fin (m+1) → ℝ}

variable {i j : Visit n} {b e : Bool}

variable {s : Fin n → Bool} {t : Fin (m+1) → Bool} {A : Frame} {w : Space}

variable {x y : ℝ} {z z' : Angle} {p q : Normal} {P : Plane} {h l : ℝ}

def Meeting (u : Visit n → ℝ) (z z' : Angle) :=
  ∃ i, z = phase (u (i,false)) ∧ z' = phase (u (i,true))

/-- The diagonal has one planar coordinate transverse to the strand.
The height in the normal disk is invisible in this projection. -/
def ParallelAt (A : Frame) (z : Angle) :=
  ∀ᶠ v : Normal × Normal in 𝓝 ((z,0),(z,0)),
    (A.place v.1).1 = (A.place v.2).1 → v.1.1 = v.2.1 ∧ v.1.2.1 = v.2.2.1

structure Board (A : Frame) (u : Visit n → ℝ) (s : Fin n → Bool) : Prop where
  proj : ∀ z z', (A.axis z).1 = (A.axis z').1 → z = z' ∨ Meeting u z z' ∨ Meeting u z' z
  parallel : ∀ z, ParallelAt A z
  patch : ∀ i, PatchAt A (u (i,false)) (u (i,true)) (s i)

def CrossPair (u : Visit n → ℝ) (p q : Normal) :=
  ∃ i, SquareAt (u (i,false)) (u (i,true)) p q

def Valid (A : Frame) (u : Visit n → ℝ) (p q : Normal) :=
  (A.place p).1 = (A.place q).1 →
    (p.1 = q.1 ∧ p.2.1 = q.2.1) ∨ CrossPair u p q ∨ CrossPair u q p

theorem Board.near (g : Board A u s) (z z' : Angle) :
    ∀ᶠ v : Normal × Normal in 𝓝 ((z,0),(z',0)), Valid A u v.1 v.2 := by
  by_cases t : (A.axis z).1 = (A.axis z').1
  · rcases g.proj _ _ t with rfl|⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
    · exact (g.parallel z).mono fun _ e q => .inl (e q)
    · exact (g.patch i).square.mono fun _ e q => .inr (.inl ⟨i,e q⟩)
    have k : Continuous (Prod.swap (α:=Normal) (β:=Normal)) := continuous_swap
    filter_upwards [k.continuousAt.eventually (g.patch i).square] with v e q
    exact .inr (.inr ⟨i,e q.symm⟩)
  let f (v : Normal × Normal) := (A.place v.1).1 - (A.place v.2).1
  have b : Continuous f :=
    (A.embedding.continuous.fst.comp continuous_fst).sub
      (A.embedding.continuous.fst.comp continuous_snd)
  have w : f ((z,0),(z',0)) ≠ 0 := sub_ne_zero.mpr t
  exact (b.continuousAt.eventually_ne w).mono fun _ e q => (e (sub_eq_zero.mpr q)).elim

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
