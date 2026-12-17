import ArborescentTopology.WindowInduction

/-!
# Reduction of the switch rule at every order to a single gathered arc
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

variable {N : ℕ} {P Q : Index N → Space} {i j : Index N} {t u : I} {d : ℝ}

open Screen.Bracket Screen.Bracket.Model

variable {S : Set Bool} {b : Bool}

variable {s : Axis} {C : Index N → Space} {ρ : ℝ} {n : ℕ} {k l : Index N}

variable {W V : Set (Index N)} {a : Cell N} {c f : Cell N → Bool} {L : List (Cell N)}

variable {R A : Index N → Space} {B : Set Space} {r : Axis}

variable [NeZero N] {v : 1 < N} {m d₀ : ℕ} {R₀ a₀ : ℝ}

theorem NestedAt.covered_changes (h : NestedAt C ρ i (m+1))
    (p : Around C ρ A) (z : SealedWindows v) : CoveredChanges (m+1) v C ρ i p.1 :=
  Shells.descend h p z (V:=univ) (fun _ _ => mem_univ _)
    (B:=univ) ⟨p.1,fun _ _ => mem_univ _⟩ (subset_univ _)
    (stable_zero _ _ _ _ _) le_rfl

omit [NeZero N] in
theorem ChangesIn.update (h : ChangesIn P W c) (u : InnerSite W a) (b) :
    ChangesIn P W (Function.update c a b) := by
  intro k l t r
  have g : (k,l) ≠ a := by rintro rfl;exact r u
  rw [Function.update_of_ne g,h k l t r]

theorem SealedWindows.rule (z : SealedWindows v) (n) : SwitchRule v n := by
  intro P C ρ i _ h p c f k l _ t
  cases n with
  | zero => exact switch_top v p.1 c [] (k,l) (Nat.zero_le _)
  | succ m =>
    obtain ⟨V,b,w⟩ := h.covered_changes p z
    have d : ChangesIn P V c := by
      intro r s u a
      by_contra x
      exact a (w _ _ (f _ _ u x))
    exact b _ _ (d.update (w k l t) true) (d.update (w k l t) false)

omit [NeZero N] in
theorem Embedded.of_sealed {F : I → Source → Space} (h : Embedded F) (n)
    (z : ∀ (N : ℕ) [NeZero N] (v : 1 < N), SealedWindows v)
    {D E : PairData} (p : Reads (F 0) D) (q : Reads (F 1) E) : Connects n D E :=
  h.transport n (fun N _ v => (z N v).rule n) p q

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
