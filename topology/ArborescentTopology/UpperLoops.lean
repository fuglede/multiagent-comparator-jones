import ArborescentTopology.UpperPieces

/-!
# Coset transport along the upper ball sheets
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball Graph Patch
attribute [local irreducible] Ball.pt hem

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
    {r : W → RoundThree} {τ : W → W}
    {E : Type} [TopologicalSpace E] {p : E → W} {f g : W → E} {A B : Set W}

open Holonomy

namespace Layer.Caps

variable {L : Layer K} {C : Caps L} {n : ℕ}

variable (U : C.Seeds (n+1)) (S : C.Sheets r false)
attribute [local instance] simple_ball

open _root_.Path.Homotopic.Quotient

def Seeds.loop (j : Fin n) : Route (S.left (U.sample 0)) (S.left (U.sample 0)) :=
  let γ := PathConnectedSpace.somePath (U.sample 0) (U.sample j.succ)
  let a := γ.map S.l.continuous
  let b := (γ.map S.u.continuous).cast (U.point S 0) (U.point S j.succ)
  (_root_.Path.Homotopic.Quotient.mk a).trans (_root_.Path.Homotopic.Quotient.mk b).symm

variable [LocallyPathConnectedSpace W] {G : Type} [Group G]
    (w : System W G) (s : Periods.Small W) (H : Subgroup G)

theorem ball_label {q : Ball → W} (a : Continuous q)
    {g : W → Associated (G ⧸ H) (w.increment s)}
    (b : SectionOn Associated.base g (Set.range q)) {x y : Ball}
    (γ : _root_.Path x y) (m : (g (q x)).label = QuotientGroup.mk 1) :
    (g (q y)).label = w.val (_root_.Path.Homotopic.Quotient.mk (γ.map a)) • (QuotientGroup.mk 1 : G ⧸ H) := by
  have t := b.cont.comp_continuous a (fun x => Set.mem_range_self x)
  have e := Associated.transport w s (γ.map a) (t.comp γ.continuous)
    (fun z => b.over _ (Set.mem_range_self _))
  simp only [Function.comp_apply,γ.source,γ.target,m] at e
  exact e.symm

theorem Seeds.match_labels
    {f g : W → Associated (G ⧸ H) (w.increment s)}
    (a : SectionOn Associated.base f (Set.range S.left))
    (b : SectionOn Associated.base g (Set.range S.right))
    (l : f (S.left (U.sample 0)) = ⟨S.left (U.sample 0),QuotientGroup.mk 1⟩)
    (m : g (S.right (U.sample 0)) = ⟨S.left (U.sample 0),QuotientGroup.mk 1⟩)
    (d : ∀ i, w.val (U.loop S i) ∈ H) (i : Fin (n+1)) :
    f (S.left (U.sample i)) = g (S.right (U.sample i)) := by
  cases i using Fin.cases with
  | zero => exact l.trans m.symm
  | succ j =>
    let γ := PathConnectedSpace.somePath (U.sample 0) (U.sample j.succ)
    have u := ball_label w s H S.l.continuous a γ (congrArg Associated.label l)
    have v := ball_label w s H S.u.continuous b γ (congrArg Associated.label m)
    have t := d j
    simp only [Seeds.loop,w.trans,w.inv,w.cast] at t
    have e := u.trans (((Associated.coset H _ _).mpr t).trans v.symm)
    have p : (f (S.left (U.sample j.succ))).base = (g (S.right (U.sample j.succ))).base :=
      (a.over _ (Set.mem_range_self _)).trans
        ((U.point S _).trans (b.over _ (Set.mem_range_self _)).symm)
    exact congrArg₂ Associated.mk p e

end Layer.Caps

end Jones.Arborescent.Pillow.Geometry.Comparison
