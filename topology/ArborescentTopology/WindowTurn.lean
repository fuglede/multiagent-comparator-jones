import ArborescentTopology.WindowColumns

/-!
# Turning the control box and the allowed crossing changes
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

def backTurn (x : Space) : Space := ((x.1.2,-x.1.1),x.2)

theorem backTurn_mem {x y z : Space} (h : x ∈ uIcc y z) :
    backTurn x ∈ uIcc (backTurn y) (backTurn z) := by
  rw [Axis.box_iff] at h ⊢
  intro s
  cases s
  · exact h .y
  · have a := h .x
    simp only [Axis.get,backTurn,mem_uIcc,neg_le_neg_iff] at a ⊢
    tauto
  exact h .z

theorem backTurn_rotate (P : Index N → Space) (i) :
    backTurn (rotate P i) = P (rev i) := by simp [rotate,backTurn]

theorem BoundsBox.rotate {B} (h : BoundsBox P W V B) :
    BoundsBox (Sampling.rotate P) (rev ⁻¹' W) (rev ⁻¹' V) (backTurn ⁻¹' B) := by
  constructor
  · exact fun u t _ r => h.closed u t (backTurn_mem r)
  · intro j u
    simp only [mem_preimage,backTurn_rotate,rev_pred,rev_succ]
    have a := h.inner (rev j) u
    exact ⟨a.1,a.2.2,a.2.1⟩
  intro j x t u
  have a := backTurn_mem u
  rw [backTurn_rotate,backTurn_rotate,rev_succ,uIcc_comm] at a
  have b := h.at_end _ t a
  simp only [mem_preimage,rev_succ]
  exact b.symm

theorem inner_turn (W : Set (Index N)) (k l) :
    InnerSite (rev ⁻¹' W) (rev l,rev k) ↔ InnerSite W (k,l) := by
  simp only [InnerSite,mem_preimage,rev_pred,rev_succ,rev_rev]
  tauto

theorem ChangesIn.turn (h : ChangesIn (rotate P) (rev ⁻¹' W) c) :
    ChangesIn P W (c ∘ Sampling.turn) := by
  intro k l t a
  rw [← rotate_sign P k l]
  exact h _ _ ((rotate_hit P k l).mpr t) (mt (inner_turn W k l).mp a)

variable [NeZero N] {v : 1 < N} {p : Generic P} {q : Generic Q}

theorem replace_turn (v : 1 < N) (p : Generic P) (W c f) :
    Together (data v p (replaceSites W c (f ∘ turn)))
      (data v p.rotate (replaceSites (rev ⁻¹' W) (c ∘ turn) f)) := by
  apply turn_data v p
  intro i j _
  simp only [replaceSites,inner_turn,Function.comp_apply]
  have e : turn (rev j,rev i) = (i,j) := by
    change (rev (rev i),rev (rev j)) = _
    rw [rev_rev,rev_rev]
  rw [e]
  rfl

theorem Exchange.unturn (h : Exchange v p.rotate q.rotate (rev ⁻¹' W) (rev ⁻¹' V)) :
    Exchange v p q W V := by
  obtain ⟨f,g,a,b,t⟩ := h
  exact ⟨_,_,a.turn,b.turn,fun c =>
    .trans (.basic (.inl (replace_turn v p W c f)))
      (.trans (t _) (.symm (.basic (.inl (replace_turn v q W c g)))))⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
