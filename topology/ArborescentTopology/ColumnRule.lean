import ArborescentTopology.TurnNetwork

/-!
# Reduction of the two planar exchange rules to a single column identity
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

theorem Along.rotate (h : Along P Q i .y) :
    Along (Sampling.rotate P) (Sampling.rotate Q) (rev i) .x := by
  constructor
  · intro j k
    have e : rev j ≠ i := fun t => k ((rev_rev j).symm.trans (congrArg rev t))
    rw [Sampling.rotate,Sampling.rotate,h.1 _ e]
  intro s q
  rw [rotated,rotated]
  cases s
  · exact (q rfl).elim
  · exact h.2 .x (by decide)
  exact h.2 .z (by decide)

theorem passed_turn (P Q : Index N → Space) (i j) :
    rev j ∈ Passed (rotate P) (rotate Q) (rev i) .x ↔ j ∈ Passed P Q i .y := by
  simp only [Passed,mem_ofPred,ne_eq,Equiv.apply_eq_iff_eq,rotated,Axis.get,withinLeg,neg_lt_neg_iff]
  tauto

theorem passed_single (h : Passed P Q i .y = {j}) :
    Passed (rotate P) (rotate Q) (rev i) .x = {rev j} := by
  ext x
  obtain ⟨k,rfl⟩ := rev.surjective x
  rw [passed_turn,h,mem_singleton_iff,mem_singleton_iff,Equiv.apply_eq_iff_eq]

theorem Passed.ne (w : Passed P Q i s = {j}) : i ≠ j :=
  Ne.symm (show j ∈ Passed P Q i s by rw [w];exact mem_singleton _).1

theorem Passed.reversed (h : Along P Q i s) : Passed Q P i s = Passed P Q i s := by
  ext j
  simp only [Passed,mem_ofPred]
  exact and_congr_right (fun k => by rw [h.1 _ k];exact or_comm)

variable [NeZero N] {v : 1 < N}

def ColumnRule (v : 1 < N) :=
  ∀ (P Q : Index N → Space) (p : Generic P) (q : Generic Q) (i j),
    Along P Q i .x → Passed P Q i .x = {j} →
      Together (data v p (alignColumns P i j)) (data v q (alignColumns Q i j))

theorem together_chain {u t w : PairData} (p : Together u t) (q : Together t w) : Together u w :=
  ⟨.trans p.1 q.1,fun i => .trans (p.2 i) (q.2 i)⟩

theorem together_flip {u t : PairData} (p : Together u t) : Together t u :=
  ⟨.symm p.1,fun i => .symm (p.2 i)⟩

theorem together_connects {u t : PairData} (n) (p : Together u t) : Connects n u t :=
  .localChange (fun _ _ => .basic (.inl p))

theorem ColumnRule.row (a : ColumnRule v) (p : Generic P) (q : Generic Q)
    (h : Along P Q i .y) (u : Passed P Q i .y = {j}) :
    Together (data v p (alignRows P i j)) (data v q (alignRows Q i j)) :=
  together_chain (turn_attachments v p (Passed.ne u))
    (together_chain (a _ _ p.rotate q.rotate _ _ h.rotate (passed_single u))
      (together_flip (turn_attachments v q (Passed.ne u))))

theorem ColumnRule.plane (a : ColumnRule v) (e : SwitchRule v n) : PlaneRule v n := by
  intro P Q C ρ i b r p q s w h j u
  cases s
  · exact Compare.trans (e.comparison b r p (columns_local p i j))
      (Compare.trans (together_connects n (a _ _ p.1 q.1 _ _ h u))
        (Compare.symm (e.comparison b r q (columns_local q i j))))
  · exact Compare.trans (e.comparison b r p (rows_local p i j))
      (Compare.trans (together_connects n (a.row p.1 q.1 h u))
        (Compare.symm (e.comparison b r q (rows_local q i j))))
  exact (w rfl).elim

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
