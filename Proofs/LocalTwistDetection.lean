import Proofs.CyclicTwistDetection

/-! Adjacent identical crossings and isolated cap gaps admit clear cyclic repeats. -/

namespace Jones.AdjacentTwistAdequacy

open CyclicTwistAdequacy

/-- Each occurrence of a repeated generator is adjacent to a copy of the
same crossing, or is isolated from other crossings of the same sign. -/
def LocalTwists (w : BraidWord n) : Prop :=
  ∀ (front : BraidWord n) c (back : BraidWord n), w = front ++ c :: back →
    2 ≤ (w.map Crossing.index).count c.index →
    front.getLast? = some c ∨ back.head? = some c ∨ Isolated w c

private theorem first_occurrence {α : Type} [DecidableEq α] (c : α) (w : List α) (member : c ∈ w) :
    ∃ before after, w = before ++ c :: after ∧ c ∉ before := by
  induction w with
  | nil => simp at member
  | cons d w ih =>
    by_cases same : c = d
    · subst d
      exact ⟨[],w,rfl,by simp⟩
    · obtain ⟨before,after,split,notBefore⟩ := ih ((List.mem_cons.mp member).resolve_left same)
      exact ⟨d::before,after,by simp [split],by simp [notBefore,same]⟩

/-- The immediate-neighbor and isolated-gap cases of local twists both
supply clear arcs in the cyclic word. -/
theorem cyclicTwists_of_localTwists (w : BraidWord n) (uniform : HomogeneousGenerators w)
    (localTwists : LocalTwists w) : CyclicTwists w := by
  intro front c back split repeated
  rcases localTwists front c back split repeated with prev | next | apart
  · obtain ⟨head,hlen⟩ := List.getLast?_eq_some_iff.mp prev
    exact ⟨back ++ head,[],by simp [hlen,List.append_assoc],.inr (by simp)⟩
  · obtain ⟨tail,htail⟩ := List.head?_eq_some_iff.mp next
    exact ⟨[],tail ++ front,by simp [htail],.inl (by simp)⟩
  · have inOrig {d : Crossing n} (hd : d ∈ back ++ front) : d ∈ w := by
      rw [split]
      rcases List.mem_append.mp hd with hb | hf
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
      · exact List.mem_append_left _ hf
    have indexPresent : c.index ∈ (back ++ front).map Crossing.index := by
      apply Classical.byContradiction
      intro missing
      have zero := List.count_eq_zero.mpr missing
      simp only [split,List.map_append,List.map_cons,List.count_append,List.count_cons_self] at repeated
      simp only [List.map_append,List.count_append] at zero
      omega
    obtain ⟨d,hd,dindex⟩ := List.mem_map.mp indexPresent
    have dsign := uniform d (inOrig hd) c (by simp [split]) dindex
    have same : d = c := by cases d; cases c; simp_all
    obtain ⟨before,after,arc,absent⟩ := first_occurrence c (back ++ front) (same ▸ hd)
    refine ⟨before,after,arc,.inl ?_⟩
    intro a ha
    by_cases other : a.sign ≠ c.sign
    · exact .inl other
    · have diff : a.index ≠ c.index := by
        intro eq
        have signs : a.sign = c.sign := Decidable.not_not.mp other
        have same : a = c := by cases a; cases c; simp_all
        exact absent (same ▸ ha)
      exact .inr (apart a (inOrig (arc.symm ▸ List.mem_append_left _ ha)) (Decidable.not_not.mp other) diff)

/-- A homogeneous unit-Jones knot with the local twist condition has minimum
word length. Singleton cuts preserve the clear cyclic repeat condition. -/
theorem length_eq_gaps_of_unit (w : BraidWord n) (uniform : HomogeneousGenerators w) (localTwists : LocalTwists w)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : w.length = n :=
  CyclicTwistAdequacy.length_eq_gaps_of_unit w uniform (cyclicTwists_of_localTwists w uniform localTwists) knot unit

/-- Jones detection for homogeneous knot braids whose repeated crossings
are supported by an identical neighbor or an isolated cap gap. -/
theorem detectsUnknot_of_local_twists (w : BraidWord n) (uniform : HomogeneousGenerators w)
    (localTwists : LocalTwists w) (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    IsUnknot ⟨n,w⟩ :=
  detectsUnknot_of_cyclic_twists w uniform (cyclicTwists_of_localTwists w uniform localTwists) knot unit

end Jones.AdjacentTwistAdequacy
