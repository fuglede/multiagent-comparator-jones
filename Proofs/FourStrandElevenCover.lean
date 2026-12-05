import Proofs.FourStrandRootReflection
import Proofs.SixExcessDetection

/-!
# A signed cover at eleven crossings

At four strands, a shortest unresolved representative at eleven crossings
can be chosen to be least in the unsigned block order. The test removes
signings whenever a short Artin replay reaches a lower normal order.
-/

namespace Jones.FourStrandEleven

open FourStrandMinimalOrder BraidReduction CoxeterBraid
open FourStrandNine (Indices Word signed signed_or_cancel)

private def distant (i j : Fin 3) : Bool := i.val+1 < j.val || j.val+1 < i.val

private def peel : Indices → List (Nat × Fin 3 × Indices)
  | [] => []
  | i :: is => (0,i,is) :: (peel is).filterMap fun (k,j,rest) =>
      if distant i j then some (k+1,j,i :: rest) else none

private def possibleBraids (order : Indices) : List (Edit 3) :=
  (peel order).flatMap fun (i,a,afterA) =>
    (peel afterA).flatMap fun (j,b,afterB) =>
      if a.val+1 = b.val ∨ b.val+1 = a.val then
        (peel afterB).filterMap fun (k,c,_) => if c = a then some (.braid i j k) else none
      else []

/-- Collect downward replays on the all-positive word. The same recipes
are checked separately on any actual signed word. -/
def orderRecipes (order : Indices) : List (List (Edit 3)) :=
  let positive : Word := order.map fun i => ⟨i,.positive⟩
  ((List.range order.length).flatMap fun cut =>
    (possibleBraids (rotate order cut)).map fun edit => [.cycle cut,edit]).filter fun edits =>
      checkTo positive (lowerTarget positive) edits

private def firstPositive : Word → Bool
  | [] => true
  | c :: _ => c.sign == .positive

private def cyclicSigns : Word → Bool
  | [] => true
  | c :: rest => (c :: rest).getLast?.all fun d => d.index != c.index || d.sign == c.sign

/-- Signings of one root that pass the Jones test and have no supplied
replay to a lower order. -/
def candidatesFor (order : Indices) : List Word :=
  let recipes := orderRecipes order
  (signed order).filter fun w =>
    firstPositive w && cyclicSigns w && TL₄.unitAtTwo w &&
      recipes.all (fun edits => !(checkTo w (lowerTarget w) edits))

/-- The remaining four-strand words at eleven crossings. -/
def candidates : List Word := roots.flatMap candidatesFor

private theorem cyclicSigns_or_cancel (w : Word) (length : w.length = 11) :
    cyclicSigns w = true ∨ ∃ small : Word, small.length = 9 ∧
      MarkovEquivalent ⟨3,w⟩ ⟨3,small⟩ := by
  by_cases ok : cyclicSigns w = true
  · exact .inl ok
  cases w with
  | nil => simp at length
  | cons c tail =>
    cases tail with
    | nil => simp at length
    | cons d more =>
      cases h : (d :: more).getLast? with
      | none => simp at h
      | some last =>
        have bad : last.index = c.index ∧ last.sign ≠ c.sign := by
          simpa [cyclicSigns, List.getLast?_cons_cons, h, Bool.or_eq_true, beq_iff_eq,
            bne_iff_ne] using ok
        obtain ⟨body,equal⟩ := List.getLast?_eq_some_iff.mp h
        have size : body.length = 9 := by
          rw [equal] at length
          simp only [List.length_cons, List.length_append, List.length_nil] at length
          omega
        have opposite : c = ⟨last.index, last.sign.flip⟩ := by
          obtain ⟨i,s⟩ := c
          obtain ⟨j,t⟩ := last
          cases s <;> cases t <;> simp_all [Sign.flip]
        have move : MarkovEquivalent ⟨3,c :: (body ++ [last])⟩ ⟨3,last :: c :: body⟩ := by
          simpa only [List.cons_append, List.singleton_append, List.nil_append] using
            MarkovEquivalent.step (.cycle (c :: body) [last])
        have cancel : MarkovEquivalent ⟨3,last :: c :: body⟩ ⟨3,body⟩ := by
          rw [opposite]
          exact .step (.artin (.context [] body (.cancel last.index last.sign)))
        exact .inr ⟨body,size,equal ▸ move.trans cancel⟩

private theorem shortest_target (b : Braid) (w : Word) (move : MarkovEquivalent b ⟨3,w⟩)
    (short : w.length ≤ 9) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b :=
  move.trans (detectsUnknot_of_word_length_le_nine ⟨3,w⟩
    (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit) short)

private theorem list_or_detect (w : Word) (length : w.length = 11)
    (least : IsMinimal w) (positive : firstPositive w = true) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    IsUnknot ⟨3,w⟩ ∨ w ∈ candidatesFor (w.map Crossing.index) := by
  rcases signed_or_cancel w with signing | ⟨shorter,h,move⟩
  · rcases cyclicSigns_or_cancel w length with seam | ⟨shorter,size,move⟩
    · have kept : (orderRecipes (w.map Crossing.index)).all
          (fun edits => !(checkTo w (lowerTarget w) edits)) = true := by
        apply List.all_eq_true.mpr
        intro edits _
        simp [checkTo_lower_eq_false w least edits]
      have member : w ∈ candidatesFor (w.map Crossing.index) :=
        List.mem_filter.mpr ⟨signing,by simp [positive,seam,TL₄.unitAtTwo_of_unit w unit,kept]⟩
      exact .inr member
    · exact .inl (shortest_target _ shorter move (by omega) knot unit)
  · exact .inl (shortest_target _ shorter move.markov (by omega) knot unit)

private theorem mirror_indices (w : Word) :
    (w.map Crossing.mirror).map Crossing.index = w.map Crossing.index := by
  simp [List.map_map, Function.comp_def, Crossing.mirror]

private theorem least_mirror (w : Word) (least : IsMinimal w) :
    IsMinimal (⟨3,w⟩ : Braid).mirror.word := by
  intro v move length normal
  let b : Braid := ⟨3,w⟩
  let c : Braid := ⟨3,v⟩
  change MarkovEquivalent b.mirror c at move
  have reflected : MarkovEquivalent b c.mirror := by
    simpa only [Braid.mirror_mirror] using move.mirror
  have size : (v.map Crossing.mirror).length = w.length := by simpa [Braid.mirror] using length
  have form : Normal (v.map Crossing.mirror) := by simpa only [Normal, mirror_indices] using normal
  have bound := least (v.map Crossing.mirror) reflected size form
  change code ((w.map Crossing.mirror).map Crossing.index) ≤ code (v.map Crossing.index)
  simpa only [mirror_indices] using bound

private theorem four_strand_reflected_cover (w : Word) (length : w.length = 11) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    IsUnknot ⟨3,w⟩ ∨ ∃ v : Word, v.map Crossing.index ∈ roots ∧
      v ∈ candidatesFor (v.map Crossing.index) ∧ IsKnot ⟨3,v⟩ ∧
      jonesCoefficient ⟨3,v⟩ = oneCoefficient ∧ (IsUnknot ⟨3,w⟩ ↔ IsUnknot ⟨3,v⟩) ∧
        reflectionMinimal (v.map Crossing.index) = true := by
  obtain ⟨v,equiv,size,normal,least,reflected,vKnot,vUnit⟩ := normal_representative_reflect w knot unit
  by_cases singleton : ∃ i : Fin 3, (v.map Crossing.index).count i = 1
  · obtain ⟨i,once⟩ := singleton
    obtain ⟨small,gaps,_,collapse⟩ := SingletonCut.collapse_singleton_at ⟨3,v⟩ i once
    have narrow : small.gaps ≤ 2 := by change small.gaps+1 = 3 at gaps; omega
    exact .inl (equiv.mpr (collapse.trans (TL₃.detectsUnknot_of_gaps_le_two small narrow
      ((jonesCoefficient_markov collapse).symm.trans vUnit))))
  obtain ⟨_,_,counts⟩ := GeneratorRepetition.extra_indices ⟨3,v⟩ vKnot
  have repeatCrossings (i : Fin 3) : 2 ≤ (v.map Crossing.index).count i := by
    have count := counts i
    change (v.map Crossing.index).count i = 1 + _ at count
    have notOnce : (v.map Crossing.index).count i ≠ 1 := fun h => singleton ⟨i,h⟩
    omega
  have listed := member_roots v (size.trans length) normal least vKnot repeatCrossings
  by_cases positive : firstPositive v = true
  · rcases list_or_detect v (size.trans length) least positive vKnot vUnit with solved | member
    · exact .inl (equiv.mpr solved)
    · exact .inr ⟨v,listed,member,vKnot,vUnit,equiv,reflected⟩
  let b : Braid := ⟨3,v⟩
  have mirrorPositive : firstPositive b.mirror.word = true := by
    cases v with
    | nil => simp [firstPositive] at positive
    | cons c tail =>
      cases h : c.sign <;> simp_all [b,firstPositive,Braid.mirror,Crossing.mirror,Sign.flip]
  have mirrorListed : b.mirror.word.map Crossing.index ∈ roots := by
    change (v.map Crossing.mirror).map Crossing.index ∈ roots
    rwa [mirror_indices]
  have mirrorKnot : IsKnot b.mirror := by
    rw [isKnot_iff_closureCount,Braid.indices_mirror]
    exact (isKnot_iff_closureCount b).mp vKnot
  have mirrorUnit : jonesCoefficient b.mirror = oneCoefficient := by
    funext e
    rw [show jonesCoefficient b.mirror e = jonesCoefficient b (-e) from
      ThreeStrand.jonesCoefficient_mirror v e]
    simp [b,vUnit,oneCoefficient]
  have mirrorLength : b.mirror.word.length = 11 := by simpa [Braid.mirror,b] using size.trans length
  have mirrorEquiv := equiv.trans (isUnknot_mirror_iff b).symm
  rcases list_or_detect b.mirror.word mirrorLength (least_mirror v least)
    mirrorPositive mirrorKnot mirrorUnit with solved | member
  · exact .inl (mirrorEquiv.mpr solved)
  · refine .inr ⟨_,mirrorListed,member,mirrorKnot,mirrorUnit,mirrorEquiv,?_⟩
    change reflectionMinimal ((v.map Crossing.mirror).map Crossing.index) = true
    simpa only [mirror_indices] using reflected

/-- Detection through eleven crossings only requires the roots minimal
in both horizontal orientations. -/
theorem reduce_eleven_crossings_to_reflected_candidates (b : Braid) (length : b.word.length ≤ 11)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ v : Word, v.map Crossing.index ∈ roots ∧
      v ∈ candidatesFor (v.map Crossing.index) ∧ IsKnot ⟨3,v⟩ ∧
      jonesCoefficient ⟨3,v⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨3,v⟩) ∧
        reflectionMinimal (v.map Crossing.index) = true := by
  by_cases short : b.word.length ≤ 10
  · exact .inl (detectsUnknot_of_word_length_le_ten b knot unit short)
  by_cases wide : 5 ≤ b.gaps
  · exact .inl (detectsUnknot_of_excess_le_six b knot unit (by omega))
  by_cases narrow : b.gaps ≤ 2
  · exact .inl (TL₃.detectsUnknot_of_gaps_le_two b narrow unit)
  have parity := ClosurePermutation.word_length_parity_of_isKnot b knot
  have gaps : b.gaps = 3 := by omega
  obtain ⟨n,w⟩ := b
  change n = 3 at gaps
  subst n
  change w.length ≤ 11 at length
  change ¬ w.length ≤ 10 at short
  exact four_strand_reflected_cover w (by omega) knot unit

/-- Detection through eleven crossings reduces to the filtered four-strand words. -/
theorem reduce_eleven_crossings_to_candidates (b : Braid) (length : b.word.length ≤ 11)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ v ∈ candidates, IsKnot ⟨3,v⟩ ∧
      jonesCoefficient ⟨3,v⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨3,v⟩) := by
  rcases reduce_eleven_crossings_to_reflected_candidates b length knot unit with done |
    ⟨v,root,listed,vKnot,vUnit,equiv,_⟩
  · exact .inl done
  · exact .inr ⟨v,List.mem_flatMap.mpr ⟨_,root,listed⟩,vKnot,vUnit,equiv⟩

end Jones.FourStrandEleven
