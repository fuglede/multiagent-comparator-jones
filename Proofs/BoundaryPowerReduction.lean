import Proofs.SignedArtinMoves
import Proofs.SingletonWidthReduction

/-! Slide a signed block across an adjacent pair. If it contains all other
crossings of its generator, the resulting singleton can be collapsed. -/

namespace Jones.BoundaryPower

open SignedArtin

private def block (i : Fin n) (signs : List Sign) : BraidWord n :=
  signs.map fun s => ⟨i,s⟩

theorem slide_block (i j : Fin n) (signs : List Sign) (s : Sign)
    (adjacent : i.val+1 = j.val ∨ j.val+1 = i.val) :
    Equivalent (block i signs ++ [⟨j,s⟩,⟨i,s⟩]) ([⟨j,s⟩,⟨i,s⟩] ++ block j signs) := by
  induction signs with
  | nil => exact .refl _
  | cons t signs ih =>
    have inner := ih.context [⟨i,t⟩] []
    have outer := (braid_signed_right j i s t adjacent.symm).symm.context [] (block j signs)
    refine Equivalent.trans (y := [⟨i,t⟩,⟨j,s⟩,⟨i,s⟩] ++ block j signs) ?_ ?_
    · simpa [block] using inner
    · simpa [block] using outer

/-- Slide the signed block onto its neighbor when the final two signs agree.
The original generator then occurs once, so singleton collapse removes one crossing. -/
theorem shorten_block (i j : Fin n) (signs : List Sign) (s : Sign) (tail : BraidWord n)
    (adjacent : i.val+1 = j.val ∨ j.val+1 = i.val) (absent : ∀ c ∈ tail, c.index.val ≠ i.val) :
    ∃ small : Braid, small.word.length+1 = (block i signs ++ ([⟨j,s⟩,⟨i,s⟩] : BraidWord n) ++ tail).length ∧
      MarkovEquivalent ⟨n,block i signs ++ [⟨j,s⟩,⟨i,s⟩] ++ tail⟩ small := by
  have different : j.val ≠ i.val := by omega
  have unique : ∀ c ∈ (block j signs ++ tail) ++ [⟨j,s⟩], c.index.val ≠ i.val := by
    intro c member
    rcases List.mem_append.mp member with earlier | last
    · rcases List.mem_append.mp earlier with inBlock | inTail
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp inBlock
        exact different
      · exact absent c inTail
    · obtain rfl := List.mem_singleton.mp last
      exact different
  obtain ⟨small,_,size,collapse⟩ :=
    SingletonCut.collapse_singleton [⟨j,s⟩] (block j signs ++ tail) ⟨i,s⟩ unique
  have slide := ((slide_block i j signs s adjacent).context [] tail).markov
  refine ⟨small,?_,?_⟩
  · simp only [block, List.length_append, List.length_cons, List.length_map, List.length_nil] at size ⊢
    omega
  · refine MarkovEquivalent.trans ?_ collapse
    simpa [List.append_assoc] using slide

private def frontCheck (w : BraidWord n) : Bool :=
  match w with
  | [] => false
  | first :: _ =>
    match w.dropWhile (fun c => c.index == first.index) with
    | middle :: last :: tail =>
      decide (first.index.val+1 = middle.index.val ∨ middle.index.val+1 = first.index.val) &&
        (last.index == first.index) && (last.sign == middle.sign) &&
        tail.all (fun c => c.index != first.index)
    | _ => false

private theorem frontCheck_sound (w : BraidWord n) (checked : frontCheck w = true) :
    ∃ small : Braid, small.word.length+1 = w.length ∧ MarkovEquivalent ⟨n,w⟩ small := by
  cases w with
  | nil => simp [frontCheck] at checked
  | cons first w =>
    let word := first :: w
    let same (c : Crossing n) := c.index == first.index
    let prefixWord := word.takeWhile same
    change (match word.dropWhile same with
      | middle :: last :: tail =>
        decide (first.index.val+1 = middle.index.val ∨ middle.index.val+1 = first.index.val) &&
          (last.index == first.index) && (last.sign == middle.sign) &&
          tail.all (fun c => c.index != first.index)
      | _ => false) = true at checked
    cases dropped : word.dropWhile same with
    | nil => simp [dropped] at checked
    | cons middle rest =>
      cases rest with
      | nil => simp [dropped] at checked
      | cons last tail =>
        simp only [dropped, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
        obtain ⟨⟨⟨adjacent,index⟩,sign⟩,allAbsent⟩ := checked
        have absent (c : Crossing n) (member : c ∈ tail) : c.index.val ≠ first.index.val := by
          have different := List.all_eq_true.mp allAbsent c member
          intro equal
          simp [Fin.ext equal] at different
        have prefixForm : block first.index (prefixWord.map Crossing.sign) = prefixWord := by
          unfold block
          rw [List.map_map]
          calc
            _ = prefixWord.map id := by
              apply List.map_congr_left
              intro c member
              have pass : same c = true := List.all_eq_true.mp List.all_takeWhile c member
              have eq : c.index = first.index := beq_iff_eq.mp pass
              cases c
              simp_all
            _ = _ := List.map_id prefixWord
        have lastForm : last = ⟨first.index,middle.sign⟩ := by cases last; simp_all
        have middleForm : (⟨middle.index,middle.sign⟩ : Crossing n) = middle := by cases middle; rfl
        have rebuilt : prefixWord ++ middle :: last :: tail = word := by
          rw [← dropped]
          exact List.takeWhile_append_dropWhile
        have input : block first.index (prefixWord.map Crossing.sign) ++
            [⟨middle.index,middle.sign⟩,⟨first.index,middle.sign⟩] ++ tail = word := by
          rw [prefixForm,middleForm,← lastForm]
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using rebuilt
        simpa only [input,word] using
          shorten_block first.index middle.index (prefixWord.map Crossing.sign) middle.sign tail adjacent absent

/-- Look for the shortening pattern after a cyclic permutation. -/
def cyclicCheck (w : BraidWord n) : Bool :=
  (List.range w.length).any fun cut => frontCheck (w.drop cut ++ w.take cut)

theorem cyclicCheck_sound (w : BraidWord n) (checked : cyclicCheck w = true) :
    ∃ small : Braid, small.word.length+1 = w.length ∧ MarkovEquivalent ⟨n,w⟩ small := by
  obtain ⟨cut,_,pass⟩ := List.any_eq_true.mp checked
  obtain ⟨small,size,collapse⟩ := frontCheck_sound _ pass
  have cycle := MarkovEquivalent.step (MarkovStep.cycle (w.take cut) (w.drop cut))
  rw [List.take_append_drop] at cycle
  refine ⟨small,?_,cycle.trans collapse⟩
  simp only [List.length_append, List.length_drop, List.length_take] at size
  omega

end Jones.BoundaryPower
