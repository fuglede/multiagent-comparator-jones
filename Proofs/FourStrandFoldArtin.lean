import Proofs.FourStrandTrace
import Proofs.ArtinWord

/-!
Folding identifies the outer generators of the four-strand Artin group.
The resulting homomorphism has a section on the first two generators.
-/

namespace Jones.TL₄

open ArtinWord (ofWord ofWord_eq_iff Cyclic mul_assoc inv_mul mul_inv one_mul mul_one)

private theorem fold_step {u v : BraidWord 3} (move : BraidStep u v) :
    ArtinEq (u.map foldCrossing) (v.map foldCrossing) := by
  induction move with
  | cancel i s => exact .ofStep (.cancel (foldCrossing ⟨i,s⟩).index s)
  | commute i j sep =>
    rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
      first | omega | exact .refl _
  | braid i j adjacent =>
    rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> try omega
    · exact .ofStep (.braid 0 1 (by decide))
    · exact (.ofStep (.braid 0 1 (by decide)) : ArtinEq
        [⟨0,.positive⟩,⟨1,.positive⟩,⟨0,.positive⟩] [⟨1,.positive⟩,⟨0,.positive⟩,⟨1,.positive⟩]).symm
  | context front back _ ih =>
    simpa only [List.map_append] using ih.context (front.map foldCrossing) (back.map foldCrossing)

private theorem fold_equiv {u v : BraidWord 3} (move : ArtinEq u v) :
    ArtinEq (u.map foldCrossing) (v.map foldCrossing) := by
  induction move with
  | ofStep step => exact fold_step step
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

/-- The Artin quotient map identifying the first and third generators. -/
def foldArtin (a : ArtinWord 3) : ArtinWord 2 :=
  Quotient.liftOn a (fun w => ofWord (w.map foldCrossing)) fun _ _ h => ofWord_eq_iff.mpr (fold_equiv h)

@[simp] theorem foldArtin_ofWord (w : BraidWord 3) :
    foldArtin (ofWord w) = ofWord (w.map foldCrossing) := rfl

@[simp] theorem foldArtin_generator (i : Fin 3) (s : Sign) :
    foldArtin (ArtinWord.generator i s) = ArtinWord.generator (foldCrossing ⟨i,s⟩).index s := rfl

@[simp] theorem foldArtin_one : foldArtin 1 = 1 := rfl

@[simp] theorem foldArtin_mul (a b : ArtinWord 3) : foldArtin (a*b) = foldArtin a*foldArtin b := by
  induction a,b using Quotient.inductionOn₂ with
  | h u v => exact congrArg ofWord (List.map_append (f := foldCrossing) (l₁ := u) (l₂ := v))

@[simp] theorem foldArtin_inv (a : ArtinWord 3) : foldArtin a⁻¹ = (foldArtin a)⁻¹ := by
  have eq : foldArtin a*foldArtin a⁻¹ = 1 := by rw [← foldArtin_mul,mul_inv,foldArtin_one]
  calc
    foldArtin a⁻¹ = (foldArtin a)⁻¹ * (foldArtin a*foldArtin a⁻¹) := by
      rw [← mul_assoc,inv_mul,one_mul]
    _ = _ := by rw [eq,mul_one]

private theorem widen_step {n : Nat} {u v : BraidWord n} (move : BraidStep u v) :
    BraidStep (u.map Crossing.widen) (v.map Crossing.widen) := by
  induction move with
  | cancel i s => exact .cancel i.castSucc s
  | commute i j sep => exact .commute i.castSucc j.castSucc sep
  | braid i j adjacent => exact .braid i.castSucc j.castSucc adjacent
  | context front back _ ih =>
    simpa only [List.map_append] using BraidStep.context (front.map Crossing.widen) (back.map Crossing.widen) ih

private theorem widen_equiv {n : Nat} {u v : BraidWord n} (move : ArtinEq u v) :
    ArtinEq (u.map Crossing.widen) (v.map Crossing.widen) := by
  induction move with
  | ofStep step => exact .ofStep (widen_step step)
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

/-- Embed three-strand words in the first three strands. -/
def includeArtin (a : ArtinWord 2) : ArtinWord 3 :=
  Quotient.liftOn a (fun w => ofWord (w.map Crossing.widen)) fun _ _ h => ofWord_eq_iff.mpr (widen_equiv h)

@[simp] theorem includeArtin_ofWord (w : BraidWord 2) :
    includeArtin (ofWord w) = ofWord (w.map Crossing.widen) := rfl

@[simp] theorem includeArtin_generator (i : Fin 2) (s : Sign) :
    includeArtin (ArtinWord.generator i s) = ArtinWord.generator i.castSucc s := rfl

@[simp] theorem includeArtin_one : includeArtin 1 = 1 := rfl

@[simp] theorem includeArtin_mul (a b : ArtinWord 2) : includeArtin (a*b) = includeArtin a*includeArtin b := by
  induction a,b using Quotient.inductionOn₂ with
  | h u v => exact congrArg ofWord (List.map_append (f := Crossing.widen) (l₁ := u) (l₂ := v))

private theorem foldCrossing_widen (c : Crossing 2) : foldCrossing c.widen = c := by
  obtain ⟨i,s⟩ := c
  have bound := i.isLt
  have index : i.val = 0 ∨ i.val = 1 := by omega
  rcases index with z | o
  · have eq : i = 0 := Fin.ext z
    subst i
    rfl
  · have eq : i = 1 := Fin.ext o
    subst i
    rfl

@[simp] theorem foldArtin_includeArtin (a : ArtinWord 2) : foldArtin (includeArtin a) = a := by
  induction a using Quotient.inductionOn with
  | h w =>
    change ofWord ((w.map Crossing.widen).map foldCrossing) = ofWord w
    simp [List.map_map,Function.comp_def,foldCrossing_widen]

/-- A cyclic change of the folded braid can be lifted to a cyclic
change of the four-strand braid. -/
theorem exists_cyclic_of_foldArtin_cyclic {a : ArtinWord 3} {b : ArtinWord 2}
    (move : Cyclic (foldArtin a) b) : ∃ v, Cyclic a v ∧ foldArtin v = b := by
  obtain ⟨q,hq⟩ := move.exists_intertwiner
  let p := includeArtin q
  let v := p⁻¹*(a*p)
  refine ⟨v,Cyclic.of_intertwiner (q := p) ?_,?_⟩
  · change a*p = p*(p⁻¹*(a*p))
    rw [← mul_assoc p,mul_inv,one_mul]
  · change foldArtin (p⁻¹*(a*p)) = b
    simp only [p,foldArtin_mul,foldArtin_inv,foldArtin_includeArtin,hq,← mul_assoc q⁻¹,inv_mul,one_mul]

/-- If two braids have the same folded word, their quotient lies in
the kernel of folding. -/
theorem mul_inv_mem_foldArtin_kernel {u v : ArtinWord 3} (h : foldArtin u = foldArtin v) :
    foldArtin (u*v⁻¹) = 1 := by simp [h]

end Jones.TL₄
