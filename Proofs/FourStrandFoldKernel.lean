import Proofs.FourStrandFoldArtin

/-!
The kernel of folding the outer four-strand generators is generated
by their difference and its conjugate by the middle generator.
-/

namespace Jones.TL₄

open ArtinWord (ofWord generator mul_assoc one_mul mul_one inv_mul mul_inv inv_mul_rev
  conjugate conjugate_eq_iff conjugate_mul conjugate_inv conjugate_comp conjugate_inv_cancel)

private abbrev a := generator (0 : Fin 3) .positive
private abbrev b := generator (1 : Fin 3) .positive
private abbrev c := generator (2 : Fin 3) .positive

/-- The difference between the two outer generators of the fold. -/
def foldKernelFirst : ArtinWord 3 := c*a⁻¹

/-- The conjugate of the outer-generator difference by the middle generator. -/
def foldKernelSecond : ArtinWord 3 := conjugate b foldKernelFirst

local notation "X" => foldKernelFirst
local notation "Y" => foldKernelSecond

private theorem x_mul_a : X*a = c := by
  simp [foldKernelFirst,mul_assoc]

private theorem y_mul_b : Y*b = b*X := ArtinWord.conjugate_mul_self b X

private theorem cancel_right {u v q : ArtinWord 3} (h : u*q = v*q) : u = v := by
  have same := congrArg (fun z : ArtinWord 3 => z*q⁻¹) h
  simpa only [mul_assoc,mul_inv,mul_one] using same

private theorem cancel_left {u v q : ArtinWord 3} (h : q*u = q*v) : u = v := by
  have same := congrArg (fun z : ArtinWord 3 => q⁻¹*z) h
  simpa only [← mul_assoc,inv_mul,one_mul] using same

private theorem conjugate_a_x : conjugate a X = X := by
  apply conjugate_eq_iff.mpr
  rw [x_mul_a,foldKernelFirst,← mul_assoc,ArtinWord.generator_commute 0 2 (by decide),
    mul_assoc,mul_inv,mul_one]

private theorem conjugate_a_y : conjugate a Y = X⁻¹*Y := by
  apply conjugate_eq_iff.mpr
  apply cancel_left (q := X)
  rw [← mul_assoc X (X⁻¹*Y) a,← mul_assoc X X⁻¹ Y,mul_inv,one_mul]
  apply cancel_right (q := b*a)
  calc
    (X*(a*Y))*(b*a) = ((X*a)*(Y*b))*a := by simp only [mul_assoc]
    _ = (c*(b*X))*a := by rw [x_mul_a,y_mul_b]
    _ = (c*b)*c := by rw [← mul_assoc c b X,mul_assoc (c*b),x_mul_a]
    _ = (b*c)*b := (ArtinWord.generator_braid 1 2 (by decide)).symm
    _ = (b*(X*a))*b := by rw [x_mul_a]
    _ = (Y*b)*(a*b) := by rw [y_mul_b]; simp only [mul_assoc]
    _ = (Y*a)*(b*a) := by
      rw [mul_assoc Y b (a*b),← mul_assoc b a b,← ArtinWord.generator_braid 0 1 (by decide),
        mul_assoc a b a,← mul_assoc Y a (b*a)]

private theorem conjugate_b_x : conjugate b X = Y := rfl

private theorem conjugate_b_y : conjugate b Y = Y*(X⁻¹*Y) := by
  have eq := congrArg (fun q => conjugate q X) (ArtinWord.generator_braid 0 1 (by decide))
  simp only [conjugate_comp,conjugate_a_x,conjugate_b_x,conjugate_a_y,conjugate_mul,
    conjugate_inv] at eq
  calc
    conjugate b Y = Y*(Y⁻¹*conjugate b Y) := by rw [← mul_assoc, mul_inv, one_mul]
    _ = Y*(X⁻¹*Y) := by rw [← eq]

private theorem conjugate_aInv_x : conjugate a⁻¹ X = X :=
  (congrArg (conjugate a⁻¹) conjugate_a_x.symm).trans (conjugate_inv_cancel a X)

private theorem conjugate_aInv_y : conjugate a⁻¹ Y = X*Y := by
  have eq : conjugate a (X*Y) = Y := by
    rw [conjugate_mul,conjugate_a_x,conjugate_a_y,← mul_assoc,mul_inv,one_mul]
  exact (congrArg (conjugate a⁻¹) eq.symm).trans (conjugate_inv_cancel a _)

private theorem conjugate_bInv_x : conjugate b⁻¹ X = X*(Y⁻¹*X) := by
  have eq : conjugate b (X*(Y⁻¹*X)) = X := by
    rw [conjugate_mul,conjugate_mul,conjugate_inv,conjugate_b_x,conjugate_b_y,
      inv_mul_rev,inv_mul_rev,ArtinWord.inv_inv,mul_assoc (Y⁻¹*X) Y⁻¹ Y,
      inv_mul,mul_one,← mul_assoc Y Y⁻¹ X,mul_inv,one_mul]
  exact (congrArg (conjugate b⁻¹) eq.symm).trans (conjugate_inv_cancel b _)

private theorem conjugate_bInv_y : conjugate b⁻¹ Y = X := by
  rw [← conjugate_b_x,conjugate_inv_cancel]

private theorem conjugate_c_x : conjugate c X = X := by
  rw [← x_mul_a,conjugate_comp,conjugate_a_x,conjugate,mul_assoc X X X⁻¹,mul_inv,mul_one]

private theorem conjugate_c_y : conjugate c Y = Y*X⁻¹ := by
  rw [← x_mul_a,conjugate_comp,conjugate_a_y,conjugate,← mul_assoc X X⁻¹ Y,mul_inv,one_mul]

private theorem conjugate_b_difference : conjugate b (X⁻¹*Y) = X⁻¹*Y := by
  rw [conjugate_mul,conjugate_inv,conjugate_b_x,conjugate_b_y,← mul_assoc Y⁻¹ Y,inv_mul,one_mul]

private theorem conjugate_b_yxInv : conjugate b (Y*X⁻¹) = Y*X⁻¹ := by
  rw [conjugate_mul,conjugate_inv,conjugate_b_x,conjugate_b_y,mul_assoc Y,mul_assoc X⁻¹,mul_inv,mul_one]

private theorem conjugate_b_xInv_yxInv : conjugate b (X⁻¹*(Y*X⁻¹)) = X⁻¹ := by
  rw [← mul_assoc X⁻¹ Y X⁻¹,conjugate_mul,conjugate_b_difference,conjugate_inv,conjugate_b_x,
    mul_assoc,mul_inv,mul_one]

/-- Conjugation by the positive reference seed acts explicitly on the
two generators of the folding kernel. -/
theorem foldKernel_positiveReference_conjugation :
    let r : ArtinWord 3 := ofWord [⟨0,.positive⟩,⟨1,.positive⟩,⟨0,.positive⟩,⟨1,.positive⟩,⟨2,.positive⟩]
    conjugate r X = X⁻¹*(X⁻¹*Y) ∧ conjugate r Y = X⁻¹ := by
  change conjugate (a*(b*(a*(b*c)))) X = X⁻¹*(X⁻¹*Y) ∧ conjugate (a*(b*(a*(b*c)))) Y = X⁻¹
  constructor
  · rw [conjugate_comp,conjugate_comp,conjugate_comp,conjugate_comp,conjugate_c_x,
      conjugate_b_x,conjugate_a_y,conjugate_b_difference,conjugate_mul,conjugate_inv,
      conjugate_a_x,conjugate_a_y]
  · rw [conjugate_comp,conjugate_comp,conjugate_comp,conjugate_comp,conjugate_c_y,
      conjugate_b_yxInv,conjugate_mul,conjugate_a_y,conjugate_inv,conjugate_a_x,
      mul_assoc,conjugate_b_xInv_yxInv,conjugate_inv,conjugate_a_x]

/-- The subgroup generated by the two displayed fold-kernel elements. -/
inductive GeneratedFoldKernel : ArtinWord 3 → Prop where
  | one : GeneratedFoldKernel 1
  | first : GeneratedFoldKernel X
  | second : GeneratedFoldKernel Y
  | mul {u v : ArtinWord 3} : GeneratedFoldKernel u → GeneratedFoldKernel v → GeneratedFoldKernel (u*v)
  | inv {u : ArtinWord 3} : GeneratedFoldKernel u → GeneratedFoldKernel u⁻¹

private theorem GeneratedFoldKernel.conjugate_of_generators {g u : ArtinWord 3}
    (hx : GeneratedFoldKernel (conjugate g X)) (hy : GeneratedFoldKernel (conjugate g Y))
    (hu : GeneratedFoldKernel u) : GeneratedFoldKernel (conjugate g u) := by
  induction hu with
  | one => rw [ArtinWord.conjugate_one]; exact .one
  | first => exact hx
  | second => exact hy
  | mul _ _ left right => rw [conjugate_mul]; exact left.mul right
  | inv _ ih => rw [conjugate_inv]; exact ih.inv

private theorem GeneratedFoldKernel.conjugate_include_generator {u : ArtinWord 3}
    (hu : GeneratedFoldKernel u) (i : Fin 2) (sign : Sign) :
    GeneratedFoldKernel (conjugate (includeArtin (generator i sign)) u) := by
  have index : i = 0 ∨ i = 1 := by
    have bound := i.isLt
    have eq : i.val = 0 ∨ i.val = 1 := by omega
    exact eq.imp Fin.ext Fin.ext
  rcases index with rfl | rfl <;> cases sign
  · apply GeneratedFoldKernel.conjugate_of_generators _ _ hu
    · rw [show includeArtin (generator 0 .positive) = a by rfl,conjugate_a_x]
      exact .first
    · rw [show includeArtin (generator 0 .positive) = a by rfl,conjugate_a_y]
      exact .mul (.inv .first) .second
  · apply GeneratedFoldKernel.conjugate_of_generators _ _ hu
    · rw [show includeArtin (generator 0 .negative) = a⁻¹ by rfl,conjugate_aInv_x]
      exact .first
    · rw [show includeArtin (generator 0 .negative) = a⁻¹ by rfl,conjugate_aInv_y]
      exact .mul .first .second
  · apply GeneratedFoldKernel.conjugate_of_generators _ _ hu
    · rw [show includeArtin (generator 1 .positive) = b by rfl,conjugate_b_x]
      exact .second
    · rw [show includeArtin (generator 1 .positive) = b by rfl,conjugate_b_y]
      exact .mul .second (.mul (.inv .first) .second)
  · apply GeneratedFoldKernel.conjugate_of_generators _ _ hu
    · rw [show includeArtin (generator 1 .negative) = b⁻¹ by rfl,conjugate_bInv_x]
      exact .mul .first (.mul (.inv .second) .first)
    · rw [show includeArtin (generator 1 .negative) = b⁻¹ by rfl,conjugate_bInv_y]
      exact .first

private theorem crossing_kernel_factor (i : Fin 3) (sign : Sign) :
    ∃ k : ArtinWord 3, GeneratedFoldKernel k ∧
      generator i sign = k * includeArtin (foldArtin (generator i sign)) := by
  rcases fin_three i with rfl | rfl | rfl
  · refine ⟨1,.one,?_⟩
    cases sign <;> simp only [one_mul] <;> rfl
  · refine ⟨1,.one,?_⟩
    cases sign <;> simp only [one_mul] <;> rfl
  · cases sign
    · exact ⟨X,.first,x_mul_a.symm⟩
    · have comm : a⁻¹*X⁻¹ = X⁻¹*a⁻¹ := by
        apply conjugate_eq_iff.mp
        rw [conjugate_inv,conjugate_aInv_x]
      refine ⟨X⁻¹,.inv .first,?_⟩
      change c⁻¹ = X⁻¹*a⁻¹
      rw [← x_mul_a,inv_mul_rev,comm]

/-- Every four-strand class factors into a word in the two kernel
generators followed by the included folded class. -/
theorem exists_generatedFoldKernel_factor (u : ArtinWord 3) :
    ∃ k : ArtinWord 3, GeneratedFoldKernel k ∧ u = k*includeArtin (foldArtin u) := by
  induction u using Quotient.inductionOn with
  | h w =>
    change ∃ k, GeneratedFoldKernel k ∧ ofWord w = k*includeArtin (foldArtin (ofWord w))
    induction w with
    | nil => exact ⟨1,.one,rfl⟩
    | cons crossing w ih =>
      obtain ⟨ku,hku,fu⟩ := crossing_kernel_factor crossing.index crossing.sign
      obtain ⟨kv,hkv,fv⟩ := ih
      let a := includeArtin (foldArtin (generator crossing.index crossing.sign))
      let b := includeArtin (foldArtin (ofWord w))
      have controlled : GeneratedFoldKernel (conjugate a kv) :=
        GeneratedFoldKernel.conjugate_include_generator hkv (foldCrossing crossing).index crossing.sign
      refine ⟨ku*conjugate a kv,hku.mul controlled,?_⟩
      rw [ArtinWord.ofWord_cons,foldArtin_mul,includeArtin_mul]
      change generator crossing.index crossing.sign*ofWord w = (ku*conjugate a kv)*(a*b)
      rw [fu,fv]
      change (ku*a)*(kv*b) = (ku*conjugate a kv)*(a*b)
      rw [mul_assoc ku (conjugate a kv),← mul_assoc (conjugate a kv),ArtinWord.conjugate_mul_self]
      simp only [mul_assoc]

/-- Folding has kernel generated by the outer-generator difference
and its conjugate by the middle generator. -/
theorem foldArtin_eq_one_iff_generated (u : ArtinWord 3) : foldArtin u = 1 ↔ GeneratedFoldKernel u := by
  constructor
  · intro eq
    obtain ⟨k,hk,h⟩ := exists_generatedFoldKernel_factor u
    rw [h,eq,includeArtin_one,mul_one]
    exact hk
  · intro hu
    have first : foldArtin X = 1 := by
      change foldArtin (c*a⁻¹) = 1
      rw [foldArtin_mul,foldArtin_inv]
      change generator (0 : Fin 2) .positive*(generator (0 : Fin 2) .positive)⁻¹ = 1
      exact mul_inv _
    induction hu with
    | one => rfl
    | first => exact first
    | second =>
      change foldArtin ((b*X)*b⁻¹) = 1
      rw [foldArtin_mul,foldArtin_mul,foldArtin_inv,first,mul_one,mul_inv]
    | mul _ _ left right => simp [left,right]
    | inv _ ih => simp [ih]

end Jones.TL₄
