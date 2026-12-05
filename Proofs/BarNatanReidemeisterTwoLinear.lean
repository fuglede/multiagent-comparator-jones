import Proofs.BarNatanReidemeisterTwoUpdate

/-! Change of basis on the maps used to cancel an inverse crossing pair. -/

namespace Jones.Khovanov.BarNatanReidemeisterTwo

open ConcreteCube Linearization Pivot
open BarNatanBasisChange (changeCube)
open BarNatanConjugation (fiber mem_fiber fiber_nodup transform changeCube_eq_transform)
open BarNatanLocalAlgebra (changeBasis)
open Classical

noncomputable section

variable {n : Nat} (i : Fin n) (sign : Sign) (w : BraidWord n)

/-- Put a cochain in the sector with the cancelling pair smoothed vertically. -/
def includeThrough (v : Vector (State w)) : Vector (PairState i sign w) := fun s =>
  if h : Through i sign w s then v (forgetThrough i sign w s h) else false

/-- Keep only the upper sector, with both leading bits equal to one. -/
def keepUpper (v : Vector (PairState i sign w)) : Vector (PairState i sign w) := fun s =>
  if Upper i sign w s then v s else false

/-- In the idempotent basis, use the same coefficient for both labels of the circle. -/
def duplicateCircle (v : Vector (PairState i sign w)) : Vector (PairState i sign w) := fun s =>
  if h : DoubleCap i sign w s then v (removeCircle i sign w s h) else false

/-- In the monomial basis, insert the extra circle with label 1. -/
def includeCircleOne (v : Vector (PairState i sign w)) : Vector (PairState i sign w) := fun s =>
  if h : DoubleCap i sign w s then !interiorLabel i sign w s && v (removeCircle i sign w s h) else false

private theorem through_fiber (t : PairState i sign w) (h : Through i sign w t) :
    ((fiber w (tailBits t.bits)).map (throughState i sign w)).Perm (fiber (pairWord i sign w) t.bits) := by
  have nd : ((fiber w (tailBits t.bits)).map (throughState i sign w)).Nodup := by
    refine List.pairwise_map.mpr ((fiber_nodup _).imp ?_)
    intro u v ne eq
    have same := congrArg (fun s => if hs : Through i sign w s then forgetThrough i sign w s hs else u) eq
    exact ne (by simpa only [throughState_through, dite_true, forget_throughState] using same)
  apply (List.perm_ext_iff_of_nodup nd (fiber_nodup _)).mpr
  intro s
  constructor
  · rintro member
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp member
    exact mem_fiber.mpr ((congrArg (verticalBits sign) (mem_fiber.mp hu)).trans h.symm)
  · intro hm
    have bits := mem_fiber.mp hm
    have hs : Through i sign w s := by unfold Through; rw [bits]; exact h
    exact List.mem_map.mpr ⟨forgetThrough i sign w s hs,mem_fiber.mpr (congrArg tailBits bits),through_forgetState _ _ _ _ _⟩

@[simp] theorem includeThrough_at (v : Vector (State w)) (s : State w) :
    includeThrough i sign w v (throughState i sign w s) = v s := by simp [includeThrough]

/-- Vertical inclusion commutes with the tensor change of basis. -/
theorem includeThrough_change (v : Vector (State w)) :
    changeCube (includeThrough i sign w v) = includeThrough i sign w (changeCube v) := by
  funext t
  by_cases h : Through i sign w t
  · rw [changeCube_eq_transform, transform, ← sum_perm (through_fiber i sign w t h), sum_map_eq]
    simp only [includeThrough, dite_eq_left h]
    rw [changeCube_eq_transform, transform, forgetThrough_bits]
    apply sum_congr
    intro s hm
    have hs : s.bits = (forgetThrough i sign w t h).bits := mem_fiber.mp hm
    have eq := through_coefficient i sign w hs
    rw [through_forgetState] at eq
    have hS : Through i sign w (throughState i sign w s) := throughState_through i sign w s
    simp only [dite_eq_left hS, forget_throughState]
    exact congrArg (fun c => v s && c) eq
  · rw [changeCube_eq_transform, transform, includeThrough, dite_eq_right h, ← sum_false (fiber (pairWord i sign w) t.bits)]
    apply sum_congr
    intro s hm
    have hs : ¬Through i sign w s := by unfold Through at h ⊢; rwa [mem_fiber.mp hm]
    simp [includeThrough, hs]

theorem keepUpper_change (v : Vector (PairState i sign w)) :
    changeCube (keepUpper i sign w v) = keepUpper i sign w (changeCube v) := by
  funext t
  rw [changeCube_eq_transform, changeCube_eq_transform]
  by_cases h : Upper i sign w t
  · simp only [keepUpper, ite_eq_left h, transform]
    apply sum_congr
    intro s hm
    have hs : Upper i sign w s := by unfold Upper; rw [mem_fiber.mp hm]; exact h
    simp [hs]
  · simp only [keepUpper, ite_eq_right h, transform]
    rw [← sum_false (fiber (pairWord i sign w) t.bits)]
    apply sum_congr
    intro s hm
    have hs : ¬Upper i sign w s := by unfold Upper at h ⊢; rwa [mem_fiber.mp hm]
    simp [hs]

private def CircleFiber (t : PairState i sign w) (h : DoubleCap i sign w t) : List (PairState i sign w) :=
  fiber (pairWord i sign w) (removeCircle i sign w t h).bits

private theorem upper_in_fiber (t : PairState i sign w) (h : DoubleCap i sign w t) {s : PairState i sign w}
    (hs : s ∈ CircleFiber i sign w t h) : Upper i sign w s := by
  unfold Upper
  rw [mem_fiber.mp hs]
  exact removeCircle_upper i sign w t h

private def circleVariants (t : PairState i sign w) (h : DoubleCap i sign w t)
    (s : {s // s ∈ CircleFiber i sign w t h}) : List (PairState i sign w) :=
  [addCircle i sign w s.val (upper_in_fiber i sign w t h s.property) false,
   addCircle i sign w s.val (upper_in_fiber i sign w t h s.property) true]

private theorem circleVariants_perm (t : PairState i sign w) (h : DoubleCap i sign w t) :
    ((CircleFiber i sign w t h).attach.flatMap (circleVariants i sign w t h)).Perm (fiber (pairWord i sign w) t.bits) := by
  have recover (s : {s // s ∈ CircleFiber i sign w t h}) (z : PairState i sign w)
      (member : z ∈ circleVariants i sign w t h s) : ∃ hz : DoubleCap i sign w z, removeCircle i sign w z hz = s.val := by
    simp only [circleVariants, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact ⟨addCircle_caps _ _ _ _ _ _,remove_addCircle _ _ _ _ _ _⟩
  have nd : ((CircleFiber i sign w t h).attach.flatMap (circleVariants i sign w t h)).Nodup := by
    rw [List.Nodup, List.pairwise_flatMap]
    constructor
    · intro s _
      have ne : addCircle i sign w s.val (upper_in_fiber i sign w t h s.property) false ≠
          addCircle i sign w s.val (upper_in_fiber i sign w t h s.property) true := by
        intro eq
        have color := congrArg (interiorLabel i sign w) eq
        simp at color
      simp [circleVariants, ne]
    · let ls := CircleFiber i sign w t h
      have mapped : (ls.attach.map Subtype.val).Nodup := by
        rw [show ls.attach.map Subtype.val = ls from (List.attach_map_val (f := id) (l := ls)).trans (List.map_id _)]
        exact fiber_nodup _
      have attached : ls.attach.Nodup :=
        (List.pairwise_map.mp mapped).imp (fun ne he => ne (congrArg Subtype.val he))
      refine attached.imp ?_
      intro s u ne z hz z' hz' eq
      subst z'
      obtain ⟨c,cs⟩ := recover s z hz
      obtain ⟨_,cu⟩ := recover u z hz'
      exact ne (Subtype.ext (cs.symm.trans cu))
  apply (List.perm_ext_iff_of_nodup nd (fiber_nodup _)).mpr
  intro z
  rw [List.mem_flatMap, mem_fiber]
  constructor
  · rintro ⟨s,_,member⟩
    have same := mem_fiber.mp s.property
    have eq : capBits sign (tailBits s.val.bits) = t.bits := by
      rw [same, removeCircle_bits, tailBits_upper]
      exact h.symm
    simp only [circleVariants, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact eq
  · intro bits
    have hz : DoubleCap i sign w z := by unfold DoubleCap; rw [bits]; exact h
    have ordinary : removeCircle i sign w z hz ∈ CircleFiber i sign w t h := by
      apply mem_fiber.mpr
      simp only [removeCircle_bits, bits]
    refine ⟨⟨removeCircle i sign w z hz,ordinary⟩,List.mem_attach _ _,?_⟩
    simp only [circleVariants, List.mem_cons, List.not_mem_nil, or_false]
    have eq := (add_removeCircle i sign w z hz).symm
    cases label : interiorLabel i sign w z with
    | false => exact .inl (by simpa only [label] using eq)
    | true => exact .inr (by simpa only [label] using eq)

private theorem sum_circle_fiber (t : PairState i sign w) (h : DoubleCap i sign w t)
    (f : PairState i sign w → Bool) :
    sum (fiber (pairWord i sign w) t.bits) f =
      sum (CircleFiber i sign w t h).attach (fun s => sum (circleVariants i sign w t h s) f) := by
  rw [← sum_perm (circleVariants_perm i sign w t h), sum_flatMap]

/-- Copying both idempotent labels is precisely insertion of monomial label 1. -/
theorem duplicateCircle_change (v : Vector (PairState i sign w)) :
    changeCube (duplicateCircle i sign w v) = includeCircleOne i sign w (changeCube v) := by
  funext t
  by_cases h : DoubleCap i sign w t
  · rw [changeCube_eq_transform, transform, sum_circle_fiber i sign w t h]
    rw [includeCircleOne, dite_eq_left h, changeCube_eq_transform, transform]
    rw [← sum_and_left]
    let source := CircleFiber i sign w t h
    have attach : source.attach.map Subtype.val = source := (List.attach_map_val (f := id) (l := source)).trans (List.map_id _)
    change _ = sum source _
    rw [← attach, sum_map_eq]
    apply sum_congr
    intro s _
    have hs := upper_in_fiber i sign w t h s.property
    have hBits : s.val.bits = (removeCircle i sign w t h).bits := mem_fiber.mp s.property
    have compare (a : Bool) : BarNatanBasisChange.coefficient (addCircle i sign w s.val hs a).labels t.labels =
        (BarNatanBasisChange.coefficient s.val.labels (removeCircle i sign w t h).labels && changeBasis a (interiorLabel i sign w t)) := by
      have fact := addCircle_coefficient i sign w hs (removeCircle_upper i sign w t h) hBits a (interiorLabel i sign w t)
      rw [add_removeCircle] at fact
      exact fact
    have cap (a : Bool) := addCircle_caps i sign w s.val hs a
    simp only [circleVariants, sum_cons, sum_nil, Bool.xor_false, duplicateCircle, dite_eq_left (cap false),
      dite_eq_left (cap true), remove_addCircle]
    change ((v s.val && BarNatanBasisChange.coefficient (addCircle i sign w s.val hs false).labels t.labels) ^^
      (v s.val && BarNatanBasisChange.coefficient (addCircle i sign w s.val hs true).labels t.labels)) = _
    rw [compare false,compare true]
    cases interiorLabel i sign w t <;> simp [changeBasis]
  · rw [changeCube_eq_transform, transform, includeCircleOne, dite_eq_right h, ← sum_false (fiber (pairWord i sign w) t.bits)]
    apply sum_congr
    intro s hm
    have hs : ¬DoubleCap i sign w s := by unfold DoubleCap at h ⊢; rwa [mem_fiber.mp hm]
    simp [duplicateCircle, hs]

open BarNatanConjugation (quantumFiltered)

theorem includeThrough_filtered {q : Int} {v : Vector (State w)} (filtration : quantumFiltered q v) :
    quantumFiltered q (includeThrough i sign w v) := by
  intro t below
  by_cases h : Through i sign w t
  · rw [includeThrough, dite_eq_left h]
    have deg := through_quantum i sign w (forgetThrough i sign w t h)
    rw [through_forgetState] at deg
    exact filtration _ (deg ▸ below)
  · simp [includeThrough, h]

theorem keepUpper_filtered {q : Int} {v : Vector (PairState i sign w)} (filtration : quantumFiltered q v) :
    quantumFiltered q (keepUpper i sign w v) := by
  intro t below
  simp [keepUpper, filtration _ below]

theorem includeCircleOne_filtered {q : Int} {v : Vector (PairState i sign w)} (filtration : quantumFiltered q v) :
    quantumFiltered q (includeCircleOne i sign w v) := by
  intro t below
  by_cases h : DoubleCap i sign w t
  · rw [includeCircleOne, dite_eq_left h]
    have deg := addCircle_quantum i sign w (removeCircle i sign w t h) (removeCircle_upper i sign w t h) (interiorLabel i sign w t)
    rw [add_removeCircle] at deg
    cases hx : interiorLabel i sign w t with
    | false =>
      simp only [hx, Bool.false_eq_true, ↓reduceIte, Int.sub_zero] at deg
      simp [filtration _ (deg ▸ below)]
    | true => simp
  · simp [includeCircleOne, h]

end

end Jones.Khovanov.BarNatanReidemeisterTwo
