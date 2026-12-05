import Proofs.BarNatanBasisChange

/-! Quantum bounds on the reduced tensor pairing and its inverse. -/

namespace Jones.Khovanov.BarNatanBasisChange

open ComponentGraph ChainBasis Linearization BarNatanLocalAlgebra

def gramTerm (inverse : Bool) (s t m : Labeling) : Bool :=
  if inverse then coefficient m s && coefficient m t else coefficient s m && coefficient t m

/-- The basis-change matrix times its transpose. Use the other matrix
order for the inverse pairing, since the basis change is involutive. -/
def gram (inverse : Bool) (cs : Components) (s t : Labeling) : Bool :=
  sum (labelings cs) (gramTerm inverse s t)

private def localPair (inverse a b x : Bool) : Bool :=
  if inverse then changeBasis x a && changeBasis x b else changeBasis a x && changeBasis b x

private theorem sum_map' (xs : List α) (g : α → β) (f : β → Bool) :
    sum (xs.map g) f = sum xs (fun x => f (g x)) := by
  induction xs <;> simp_all

private theorem gram_cons (inverse : Bool) (c : List Vertex) (cs : Components)
    (a b : Bool) (s t : Labeling) :
    gram inverse (c :: cs) ((c,a) :: s) ((c,b) :: t) =
      ((if c.contains mark then localPair inverse a b true
        else localPair inverse a b false ^^ localPair inverse a b true) && gram inverse cs s t) := by
  let source := (c,a) :: s
  let target := (c,b) :: t
  have branch (x : Bool) :
      sum ((labelings cs).map fun m => (c,x) :: m) (gramTerm inverse source target) =
        (localPair inverse a b x && gram inverse cs s t) := by
    rw [sum_map', gram, ← sum_and_left]
    apply sum_congr
    intro m _
    unfold source target
    cases inverse <;> simp [gramTerm, localPair, coefficient, Bool.and_assoc, Bool.and_left_comm]
  change sum (labelings (c :: cs)) (gramTerm inverse source target) = _
  by_cases marked : c.contains mark = true
  · rw [labelings, ite_eq_left marked, branch, ite_eq_left marked]
  · rw [labelings, ite_eq_right marked, sum_append, branch, branch, ite_eq_right marked,
      Bool.and_xor_distrib_right]

private theorem localPair_degree {inverse a b : Bool}
    (nonzero : (localPair inverse a b false ^^ localPair inverse a b true) = true) :
    if inverse then 0 ≤ labelWeight a + labelWeight b else labelWeight a + labelWeight b ≤ 0 := by
  cases inverse <;> cases a <;> cases b <;>
    simp_all [localPair, changeBasis, labelWeight]

private theorem head_label {c : List Vertex} {cs : Components} {l : Labeling}
    (hl : l ∈ labelings (c :: cs)) : ∃ a s, l = (c,a) :: s ∧ s ∈ labelings cs := by
  obtain ⟨hl,marked⟩ := (mem_labelings_iff _ _).mp hl
  cases l with
  | nil => simp at hl
  | cons p rest =>
    obtain ⟨rfl,proj⟩ := List.cons.inj hl
    refine ⟨p.2,rest,rfl,(mem_labelings_iff _ _).mpr ⟨proj,fun q hq => ?_⟩⟩
    exact marked q (List.mem_cons_of_mem _ hq)

/-- A nonzero pairing term has total reduced label degree at most zero.
For the inverse pairing the inequality reverses. -/
theorem gram_weight {inverse : Bool} (cs : Components) {s t : Labeling}
    (hs : s ∈ labelings cs) (ht : t ∈ labelings cs) (nonzero : gram inverse cs s t = true) :
    if inverse then 0 ≤ labelDegree s + labelDegree t else labelDegree s + labelDegree t ≤ 0 := by
  induction cs generalizing s t with
  | nil =>
    have hs' : s = [] := by simpa [labelings] using hs
    have ht' : t = [] := by simpa [labelings] using ht
    subst s t
    cases inverse <;> decide
  | cons c cs ih =>
    obtain ⟨a,s',rfl,hs'⟩ := head_label hs
    obtain ⟨b,t',rfl,ht'⟩ := head_label ht
    rw [gram_cons, Bool.and_eq_true] at nonzero
    have tail := ih hs' ht' nonzero.2
    by_cases marked : c.contains mark = true
    · simpa only [labelDegree, List.map_cons, List.sum_cons, marked, ite_true, Int.zero_add] using tail
    · have h := localPair_degree (by simpa only [ite_eq_right marked] using nonzero.1)
      have degree (x : Bool) (l : Labeling) : labelDegree ((c,x) :: l) = labelWeight x + labelDegree l := by
        change (if c.contains mark then 0 else labelWeight x) + labelDegree l = _
        rw [ite_eq_right marked]
      rw [degree, degree]
      cases inverse <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h tail ⊢ <;> omega

end Jones.Khovanov.BarNatanBasisChange
