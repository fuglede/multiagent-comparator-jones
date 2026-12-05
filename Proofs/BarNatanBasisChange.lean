import Proofs.BarNatanLocalAlgebra
import Proofs.KhovanovLinearization

/-!
# Bar–Natan change of basis on a reduced resolution

Tensor the local change of basis over the ordered circles of a smoothing.
The marked circle retains X in both bases.
-/

namespace Jones.Khovanov.BarNatanBasisChange

open ComponentGraph ChainBasis Linearization BarNatanLocalAlgebra

/-- Matrix coefficient of the tensor product of the circle changes of basis. -/
def coefficient : Labeling → Labeling → Bool
  | [], [] => true
  | (c, a) :: source, (d, b) :: target =>
      (c == d) && changeBasis a b && coefficient source target
  | _, _ => false

private theorem sum_map (xs : List α) (g : α → β) (f : β → Bool) :
    sum (xs.map g) f = sum xs (fun x => f (g x)) := by
  induction xs <;> simp_all

private theorem cons_mem_labelings {c : List Vertex} {cs : Components}
    {a : Bool} {s : Labeling} (h : (c, a) :: s ∈ labelings (c :: cs)) :
    s ∈ labelings cs ∧ (mark ∈ c → a = true) := by
  obtain ⟨circles, marked⟩ := (mem_labelings_iff _ _).mp h
  refine ⟨(mem_labelings_iff _ _).mpr ⟨(List.cons.inj circles).2, ?_⟩,
    marked (c, a) List.mem_cons_self⟩
  intro p hp
  exact marked p (List.mem_cons_of_mem _ hp)

/-- Summing over the same reduced basis in both directions gives the identity. -/
theorem coefficient_squared (cs : Components) {s t : Labeling}
    (hs : s ∈ labelings cs) (ht : t ∈ labelings cs) :
    (sum (labelings cs) fun m => coefficient s m && coefficient m t) = (s == t) := by
  induction cs generalizing s t with
  | nil =>
    have hs' : s = [] := by simpa [labelings] using hs
    have ht' : t = [] := by simpa [labelings] using ht
    subst s t
    rfl
  | cons c cs ih =>
    obtain ⟨p, s, rfl⟩ : ∃ p s', s = p :: s' := by
      cases s with
      | nil => have := ((mem_labelings_iff _ _).mp hs).1; simp at this
      | cons p rest => exact ⟨p, rest, rfl⟩
    obtain ⟨q, t, rfl⟩ : ∃ q t', t = q :: t' := by
      cases t with
      | nil => have := ((mem_labelings_iff _ _).mp ht).1; simp at this
      | cons q rest => exact ⟨q, rest, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : Bool, p = (c, a) := by
      have h := (List.cons.inj ((mem_labelings_iff _ _).mp hs).1).1
      exact ⟨p.2, Prod.ext h rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Bool, q = (c, b) := by
      have h := (List.cons.inj ((mem_labelings_iff _ _).mp ht).1).1
      exact ⟨q.2, Prod.ext h rfl⟩
    subst p q
    obtain ⟨hs, markedS⟩ := cons_mem_labelings hs
    obtain ⟨ht, markedT⟩ := cons_mem_labelings ht
    have branch (x : Bool) :
        (sum ((labelings cs).map fun m => (c, x) :: m) fun m =>
          coefficient ((c, a) :: s) m && coefficient m ((c, b) :: t)) =
        (changeBasis a x && changeBasis x b && (s == t)) := by
      rw [sum_map, ← ih hs ht, ← sum_and_left]
      apply sum_congr
      intro m _
      simp [coefficient, Bool.and_assoc, Bool.and_left_comm]
    by_cases marked : mark ∈ c
    · rw [labelings, ite_eq_left (List.contains_iff_mem.mpr marked), branch]
      simp [markedS marked, markedT marked, changeBasis]
    · rw [labelings, ite_eq_right (fun h => marked (List.contains_iff_mem.mp h)),
        sum_append, branch, branch, ← Bool.and_xor_distrib_right, changeBasis_squared]
      apply Bool.eq_iff_iff.mpr
      simp [Bool.and_eq_true, beq_iff_eq]

end Jones.Khovanov.BarNatanBasisChange
