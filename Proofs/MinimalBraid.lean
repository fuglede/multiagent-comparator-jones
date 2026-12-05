import Proofs.ClosurePermutation

namespace Jones.MinimalBraid

open ClosurePermutation

def UsesEveryGenerator (word : BraidWord n) : Prop :=
  ∀ i : Fin n, i ∈ word.map Crossing.index

private theorem swap_side (cut i x : Nat) (different : i ≠ cut) :
    swap i x ≤ cut ↔ x ≤ cut := by
  unfold swap
  split <;> first | omega | (split <;> omega)

private theorem follow_side (indices : List (Fin n)) (cut x : Nat)
    (miss : ∀ i ∈ indices, i.val ≠ cut) :
    follow indices x ≤ cut ↔ x ≤ cut := by
  induction indices generalizing x with
  | nil => rfl
  | cons i indices ih =>
    change follow indices (swap i.val x) ≤ cut ↔ x ≤ cut
    exact (ih _ (fun j hj => miss j (List.mem_cons_of_mem _ hj))).trans
      (swap_side cut i.val x (miss i List.mem_cons_self))

private theorem connected_side (indices : List (Fin n)) (cut : Nat)
    (miss : ∀ i ∈ indices, i.val ≠ cut)
    {v w : Vertex}
    (path : ComponentGraph.Connected
      ((List.range (n + 1)).map fun x => ((0, x), (0, follow indices x))) v w) :
    v.2 ≤ cut ↔ w.2 ≤ cut := by
  induction path with
  | refl => exact Iff.rfl
  | @edge a b h =>
    obtain ⟨x, _, h⟩ := List.mem_map.mp h
    cases (congrArg Prod.fst h)
    cases (congrArg Prod.snd h)
    exact (follow_side indices cut x miss).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-- Missing an Artin generator leaves a cut invariant in the strand permutation. -/
theorem usesEveryGenerator_of_knot (word : BraidWord n) (knot : IsKnot ⟨n, word⟩) :
    UsesEveryGenerator word := by
  intro i
  apply Classical.byContradiction
  intro absent
  let indices := word.map Crossing.index
  have miss (j : Fin n) (h : j ∈ indices) : j.val ≠ i.val := by
    intro eq
    exact absent (Fin.ext eq ▸ h)
  let x : Fin (n + 1) := ⟨i.val, by have := i.isLt; omega⟩
  let y : Fin (n + 1) := ⟨i.val + 1, by have := i.isLt; omega⟩
  have h := (isKnot_iff_singleCycle ⟨n, word⟩).mp knot x y
  have side := connected_side indices i.val miss h
  simp [x, y] at side
  omega

private theorem word_length_ge (word : BraidWord n) (coverage : UsesEveryGenerator word) :
    n ≤ word.length := by
  have h : List.finRange n ⊆ word.map Crossing.index := fun i _ => coverage i
  simpa using (List.nodup_finRange n).length_le_of_subset h

/-- If every generator appears and there are exactly as many letters as
gaps, cycle the rightmost generator to the end and destabilize. -/
theorem isUnknot_of_coverage_length (word : BraidWord n)
    (coverage : UsesEveryGenerator word) (length : word.length = n) :
    IsUnknot ⟨n, word⟩ := by
  induction n with
  | zero =>
    have hn := List.length_eq_zero_iff.mp length
    subst word
    exact .refl _
  | succ n ih =>
    obtain ⟨c, hc, hlast⟩ := List.mem_map.mp (coverage (Fin.last n))
    obtain ⟨front, back, hw⟩ := List.append_of_mem hc
    let trimmed := back ++ front
    have trimmedLen : trimmed.length = n := by
      rw [hw] at length
      simp only [trimmed, List.length_append, List.length_cons] at length ⊢
      omega
    have other (d : Crossing (n + 1)) (h : d ∈ trimmed) : d.index.val < n := by
      apply Classical.byContradiction
      intro hval
      have hd : d.index = Fin.last n := by
        apply Fin.ext
        have hd := d.index.isLt
        simp only [Fin.val_last]
        omega
      have allTrimmed : UsesEveryGenerator trimmed := by
        intro j
        by_cases he : j = Fin.last n
        · exact List.mem_map.mpr ⟨d, h, hd.trans he.symm⟩
        · obtain ⟨letter, hm, hi⟩ := List.mem_map.mp (coverage j)
          rw [hw] at hm
          rcases List.mem_append.mp hm with hm | hm
          · exact List.mem_map.mpr ⟨_, List.mem_append_right _ hm, hi⟩
          · rcases List.mem_cons.mp hm with rfl | hm
            · exact (he (hi.symm.trans hlast)).elim
            · exact List.mem_map.mpr ⟨_, List.mem_append_left _ hm, hi⟩
      have impossible := word_length_ge trimmed allTrimmed
      omega
    let lower : BraidWord n := trimmed.pmap (fun d hd => ⟨⟨d.index.val, hd⟩, d.sign⟩) other
    have widen : lower.map Crossing.widen = trimmed := by
      unfold lower
      rw [List.map_pmap]
      change trimmed.pmap (fun d _ => d) other = trimmed
      rw [List.pmap_eq_map, List.map_id']
    have lowerCoverage : UsesEveryGenerator lower := by
      intro i
      obtain ⟨letter, hm, hi⟩ := List.mem_map.mp (coverage i.castSucc)
      rw [hw] at hm
      have hm' : letter ∈ trimmed := by
        rcases List.mem_append.mp hm with hm | hm
        · exact List.mem_append_right _ hm
        · rcases List.mem_cons.mp hm with he | hm
          · have hg := congrArg Fin.val (hi.symm.trans ((congrArg Crossing.index he).trans hlast))
            have hiLT := i.isLt
            simp only [Fin.val_last, Fin.val_castSucc] at hg
            omega
          · exact List.mem_append_left _ hm
      have hm'' := List.mem_pmap_of_mem (H := other)
        (f := fun d hd => (⟨⟨d.index.val, hd⟩, d.sign⟩ : Crossing n)) hm'
      exact List.mem_map.mpr ⟨_, hm'', Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) hi)⟩
    have hlo : IsUnknot ⟨n, lower⟩ := ih lower lowerCoverage (by simpa [lower] using trimmedLen)
    have hcycle : MarkovEquivalent ⟨n + 1, word⟩ ⟨n + 1, trimmed ++ [c]⟩ := by
      simpa [hw, trimmed, List.append_assoc] using
        (MarkovEquivalent.step (MarkovStep.cycle (front ++ [c]) back))
    have hstab : MarkovEquivalent ⟨n, lower⟩ ⟨n + 1, trimmed ++ [c]⟩ := by
      have h := MarkovEquivalent.step (MarkovStep.stabilize lower c.sign)
      rw [widen] at h
      cases c
      simp only at hlast
      subst_vars
      exact h
    exact .trans hcycle (.trans hstab.symm hlo)

theorem isUnknot_of_knot_length (word : BraidWord n) (knot : IsKnot ⟨n, word⟩)
    (length : word.length = n) : IsUnknot ⟨n, word⟩ :=
  isUnknot_of_coverage_length word (usesEveryGenerator_of_knot word knot) length

end Jones.MinimalBraid
