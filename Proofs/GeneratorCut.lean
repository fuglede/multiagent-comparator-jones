import Proofs.JonesCyclicInvariance
import Proofs.JonesDistantCommutation
import Proofs.SignedArtinMoves

/-!
# Grouping generators at a cut

A word segment with no occurrence of a cut generator can be stably
partitioned into the lower and upper generators using distant commutations.
-/

namespace Jones.GeneratorCut

def lower (cut : Nat) (w : BraidWord n) : BraidWord n :=
  w.filter fun c => c.index.val < cut

def upper (cut : Nat) (w : BraidWord n) : BraidWord n :=
  w.filter fun c => cut < c.index.val

/-- Removing the cut generator partitions the other crossings into the
two intervals without changing their total number. -/
theorem length_partition (cut : Nat) (w : BraidWord n)
    (absent : ∀ c ∈ w, c.index.val ≠ cut) :
    (lower cut w).length + (upper cut w).length = w.length := by
  have complement : upper cut w = w.filter (fun c => !decide (c.index.val < cut)) := by
    apply List.filter_congr
    intro c hc
    change decide (cut < c.index.val) = !decide (c.index.val < cut)
    have h := absent c hc
    by_cases low : c.index.val < cut
    · have high : ¬ cut < c.index.val := by omega
      simp [low,high]
    · have high : cut < c.index.val := by omega
      simp [low,high]
  rw [complement, ← List.length_append]
  exact (List.filter_append_perm (fun c => decide (c.index.val < cut)) w).length_eq

private def Preserves (x y : BraidWord n) : Prop :=
  MarkovEquivalent ⟨n, x⟩ ⟨n, y⟩ ∧
  jonesCoefficient ⟨n, x⟩ = jonesCoefficient ⟨n, y⟩ ∧
  ∀ routing : Crossing n → Routing,
    componentCount (x.map fun c => (c.index, routing c)) =
      componentCount (y.map fun c => (c.index, routing c))

private theorem Preserves.refl (x : BraidWord n) : Preserves x x := ⟨.refl _, rfl, fun _ => rfl⟩

private theorem Preserves.trans {x y z : BraidWord n} (xy : Preserves x y) (yz : Preserves y z) :
    Preserves x z :=
  ⟨xy.1.trans yz.1, xy.2.1.trans yz.2.1, fun routing => (xy.2.2 routing).trans (yz.2.2 routing)⟩

private theorem commute (front back : BraidWord n) (c d : Crossing n)
    (apart : c.index.val + 1 < d.index.val ∨ d.index.val + 1 < c.index.val) :
    Preserves (front ++ c :: d :: back) (front ++ d :: c :: back) := by
  refine ⟨?_, jonesCoefficient_commute_in_context front back c d apart, ?_⟩
  · have move := SignedArtin.commute_signed c.index d.index c.sign d.sign apart
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using (move.context front back).markov
  · intro routing
    simpa only [List.map_append, List.map_cons] using
      DistantResolution.componentCount_commute
        (front.map fun x => (x.index, routing x)) (back.map fun x => (x.index, routing x))
        (c.index, routing c) (d.index, routing d) apart

private theorem cycle_count (u v : ClosureRowEdges.Rows n) :
    componentCount (u ++ v) = componentCount (v ++ u) := by
  induction u generalizing v with
  | nil => simp
  | cons first tail ih =>
    rw [List.cons_append, CircularSmoothingGraph.componentCount_cons_append, List.append_assoc, ih]
    simp [List.append_assoc]

private theorem slide_right (front left right : BraidWord n) (c : Crossing n)
    (apart : ∀ d ∈ left, d.index.val + 1 < c.index.val) :
    Preserves (front ++ c :: (left ++ right)) (front ++ (left ++ c :: right)) := by
  induction left generalizing front with
  | nil => exact .refl _
  | cons d left ih =>
    have slide := commute front (left ++ right) c d (.inr (apart d (by simp)))
    have finish := ih (front ++ [d]) (fun a ha => apart a (List.mem_cons_of_mem d ha))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using slide.trans (by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using finish)

private theorem group_in_context (cut : Nat) (front word back : BraidWord n)
    (absent : ∀ c ∈ word, c.index.val ≠ cut) :
    Preserves (front ++ (word ++ back)) (front ++ (lower cut word ++ (upper cut word ++ back))) := by
  induction word generalizing front with
  | nil => exact .refl _
  | cons c word ih =>
    have grouped := ih (front ++ [c]) (fun d hd => absent d (List.mem_cons_of_mem c hd))
    have step : Preserves (front ++ c :: (word ++ back))
        (front ++ c :: (lower cut word ++ (upper cut word ++ back))) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using grouped
    by_cases low : c.index.val < cut
    · have high : ¬ cut < c.index.val := by omega
      simpa [lower, upper, low, high] using step
    · have different := absent c (by simp)
      have high : cut < c.index.val := by omega
      have slide := slide_right front (lower cut word) (upper cut word ++ back) c (by
        intro d hd
        have below : d.index.val < cut := of_decide_eq_true (List.mem_filter.mp hd).2
        omega)
      simpa [lower, upper, low, high] using step.trans slide

/-- Stable partition at a missing generator in any word segment. The move
preserves both Markov equivalence and each defining Jones coefficient. -/
theorem group (cut : Nat) (front word back : BraidWord n)
    (absent : ∀ c ∈ word, c.index.val ≠ cut) :
    MarkovEquivalent ⟨n, front ++ word ++ back⟩
      ⟨n, front ++ lower cut word ++ upper cut word ++ back⟩ ∧
    jonesCoefficient ⟨n, front ++ word ++ back⟩ =
      jonesCoefficient ⟨n, front ++ lower cut word ++ upper cut word ++ back⟩ := by
  have preserved := group_in_context cut front word back absent
  simpa only [List.append_assoc] using And.intro preserved.1 preserved.2.1

private theorem group_singleton_preserves (front back : BraidWord n) (c : Crossing n)
    (unique : ∀ d ∈ back ++ front, d.index.val ≠ c.index.val) :
    Preserves (front ++ c :: back)
      (c :: (lower c.index.val (back ++ front) ++ upper c.index.val (back ++ front))) := by
  have rotate : Preserves (front ++ c :: back) (c :: (back ++ front)) := by
    refine ⟨.step (.cycle front (c :: back)), jonesCoefficient_cycle front (c :: back), ?_⟩
    intro routing
    rw [List.map_append, ← List.cons_append, List.map_append]
    exact cycle_count _ _
  have partition := group_in_context c.index.val [c] (back ++ front) [] unique
  exact rotate.trans (by simpa only [List.append_nil, List.cons_append, List.nil_append] using partition)

/-- Put a singleton crossing first, followed by the lower and upper
subwords in their cyclic order starting just after that crossing. -/
theorem group_singleton (front back : BraidWord n) (c : Crossing n)
    (unique : ∀ d ∈ back ++ front, d.index.val ≠ c.index.val) :
    let grouped := c :: (lower c.index.val (back ++ front) ++ upper c.index.val (back ++ front))
    MarkovEquivalent ⟨n, front ++ c :: back⟩ ⟨n, grouped⟩ ∧
      jonesCoefficient ⟨n, front ++ c :: back⟩ = jonesCoefficient ⟨n, grouped⟩ :=
  let preserved := group_singleton_preserves front back c unique
  ⟨preserved.1, preserved.2.1⟩

/-- Singleton grouping preserves the circle count for any fixed routing
of each signed generator. -/
theorem componentCount_map_group_singleton (front back : BraidWord n) (c : Crossing n)
    (unique : ∀ d ∈ back ++ front, d.index.val ≠ c.index.val) (routing : Crossing n → Routing) :
    let grouped := c :: (lower c.index.val (back ++ front) ++ upper c.index.val (back ++ front))
    componentCount ((front ++ c :: back).map fun d => (d.index, routing d)) =
      componentCount (grouped.map fun d => (d.index, routing d)) :=
  (group_singleton_preserves front back c unique).2.2 routing

/-- Singleton grouping also preserves the number of components of the
actual braid closure. -/
theorem componentCount_group_singleton (front back : BraidWord n) (c : Crossing n)
    (unique : ∀ d ∈ back ++ front, d.index.val ≠ c.index.val) :
    let grouped := c :: (lower c.index.val (back ++ front) ++ upper c.index.val (back ++ front))
    componentCount ((front ++ c :: back).map fun d => (d.index, .crossed)) =
      componentCount (grouped.map fun d => (d.index, .crossed)) :=
  componentCount_map_group_singleton front back c unique (fun _ => .crossed)

/-- Split a word at the unique crossing of a generator of multiplicity one. -/
theorem split_of_count_one (w : BraidWord n) (i : Fin n)
    (once : (w.map Crossing.index).count i = 1) :
    ∃ (front : BraidWord n) (c : Crossing n) (back : BraidWord n),
      w = front ++ c :: back ∧ c.index = i ∧
        ∀ d ∈ back ++ front, d.index.val ≠ c.index.val := by
  have member : i ∈ w.map Crossing.index := List.count_pos_iff.mp (by simp [once])
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp member
  obtain ⟨front, back, rfl⟩ := List.append_of_mem hc
  simp only [List.map_append, List.map_cons, List.count_append, List.count_cons_self] at once
  refine ⟨front,c,back,rfl,rfl,?_⟩
  intro d hd equal
  have same : d.index = c.index := Fin.ext equal
  have found : c.index ∈ (back ++ front).map Crossing.index := List.mem_map.mpr ⟨d,hd,same⟩
  have positive := List.count_pos_iff.mpr found
  simp only [List.map_append, List.count_append] at positive
  omega

end Jones.GeneratorCut
