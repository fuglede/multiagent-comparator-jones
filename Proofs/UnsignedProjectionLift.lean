import Proofs.AdjacentProjection
import Proofs.AdjacentTraceAssembly

/-! Unsigned projections permit a signed rearrangement, with the
original order of signs at each individual generator. -/

namespace Jones.AdjacentProjection

open SignedArtin SignedBraidStairs
open OverlapPartition

/-- Keep only the two specified indices of an unsigned word. -/
def indexProject (i j : Fin n) (w : List (Fin n)) : List (Fin n) :=
  w.filter fun k => k = i ∨ k = j

private theorem indexProject_symm (i j : Fin n) (w : List (Fin n)) :
    indexProject i j w = indexProject j i w := by
  simp [indexProject,or_comm]

private theorem indexProject_same (i : Fin n) (w : List (Fin n)) :
    indexProject i i w = List.replicate (w.count i) i := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    by_cases h : j = i
    · subst j
      simp [indexProject,List.replicate_succ] at ih ⊢
      rw [ih]
    · simp [indexProject,h,List.count_cons_of_ne h] at ih ⊢
      exact ih

private theorem indexProject_of_trace (i j : Fin n) (edge : i.val+1 = j.val) (w : List (Fin n)) :
    indexProject i j w = (unsignedAdjacentTrace j.val (w.map Fin.val)).map (fun b => if b then j else i) := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    have upper : k.val = j.val ↔ k = j := ⟨Fin.ext,congrArg Fin.val⟩
    have lower : k.val+1 = j.val ↔ k = i := by
      constructor
      · intro same
        exact Fin.ext (by omega)
      · intro same
        simpa [same] using edge
    by_cases h : k = j
    · subst k
      simp [indexProject,unsignedAdjacentTrace] at ih ⊢
      exact ih
    · by_cases eq : k = i
      · subst k
        simp [indexProject,unsignedAdjacentTrace,h,upper,edge] at ih ⊢
        exact ih
      · simp [indexProject,unsignedAdjacentTrace,h,eq,upper,lower] at ih ⊢
        exact ih

/-- The generator counts and the binary traces recover all unsigned
projections on single or neighboring generators. -/
theorem indexProject_eq_of_counts_and_traces {u v : List (Fin n)}
    (counts : ∀ i, u.count i = v.count i)
    (traces : ∀ k, 0 < k → k < n →
      unsignedAdjacentTrace k (u.map Fin.val) = unsignedAdjacentTrace k (v.map Fin.val))
    (i j : Fin n) (near : Near i j) : indexProject i j u = indexProject i j v := by
  have ordered (a b : Fin n) (edge : a.val+1 = b.val) : indexProject a b u = indexProject a b v := by
    rw [indexProject_of_trace a b edge,indexProject_of_trace a b edge,traces b.val (by omega) b.isLt]
  by_cases same : i = j
  · subst j
    rw [indexProject_same,indexProject_same,counts]
  unfold Near at near
  have diff : i.val ≠ j.val := fun h => same (Fin.ext h)
  by_cases forward : i.val+1 = j.val
  · exact ordered i j forward
  · rw [indexProject_symm i j u,indexProject_symm i j v]
    exact ordered j i (by omega)

private theorem indexProject_signed (i j : Fin n) (w : BraidWord n) :
    indexProject i j (w.map Crossing.index) = (project i j w).map Crossing.index := by
  rw [indexProject,List.filter_map,project]
  rfl

private theorem indexProject_append (i j : Fin n) (u v : List (Fin n)) :
    indexProject i j (u ++ v) = indexProject i j u ++ indexProject i j v :=
  List.filter_append ..

private theorem signed_prefix_distant (c : Crossing n) (order : List (Fin n)) (pre post : BraidWord n)
    (missing : ∀ a ∈ pre, a.index ≠ c.index)
    (same : ∀ i j : Fin n, Near i j →
      indexProject i j (c.index :: order) = indexProject i j ((pre ++ c :: post).map Crossing.index)) :
    ∀ a ∈ pre, a.index.val+1 < c.index.val ∨ c.index.val+1 < a.index.val := by
  intro a ha
  by_cases near : Near c.index a.index
  · have eq := (same c.index a.index near).symm
    rw [List.map_append,indexProject_append] at eq
    have rhs : indexProject c.index a.index (c.index :: order) = c.index :: indexProject c.index a.index order := by
      simp [indexProject]
    rw [rhs] at eq
    have mem : a.index ∈ indexProject c.index a.index (pre.map Crossing.index) :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem ha,by simp⟩
    have absent : c.index ∉ indexProject c.index a.index (pre.map Crossing.index) := by
      intro hx
      obtain ⟨d,hd,atIndex⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
      exact missing d hd atIndex
    cases head : indexProject c.index a.index (pre.map Crossing.index) with
    | nil => exact False.elim (List.not_mem_nil (head ▸ mem))
    | cons i rest =>
      rw [head] at eq
      have first := (List.cons.inj eq).1
      subst i
      exact False.elim (absent (head ▸ List.mem_cons_self))
  · unfold Near at near
    omega

/-- Any unsigned word with the same neighboring projections is
realizable by distant commutations of the original signed word.
The signs and their generator multiplicities are retained. -/
theorem lift_unsigned_projections (w : BraidWord n) (order : List (Fin n))
    (same : ∀ i j : Fin n, Near i j →
      indexProject i j order = indexProject i j (w.map Crossing.index)) :
    ∃ word : BraidWord n, word.map Crossing.index = order ∧ word.Perm w ∧ Equivalent w word := by
  induction order generalizing w with
  | nil =>
    cases w with
    | nil => exact ⟨[],rfl,.refl _, .refl _⟩
    | cons c w =>
      have h := same c.index c.index ⟨Nat.le_succ _,Nat.le_succ _⟩
      simp [indexProject] at h
  | cons i order ih =>
    let nearI : Near i i := ⟨Nat.le_succ _,Nat.le_succ _⟩
    have h := same i i nearI
    rw [indexProject_signed] at h
    have top : indexProject i i (i :: order) = i :: indexProject i i order := by simp [indexProject]
    rw [top] at h
    cases found : project i i w with
    | nil => simp [found] at h
    | cons c tail =>
      rw [found,List.map_cons] at h
      have atI : c.index = i := (List.cons.inj h).1.symm
      obtain ⟨pre,post,rfl,missing,_,_⟩ := List.filter_eq_cons_iff.mp found
      have miss (a : Crossing n) (ha : a ∈ pre) : a.index ≠ c.index := by
        intro sameIndex
        apply missing a ha
        change decide (a.index = i ∨ a.index = i) = true
        simp [sameIndex,atI]
      have far := signed_prefix_distant c order pre post miss (by simpa only [atI] using same)
      have reduced : ∀ a b : Fin n, Near a b →
          indexProject a b order = indexProject a b ((pre ++ post).map Crossing.index) := by
        intro a b near
        have eq := same a b near
        simp only [List.map_append,List.map_cons,indexProject_append] at eq ⊢
        by_cases keep : c.index = a ∨ c.index = b
        · have empty : indexProject a b (pre.map Crossing.index) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro idx hm selected
            obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
            have dSelected : d.index = a ∨ d.index = b := of_decide_eq_true selected
            have apart := far d hd
            unfold Near at near
            rcases keep with hc | hc <;> rcases dSelected with hd | hd
            all_goals
              have valC := congrArg Fin.val hc
              have valD := congrArg Fin.val hd
              omega
          rw [empty,List.nil_append] at eq ⊢
          have other : i = a ∨ i = b := by simpa only [atI] using keep
          simpa [indexProject,List.filter_cons,keep,other,atI] using eq
        · have other : ¬(i = a ∨ i = b) := by simpa only [atI] using keep
          simpa [indexProject,List.filter_cons,keep,other,atI] using eq
      obtain ⟨word,indices,perm,move⟩ := ih (pre ++ post) reduced
      have slide := (commute_words pre [c] (by
        intro a ha b hb
        rw [List.mem_singleton.mp hb]
        exact far a ha)).context [] post
      have front : Equivalent (pre ++ c :: post) (c :: (pre ++ post)) := by
        simpa only [List.nil_append,List.singleton_append,List.append_assoc,List.cons_append] using slide
      refine ⟨c :: word,by simp [indices,atI],?_,front.trans ?_⟩
      · exact (perm.cons c).trans List.perm_middle.symm
      · simpa only [List.append_nil,List.singleton_append] using move.context [c] []

end Jones.AdjacentProjection
