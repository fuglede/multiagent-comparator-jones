import Proofs.KhovanovPivot
import Proofs.KhovanovParity

namespace Jones.Khovanov.Pivot.Entry

variable {α : Type} [DecidableEq α] {d : Complex α} (e : Entry d)

/-- Restrict an index to the coordinates retained by the pivot. -/
def survivingIndex (a : α) : Option e.Surviving :=
  if h : a ≠ e.source ∧ a ≠ e.target then some ⟨a, h⟩ else none

/-- After a pivot, keep the surviving basis indices in their original order. -/
def remaining (nodes : List α) : List e.Surviving := nodes.filterMap e.survivingIndex

theorem mem_remaining (nodes : List α) (a : e.Surviving) :
    a ∈ e.remaining nodes ↔ a.val ∈ nodes := by
  constructor
  · intro hm
    obtain ⟨b, hb, eq⟩ := List.mem_filterMap.mp hm
    unfold survivingIndex at eq
    split at eq
    · obtain rfl := Option.some.inj eq
      exact hb
    · cases eq
  · intro hm
    refine List.mem_filterMap.mpr ⟨a.val, hm, ?_⟩
    rw [survivingIndex, dite_eq_left a.property]

private theorem remaining_map_val (nodes : List α) :
    (e.remaining nodes).map Subtype.val = nodes.filter (fun a => decide (a ≠ e.source ∧ a ≠ e.target)) := by
  induction nodes with
  | nil => rfl
  | cons a rest ih =>
    simp only [remaining, List.filterMap_cons, List.filter_cons]
    unfold remaining at ih
    by_cases h : a ≠ e.source ∧ a ≠ e.target
    · rw [survivingIndex, dite_eq_left h]
      simp only [List.map_cons, ih, decide_eq_true_eq, ite_eq_left h]
    · rw [survivingIndex, dite_eq_right h]
      simp only [ih, decide_eq_true_eq, h, ite_false]

theorem remaining_nodup (nodes : List α) (nd : nodes.Nodup) : (e.remaining nodes).Nodup := by
  have hn : ((e.remaining nodes).map Subtype.val).Nodup := by
    rw [e.remaining_map_val]
    exact nd.filter _
  exact (List.pairwise_map.mp hn).imp fun ne eq => ne (congrArg Subtype.val eq)

theorem remaining_perm (nodes : List α) (nd : nodes.Nodup)
    (source : e.source ∈ nodes) (target : e.target ∈ nodes) :
    nodes.Perm (e.source :: e.target :: (e.remaining nodes).map Subtype.val) := by
  let rest := (nodes.erase e.source).erase e.target
  have ht : e.target ∈ nodes.erase e.source :=
    (nd.mem_erase_iff).mpr ⟨e.distinct.symm, target⟩
  have reorder : nodes.Perm (e.source :: e.target :: rest) :=
    (List.perm_cons_erase source).trans (.cons _ (List.perm_cons_erase ht))
  refine reorder.trans (.cons _ (.cons _ ?_))
  have restNodup : rest.Nodup := (nd.erase _).erase _
  have remainingNodup : ((e.remaining nodes).map Subtype.val).Nodup := by
    rw [e.remaining_map_val]
    exact nd.filter _
  apply (List.perm_ext_iff_of_nodup restNodup remainingNodup).mpr
  intro a
  rw [e.remaining_map_val, List.mem_filter, decide_eq_true_eq]
  change a ∈ (nodes.erase e.source).erase e.target ↔ _
  rw [(nd.erase e.source).mem_erase_iff, nd.mem_erase_iff]
  exact ⟨fun ⟨hy, hx, hn⟩ => ⟨hn, hx, hy⟩, fun ⟨hn, hx, hy⟩ => ⟨hy, hx, hn⟩⟩

theorem remaining_length (nodes : List α) (nd : nodes.Nodup)
    (source : e.source ∈ nodes) (target : e.target ∈ nodes) :
    (e.remaining nodes).length + 2 = nodes.length := by
  have len := (e.remaining_perm nodes nd source target).length_eq
  simp only [List.length_cons, List.length_map] at len
  omega

/-- Deleting a pair in adjacent homological degrees and the same quantum
degree leaves each signed basis count unchanged. -/
theorem remaining_euler (nodes : List α) (nd : nodes.Nodup)
    (source : e.source ∈ nodes) (target : e.target ∈ nodes)
    (grade : α → Int × Int) (edgeGrade : grade e.target = ((grade e.source).1 + 1, (grade e.source).2))
    (q : Int) :
    rankEulerCoefficient ((e.remaining nodes).map (fun a => grade a.val)) q =
      rankEulerCoefficient (nodes.map grade) q := by
  have eq := (e.remaining_perm nodes nd source target).map grade
  change (nodes.map grade).Perm
    (grade e.source :: grade e.target :: ((e.remaining nodes).map Subtype.val).map grade) at eq
  rw [List.map_map] at eq
  unfold rankEulerCoefficient parityRank
  rw [eq.countP_eq, eq.countP_eq]
  simp only [List.countP_cons, edgeGrade]
  by_cases same : (grade e.source).2 = q
  · by_cases even : (grade e.source).1 % 2 = 0
    · have odd : ((grade e.source).1 + 1) % 2 = 1 := by omega
      simp [same, even, odd]
      omega
    · have odd : (grade e.source).1 % 2 = 1 := by omega
      have even' : ((grade e.source).1 + 1) % 2 = 0 := by omega
      simp [same, odd, even']
      omega
  · simp [same]

end Jones.Khovanov.Pivot.Entry
