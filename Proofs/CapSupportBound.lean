import Proofs.DisjointCapSwitch
import Proofs.KhovanovAdequacy
import Proofs.SmoothingIdentityDiagram

/-! A bound on closure circles in terms of caps and their distinct gaps. -/

namespace Jones.CapSupportBound

open SmoothingOrientation DisjointCapSwitch

def capCount (rows : List (SmoothRow n)) : Nat := rows.countP Prod.snd

/-- The indices carrying at least one cap and cup in the smoothing. -/
def capSupport : List (SmoothRow n) → List (Fin n)
  | (i,true)::rest => if i ∈ capSupport rest then capSupport rest else i :: capSupport rest
  | _::rest => capSupport rest
  | [] => []

theorem mem_capSupport (rows : List (SmoothRow n)) (i : Fin n) :
    i ∈ capSupport rows ↔ (i,true) ∈ rows := by
  induction rows generalizing i with
  | nil => simp [capSupport]
  | cons row rest ih =>
    obtain ⟨j,cup⟩ := row
    cases cup
    · simp [capSupport,ih]
    · by_cases present : j ∈ capSupport rest
      · have tail := (ih j).mp present
        simp only [capSupport,ih,ite_eq_left tail,List.mem_cons,Prod.mk.injEq,and_true]
        exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ tail) id⟩
      · simp [capSupport,present,ih]

theorem capSupport_nodup (rows : List (SmoothRow n)) : (capSupport rows).Nodup := by
  induction rows with
  | nil => simp [capSupport]
  | cons row rest ih =>
    obtain ⟨i,cup⟩ := row
    cases cup
    · exact ih
    · by_cases present : i ∈ capSupport rest <;> simp [capSupport,present,ih]

private theorem component_count_cons_vertical (rows : List (SmoothRow n)) (i : Fin n) :
    componentCount (((i,false)::rows).map toRouting) = componentCount (rows.map toRouting) :=
  SmoothingBlockReduction.componentCount_vertical_cons i _

/-- The first cap at a gap merges circles. Each additional cap
can add at most one. For disjoint cap pairs this bound is exact. -/
theorem components_add_support (rows : List (SmoothRow n)) :
    componentCount (rows.map toRouting) + 2 * (capSupport rows).length ≤ n+1+capCount rows ∧
      (DisjointCaps rows →
        componentCount (rows.map toRouting) + 2 * (capSupport rows).length = n+1+capCount rows) := by
  induction rows with
  | nil =>
    simp [capSupport,capCount,Jones.Khovanov.Adequacy.componentCount_nil]
  | cons row rest ih =>
    obtain ⟨i,cup⟩ := row
    have disjointTail (b : Bool) (disjoint : DisjointCaps ((i,b)::rest)) : DisjointCaps rest :=
      fun a b ha hb ne => disjoint a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) ne
    cases cup
    · simp only [capSupport,capCount,List.countP_cons,Bool.false_eq_true,ite_false,Nat.add_zero,
        component_count_cons_vertical]
      exact ⟨ih.1,fun h => ih.2 (disjointTail false h)⟩
    · let vert := (i,false)::rest
      have vertRow : vert[0]? = some (i,false) := rfl
      have verticalCount := component_count_cons_vertical rest i
      by_cases existsCap : i ∈ capSupport rest
      · have present : (i,true) ∈ vert :=
          List.mem_cons_of_mem _ ((mem_capSupport rest i).mp existsCap)
        have bound := componentCount_switch vert vertRow
        change componentCount (((i,false)::rest).map toRouting)+1 = componentCount (((i,true)::rest).map toRouting) ∨
          componentCount (((i,true)::rest).map toRouting)+1 = componentCount (((i,false)::rest).map toRouting) at bound
        rw [verticalCount] at bound
        simp only [capSupport,ite_eq_left existsCap,capCount,List.countP_cons,ite_true]
        refine ⟨by have tail := ih.1; unfold capCount at tail; omega,?_⟩
        intro disjoint
        have old : DisjointCaps vert := by
          intro a b ha hb ne
          apply disjointTail true disjoint a b _ _ ne
          · exact (List.mem_cons.mp ha).resolve_left (by simp)
          · exact (List.mem_cons.mp hb).resolve_left (by simp)
        have h := split_if_cap vert vertRow old present
        change componentCount (((i,false)::rest).map toRouting)+1 =
          componentCount (((i,true)::rest).map toRouting) at h
        rw [verticalCount] at h
        rw [← h]
        have exactTail := ih.2 (disjointTail true disjoint)
        unfold capCount at exactTail
        omega
      · have absent : (i,true) ∉ vert := by
          simp only [vert,List.mem_cons,Prod.mk.injEq,Bool.true_eq_false,and_false,false_or,
            ← mem_capSupport rest i,existsCap,not_false_eq_true]
        have h := merge_if_no_cap vert vertRow absent
        change componentCount (((i,true)::rest).map toRouting)+1 =
          componentCount (((i,false)::rest).map toRouting) at h
        rw [verticalCount] at h
        simp only [capSupport,ite_eq_right existsCap,capCount,List.countP_cons,ite_true,List.length_cons]
        refine ⟨by have tail := ih.1; unfold capCount at tail; omega,?_⟩
        intro disjoint
        have exactTail := ih.2 (disjointTail true disjoint)
        unfold capCount at exactTail
        omega

end Jones.CapSupportBound
