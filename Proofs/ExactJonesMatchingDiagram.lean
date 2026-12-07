import Proofs.ExactJonesMatching
import Proofs.BoundaryMatchingTransfer
import Proofs.ComponentLabelPartition

/-! Read valid partner arrays as partitions of the two boundary rows. -/

namespace Jones.ExactEvaluator

open BoundaryMatchingTransfer ComponentGraph

/-- The lower-numbered endpoint represents a pair. -/
def pairLabel (m : Matching) (i : Nat) : Nat := min i m[i]!

private theorem pairLabel_partner (h : MatchingValid n m) (hi : i < 2*n) :
    pairLabel m m[i]! = pairLabel m i := by
  simp [pairLabel,h.partner_partner i hi,Nat.min_comm]

private theorem pairLabel_eq_iff (h : MatchingValid n m) (hi : i < 2*n) (hj : j < 2*n) :
    pairLabel m i = pairLabel m j ↔ i = j ∨ i = m[j]! := by
  constructor
  · intro eq
    unfold pairLabel at eq
    rw [Nat.min_def,Nat.min_def] at eq
    split at eq <;> split at eq
    · exact .inl eq
    · exact .inr eq
    · exact .inr (by rw [← eq, h.partner_partner i hi])
    · exact .inl (by rw [← h.partner_partner i hi, eq, h.partner_partner j hj])
  · rintro (rfl | eq)
    · rfl
    · rw [eq,pairLabel_partner h hj]

/-- Each matching edge appears once, with its smaller endpoint first. -/
def pairRows (n : Nat) (m : Matching) : List (List Nat) :=
  ((List.range (2*n)).filter fun i => i < m[i]!).map fun i => [i,m[i]!]

theorem pairRows_mem (n : Nat) (m : Matching) (c : List Nat) :
    c ∈ pairRows n m ↔ ∃ i < 2*n, i < m[i]! ∧ c = [i,m[i]!] := by
  simp [pairRows,eq_comm,and_assoc]

theorem pairRows_nodup (n : Nat) (m : Matching) : (pairRows n m).Nodup :=
  (List.nodup_range.filter _).map _ (fun _ _ distinct eq => distinct (congrArg List.head! eq))

/-- The sorted two-vertex list used for an unordered matching pair. -/
def canonicalPair (x y : Nat) : List Nat := [min x y,max x y]

theorem canonicalPair_perm (x y : Nat) : (canonicalPair x y).Perm [x,y] := by
  by_cases h : x ≤ y
  · simp [canonicalPair,Nat.min_eq_left h,Nat.max_eq_right h]
  · have le := Nat.le_of_not_ge h
    simpa [canonicalPair,Nat.min_eq_right le,Nat.max_eq_left le] using
      (List.Perm.swap x y [])

@[simp] theorem mem_canonicalPair (x y z : Nat) : z ∈ canonicalPair x y ↔ z = x ∨ z = y := by
  rw [(canonicalPair_perm x y).mem_iff]
  simp

theorem canonicalPair_mem (h : MatchingValid n m) (hi : i < 2*n) :
    canonicalPair i m[i]! ∈ pairRows n m := by
  by_cases hlt : i < m[i]!
  · exact (pairRows_mem _ _ _).mpr ⟨i,hi,hlt,by
      simp [canonicalPair,Nat.min_eq_left (Nat.le_of_lt hlt),Nat.max_eq_right (Nat.le_of_lt hlt)]⟩
  · have ge := Nat.le_of_not_gt hlt
    have small := Nat.lt_of_le_of_ne ge (h.partner_ne i hi)
    have inv := h.partner_partner i hi
    exact (pairRows_mem _ _ _).mpr ⟨m[i]!,h.partner_lt i hi,by rw [inv]; exact small,by
      simp [canonicalPair,Nat.min_eq_right ge,Nat.max_eq_left ge,inv]⟩

theorem canonicalPair_of_mem (h : MatchingValid n m) {c : List Nat} (hc : c ∈ pairRows n m)
    (hi : i ∈ c) : c = canonicalPair i m[i]! := by
  obtain ⟨j,hj,hlt,rfl⟩ := (pairRows_mem _ _ _).mp hc
  have le := Nat.le_of_lt hlt
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
  rcases hi with rfl | rfl
  · simp [canonicalPair,Nat.min_eq_left le,Nat.max_eq_right le]
  · simp [canonicalPair,h.partner_partner j hj,Nat.min_eq_right le,Nat.max_eq_left le]

private theorem pairRow_labels (h : MatchingValid n m) (hi : i < 2*n) (smaller : i < m[i]!)
    (hj : j ∈ [i,m[i]!]) : j < 2*n ∧ pairLabel m j = i := by
  have label : pairLabel m i = i := Nat.min_eq_left (Nat.le_of_lt smaller)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with rfl | rfl
  · exact ⟨hi,label⟩
  · exact ⟨h.partner_lt i hi,(pairLabel_partner h hi).trans label⟩

private theorem pairRows_pair (h : MatchingValid n m) (hi : i < 2*n) :
    ∃ c ∈ pairRows n m, i ∈ c ∧ m[i]! ∈ c := by
  by_cases small : i < m[i]!
  · exact ⟨[i,m[i]!],(pairRows_mem _ _ _).mpr ⟨i,hi,small,rfl⟩,by simp,by simp⟩
  · have inv := h.partner_partner i hi
    have big : m[i]! < m[m[i]!]! := by rw [inv]; exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt small) (h.partner_ne i hi)
    exact ⟨[m[i]!,m[m[i]!]!],(pairRows_mem _ _ _).mpr ⟨m[i]!,h.partner_lt i hi,big,rfl⟩,
      by simp [inv],by simp⟩

private theorem pairRows_flatten_nodup (h : MatchingValid n m) : (pairRows n m).flatten.Nodup := by
  unfold pairRows
  generalize he : (List.range (2*n)).filter (fun i => decide (i < m[i]!)) = roots
  have nodup : roots.Nodup := he ▸ List.nodup_range.filter _
  have sub (j : Nat) (hj : j ∈ roots) : j < 2*n ∧ j < m[j]! := by simpa [← he] using hj
  clear he
  induction roots with
  | nil => simp
  | cons root roots ih =>
    rw [List.map_cons,List.flatten_cons,List.nodup_append,List.nodup_cons] at *
    have ⟨hr,small⟩ := sub root List.mem_cons_self
    refine ⟨by simp [Nat.ne_of_lt small], ih nodup.2 (fun j hj => sub j (List.mem_cons_of_mem _ hj)), ?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨row,hrow,hx'⟩ := List.mem_flatten.mp hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hrow
    have ⟨hj',smaller⟩ := sub j (List.mem_cons_of_mem _ hj)
    have toRoot := (pairRow_labels h hr small hx).2
    have toJ := (pairRow_labels h hj' smaller hx').2
    exact nodup.1 ((toRoot.symm.trans toJ) ▸ hj)

theorem pairRows_flatten_perm (h : MatchingValid n m) :
    (pairRows n m).flatten.Perm (List.range (2*n)) := by
  apply (List.perm_ext_iff_of_nodup (pairRows_flatten_nodup h) List.nodup_range).mpr
  intro i
  rw [List.mem_range]
  constructor
  · intro hi
    obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp hi
    obtain ⟨j,hj,smaller,rfl⟩ := (pairRows_mem _ _ _).mp hc
    exact (pairRow_labels h hj smaller hm).1
  · intro hi
    obtain ⟨c,hc,hm,_⟩ := pairRows_pair h hi
    exact List.mem_flatten.mpr ⟨c,hc,hm⟩

theorem pairRows_identity (n : Nat) :
    pairRows n (identityMatching n) = (List.range n).map fun i => [i,n+i] := by
  have twice : 2*n = n+n := by omega
  have all_top : ((List.range n).filter fun i => i < (identityMatching n)[i]!) = List.range n := by
    apply List.filter_eq_self.mpr
    intro i hi
    have bound := List.mem_range.mp hi
    rw [identityMatching_get n i (by omega)]
    simp [bound]
    omega
  have no_bottom : (((List.range n).map (n + ·)).filter fun i => i < (identityMatching n)[i]!) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have bound := List.mem_range.mp hj
    rw [identityMatching_get n (n+j) (by omega)]
    have ge : ¬ n+j < n := by omega
    simp [ge]
  simp only [pairRows,twice,List.range_add,List.filter_append,all_top,no_bottom,List.append_nil]
  apply List.map_inj_left.mpr
  intro i hi
  have bound := List.mem_range.mp hi
  rw [identityMatching_get n i (by omega)]
  simp [bound,Nat.add_comm]

/-- Decode the endpoint index into a side and column. -/
def matchingEndpoint (n i : Nat) : Endpoint :=
  if i < n then (false,i) else (true,i-n)

/-- The diagram represented by the raw partner array. -/
def matchingDiagram (n : Nat) (m : Matching) : Diagram :=
  (pairRows n m).map (List.map (matchingEndpoint n))

/-- Interpret the endpoint index at the chosen boundary height. -/
def matchingVertex (n r i : Nat) : Vertex :=
  let p := matchingEndpoint n i
  (if p.1 then r else 0,p.2)

def matchingIndex (n : Nat) (v : Vertex) : Nat := if v.1 = 0 then v.2 else n+v.2

@[simp] theorem matchingIndex_vertex (hr : 0 < r) (n i : Nat) :
    matchingIndex n (matchingVertex n r i) = i := by
  by_cases h : i < n
  · simp [matchingIndex,matchingVertex,matchingEndpoint,h]
  · simp [matchingIndex,matchingVertex,matchingEndpoint,h,Nat.ne_of_gt hr]
    omega

theorem matchingVertex_injective (n r : Nat) (hr : 0 < r) :
    Function.Injective (matchingVertex n r) := by
  intro i j eq
  simpa only [matchingIndex_vertex hr] using congrArg (matchingIndex n) eq

theorem boundary_matchingDiagram (n r : Nat) (m : Matching) :
    boundary r (matchingDiagram n m) = (pairRows n m).map (List.map (matchingVertex n r)) := by
  unfold boundary matchingDiagram
  simp only [List.map_map,Function.comp_def]
  rfl

/-- Vertices of the top and current boundary, in raw array order. -/
def matchingVertices (n r : Nat) : List Vertex := (List.range (2*n)).map (matchingVertex n r)

theorem matchingVertices_nodup (n r : Nat) (hr : 0 < r) : (matchingVertices n r).Nodup := by
  unfold matchingVertices List.Nodup
  exact List.nodup_range.map _ (fun _ _ h => fun eq => h (matchingVertex_injective n r hr eq))

theorem mem_matchingVertices (n r i : Nat) (hi : i < n) :
    (0,i) ∈ matchingVertices n r ∧ (r,i) ∈ matchingVertices n r := by
  unfold matchingVertices
  refine ⟨List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩,
    List.mem_map.mpr ⟨n+i,List.mem_range.mpr (by omega),?_⟩⟩
  · simp [matchingVertex,matchingEndpoint,hi]
  · have h : ¬ n+i < n := by omega
    simp [matchingVertex,matchingEndpoint,h]

/-- The initial labels classify the components in the matching diagram. -/
theorem matchingDiagram_partition (h : MatchingValid n m) (hr : 0 < r) :
    LabelPartition (matchingVertices n r) (pairLabel m ∘ matchingIndex n) (boundary r (matchingDiagram n m)) := by
  rw [boundary_matchingDiagram]
  refine ⟨?_,?_,?_⟩
  · unfold matchingVertices
    rw [← List.map_flatten]
    exact (pairRows_flatten_perm h).map _
  · intro c hc
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hc
    obtain ⟨i,_,_,rfl⟩ := (pairRows_mem _ _ _).mp hrow
    simp
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    simp only [Function.comp_apply,matchingIndex_vertex hr]
    constructor
    · rintro ⟨c,hc,hx,hy⟩
      obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hc
      obtain ⟨k,hk,hsmall,rfl⟩ := (pairRows_mem _ _ _).mp hrow
      obtain ⟨x,hx,ex⟩ := List.mem_map.mp hx
      obtain ⟨y,hy,ey⟩ := List.mem_map.mp hy
      rw [matchingVertex_injective n r hr ex] at hx
      rw [matchingVertex_injective n r hr ey] at hy
      exact (pairRow_labels h hk hsmall hx).2.trans (pairRow_labels h hk hsmall hy).2.symm
    · intro eq
      obtain ⟨c,hc,hj,partner⟩ := pairRows_pair h hj'
      refine ⟨c.map (matchingVertex n r),List.mem_map.mpr ⟨c,hc,rfl⟩,?_,List.mem_map_of_mem hj⟩
      rcases (pairLabel_eq_iff h hi' hj').mp eq with rfl | rfl
      · exact List.mem_map_of_mem hj
      · exact List.mem_map_of_mem partner

end Jones.ExactEvaluator
