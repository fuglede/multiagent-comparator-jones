import Proofs.BridgeCoarsening
import Proofs.KhovanovDiagnostics

namespace Jones.Khovanov.Diagnostics

abbrev Unchanged := List (Nat × Nat)
abbrev Exceptional := Nat × Nat × Nat
private abbrev OwnerClassification := Unchanged × Option Exceptional

private def recordOwner (fine coarse : Resolution) (owners : Array (List Nat)) (i : Nat) :
    Except String (Array (List Nat)) := do
  let some v := fine.circles[i]!.head? | throw "Empty resolution circle."
  let some j := coarse.circles.findIdx? (·.contains v)
    | throw "A circle has no coarse image."
  unless fine.circles[i]!.all coarse.circles[j]!.contains do
    throw "The two resolutions do not give a coarsening."
  return owners.modify j (i :: ·)

private def classifyOwner (owners : Array (List Nat)) (state : OwnerClassification) (j : Nat) :
    Except String OwnerClassification :=
  match owners[j]! with
  | [i] => .ok ((i,j) :: state.1, state.2)
  | [i,k] => if state.2.isSome then .error "Two pairs of circles change at one saddle."
    else .ok (state.1, some (i,k,j))
  | _ => .error "A coarse circle has a fiber of unexpected size."

private def finishOwners (state : OwnerClassification) : Except String (Unchanged × Exceptional) :=
  match state with
  | (unchanged, some (i,k,j)) => .ok (unchanged,i,k,j)
  | (_, none) => .error "The saddle changes no circle pair."

private def collectOwners (fine coarse : Resolution) : Except String (Array (List Nat)) :=
  (List.range fine.circles.size).foldlM (recordOwner fine coarse)
    (Array.replicate coarse.circles.size [])

private def classifyOwners (owners : Array (List Nat)) : Except String OwnerClassification :=
  (List.range owners.size).foldlM (classifyOwner owners) ([],none)

private theorem until_range_eq_foldlM {α : Type} (n : Nat) (f : α → Nat → Except String α) (init : α) :
    (forIn [:n] init (fun i a => ForInStep.yield <$> f a i)) =
      (List.range n).foldlM f init := by
  simp [List.range_eq_range']

private theorem coarsening_stages (fine coarse : Resolution) :
    coarsening fine coarse = (do
      let owners ← collectOwners fine coarse
      let classified ← classifyOwners owners
      finishOwners classified) := by
  unfold coarsening
  simp only [collectOwners, classifyOwners, ← until_range_eq_foldlM]
  congr 1
  · congr 1
    funext j acc
    unfold recordOwner
    cases fine.circles[j]!.head? with
    | none => rfl
    | some v =>
      cases hf : coarse.circles.findIdx? (fun g => g.contains v) with
      | none => simp only [hf] <;> rfl
      | some k =>
        by_cases h : fine.circles[j]!.all coarse.circles[k]!.contains
        · simp only [hf,h,ite_true] <;> rfl
        · simp only [hf,h] <;> rfl
  · funext owners
    congr 1
    · congr 1
      funext j acc
      unfold classifyOwner
      rcases owners[j]! with _ | ⟨i, _ | ⟨k, _ | ⟨l, rest⟩⟩⟩
      · rfl
      · rfl
      · by_cases h : acc.2.isSome
        · simp only [h,ite_true] <;> rfl
        · simp only [h] <;> rfl
      · rfl
    · funext acc
      rcases acc with ⟨unchanged, none | ⟨i,k,j⟩⟩ <;> rfl

end Jones.Khovanov.Diagnostics

namespace Jones.Khovanov.Diagnostics

open ComponentGraph ResolutionLabelDegree

private structure OwnerIndexing (fine coarse : Resolution) where
  owner : Nat → Nat
  inRange : ∀ i, i < fine.circles.size → owner i < coarse.circles.size
  records : ∀ i, i < fine.circles.size → ∀ owners,
    recordOwner fine coarse owners i = .ok (owners.modify (owner i) (i :: ·))
  contains : ∀ i, i < fine.circles.size → ∀ j, j < coarse.circles.size →
    (owner i = j ↔ fine.circles[i]! ⊆ coarse.circles[j]!)

private theorem findOwner_exists (fine coarse : Resolution)
    (fineNonempty : ∀ f ∈ fine.circles.toList, f ≠ [])
    (coarseNonempty : ∀ c ∈ coarse.circles.toList, c ≠ [])
    (coarseNodup : coarse.circles.toList.flatten.Nodup)
    (parent : ∀ f ∈ fine.circles.toList, ∃ c ∈ coarse.circles.toList, f ⊆ c) :
    Nonempty (OwnerIndexing fine coarse) := by
  classical
  have candidate (i : Nat) (hi : i < fine.circles.size) :
      ∃ j, j < coarse.circles.size ∧
        (∀ owners, recordOwner fine coarse owners i = .ok (owners.modify j (i :: ·))) ∧
        ∀ k, k < coarse.circles.size → (j = k ↔ fine.circles[i]! ⊆ coarse.circles[k]!) := by
    let f := fine.circles[i]!
    have hf : f ∈ fine.circles.toList := by
      change fine.circles[i]! ∈ fine.circles.toList
      rw [getElem!_pos fine.circles i hi]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)
    obtain ⟨c,hc,sub⟩ := parent f hf
    have nonempty := fineNonempty f hf
    have hhead : f.head? = some (f.headD (0,0)) := by
      cases eq : f with
      | nil => exact (nonempty eq).elim
      | cons => rfl
    have hx : f.headD (0,0) ∈ f := block_head_mem nonempty
    let j := coarse.circles.findIdx (fun g => g.contains (f.headD (0,0)))
    have hj : coarse.circles.findIdx? (fun g => g.contains (f.headD (0,0))) = some j :=
      Array.findIdx?_eq_some_of_exists ⟨c,Array.mem_toList_iff.mp hc, List.contains_iff_mem.mpr (sub hx)⟩
    obtain ⟨hjLt,hMember,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp hj
    have hjMem : coarse.circles[j]! ∈ coarse.circles.toList := by
      rw [getElem!_pos coarse.circles j hjLt]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem hjLt)
    have hVertex : f.headD (0,0) ∈ coarse.circles[j]! := by
      rw [getElem!_pos coarse.circles j hjLt]
      exact List.contains_iff_mem.mp hMember
    have hjEq : coarse.circles[j]! = c :=
      component_eq_of_mem _ coarseNodup hjMem hc hVertex (sub hx)
    have hjSub : f ⊆ coarse.circles[j]! := by simpa only [hjEq] using sub
    have test : f.all coarse.circles[j]!.contains = true := by
      exact List.all_eq_true.mpr (fun x hx' => List.contains_iff_mem.mpr (hjSub hx'))
    refine ⟨j,hjLt,?_,?_⟩
    · intro owners
      unfold recordOwner
      change ((do
        let some v := f.head? | throw "Empty resolution circle."
        let some k := coarse.circles.findIdx? (fun (g : List Vertex) => g.contains v)
          | throw "A circle has no coarse image."
        unless f.all coarse.circles[k]!.contains do
          throw "The two resolutions do not give a coarsening."
        return owners.modify k (i :: ·)) : Except String (Array (List Nat))) = _
      rw [hhead]
      simp only [hj, test, ite_true]
      rfl
    · intro k hk
      refine ⟨fun h => h ▸ hjSub, ?_⟩
      intro hkSub
      have hkMem : coarse.circles[k]! ∈ coarse.circles.toList := by
        rw [getElem!_pos coarse.circles k hk]
        exact Array.mem_toList_iff.mpr (Array.getElem_mem hk)
      have eq := component_eq_of_mem _ coarseNodup hjMem hkMem hVertex (hkSub hx)
      have blockNodup := blocks_nodup_of_flatten _ coarseNodup coarseNonempty
      rw [getElem!_pos coarse.circles j hjLt, getElem!_pos coarse.circles k hk] at eq
      have eq' : coarse.circles.toList[j]'(by simpa using hjLt) =
          coarse.circles.toList[k]'(by simpa using hk) := eq
      exact blockNodup.getElem_inj.mp eq'
  let owner (i : Nat) : Nat := if hi : i < fine.circles.size then (candidate i hi).choose else 0
  have facts (i : Nat) (hi : i < fine.circles.size) := (candidate i hi).choose_spec
  refine ⟨⟨owner,?_,?_,?_⟩⟩
  · intro i hi
    simpa only [owner, dite_eq_left hi] using (facts i hi).1
  · intro i hi
    simpa only [owner, dite_eq_left hi] using (facts i hi).2.1
  · intro i hi
    simpa only [owner, dite_eq_left hi] using (facts i hi).2.2

private def binOwners (owner : Nat → Nat) (input : List Nat) (init : Array (List Nat)) :
    Array (List Nat) :=
  input.foldl (fun owners i => owners.modify (owner i) (i :: ·)) init

private theorem binOwners_size (owner : Nat → Nat) (input : List Nat) (init : Array (List Nat)) :
    (binOwners owner input init).size = init.size := by
  induction input generalizing init with
  | nil => rfl
  | cons i rest ih =>
    change (binOwners owner rest (init.modify (owner i) (i :: ·))).size = init.size
    rw [ih, Array.size_modify]

private theorem binOwners_content (owner : Nat → Nat) (input : List Nat) (init : Array (List Nat))
    (j : Nat) (hj : j < init.size) :
    (binOwners owner input init)[j]! =
      (input.reverse.filter (fun i => owner i == j)) ++ init[j]! := by
  induction input generalizing init with
  | nil => simp [binOwners]
  | cons i rest ih =>
    have hj' : j < (init.modify (owner i) (i :: ·)).size := by simpa
    change (binOwners owner rest (init.modify (owner i) (i :: ·)))[j]! = _
    rw [ih _ hj', List.reverse_cons, List.filter_append, List.append_assoc,
      getElem!_pos (init.modify (owner i) (i :: ·)) j hj', getElem!_pos init j hj, Array.getElem_modify]
    by_cases h : owner i = j
    · simp [h]
    · simp [h]

private theorem recordOwners_fold {fine coarse : Resolution} (map : OwnerIndexing fine coarse)
    (input : List Nat) (bounded : ∀ i ∈ input, i < fine.circles.size) (init : Array (List Nat)) :
    input.foldlM (recordOwner fine coarse) init = .ok (binOwners map.owner input init) := by
  induction input generalizing init with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldlM_cons, map.records i (bounded i (.head _))]
    exact ih (fun k hk => bounded k (.tail _ hk)) _

private theorem collectOwners_content {fine coarse : Resolution} (map : OwnerIndexing fine coarse) :
    ∃ owners, collectOwners fine coarse = .ok owners ∧
      owners.size = coarse.circles.size ∧
      ∀ j, j < owners.size → owners[j]! =
        (List.range fine.circles.size).reverse.filter (fun i => map.owner i == j) := by
  let init : Array (List Nat) := Array.replicate coarse.circles.size []
  let owners := binOwners map.owner (List.range fine.circles.size) init
  have size : owners.size = coarse.circles.size :=
    (binOwners_size _ _ _).trans (Array.size_replicate)
  refine ⟨owners,recordOwners_fold map _ (fun i hi => List.mem_range.mp hi) _,size,?_⟩
  intro j hj
  have hjInit : j < init.size := by simpa only [owners, binOwners_size] using hj
  change (binOwners map.owner (List.range fine.circles.size) init)[j]! = _
  rw [binOwners_content _ _ _ _ hjInit, getElem!_pos init j hjInit]
  simp [init]

end Jones.Khovanov.Diagnostics

namespace Jones.Khovanov.Diagnostics

private def singletonPairs (owners : Array (List Nat)) (joined : Nat) (indices : List Nat) :
    Unchanged :=
  (indices.reverse.filter (· != joined)).map fun j => (owners[j]!.headD 0,j)

private theorem classifyOwners_fold (owners : Array (List Nat)) (joined a b : Nat)
    (double : owners[joined]! = [a,b])
    (single : ∀ j, j < owners.size → j ≠ joined → ∃ i, owners[j]! = [i])
    (indices : List Nat) (valid : ∀ j ∈ indices, j < owners.size) (nd : indices.Nodup)
    (state : OwnerClassification) (safe : joined ∈ indices → state.2 = none) :
    indices.foldlM (classifyOwner owners) state =
      .ok (singletonPairs owners joined indices ++ state.1,
        if joined ∈ indices then some (a,b,joined) else state.2) := by
  induction indices generalizing state with
  | nil => cases state <;> simp [singletonPairs] <;> rfl
  | cons j rest ih =>
    have restValid (k : Nat) (hk : k ∈ rest) := valid k (.tail _ hk)
    have restNodup := (List.nodup_cons.mp nd).2
    by_cases same : j = joined
    · subst j
      have unset := safe (.head _)
      have outside := (List.nodup_cons.mp nd).1
      rw [List.foldlM_cons]
      have hStep : classifyOwner owners state joined = .ok (state.1,some (a,b,joined)) := by
        simp [classifyOwner, double, unset]
      rw [hStep]
      change rest.foldlM (classifyOwner owners) (state.1,some (a,b,joined)) = _
      rw [ih restValid restNodup _ (fun h => (outside h).elim)]
      simp [singletonPairs, List.reverse_cons, outside]
    · obtain ⟨i,hi⟩ := single j (valid j (.head _)) same
      rw [List.foldlM_cons]
      have hStep : classifyOwner owners state j = .ok ((i,j)::state.1,state.2) := by
        simp [classifyOwner, hi]
      rw [hStep]
      change rest.foldlM (classifyOwner owners) ((i,j)::state.1,state.2) = _
      rw [ih restValid restNodup ((i,j)::state.1,state.2) (fun h => safe (.tail _ h))]
      simp [singletonPairs, List.reverse_cons, same, Ne.symm same, hi]

private theorem classifyOwners_ok (owners : Array (List Nat)) (joined a b : Nat)
    (joinedLt : joined < owners.size) (double : owners[joined]! = [a,b])
    (single : ∀ j, j < owners.size → j ≠ joined → ∃ i, owners[j]! = [i]) :
    classifyOwners owners = .ok (singletonPairs owners joined (List.range owners.size),
      some (a,b,joined)) := by
  unfold classifyOwners
  rw [classifyOwners_fold owners joined a b double single _
    (fun _ h => List.mem_range.mp h) List.nodup_range _ (fun _ => rfl)]
  simp [joinedLt]

private theorem singletonPairs_nodup (owners : Array (List Nat)) (joined : Nat) :
    (singletonPairs owners joined (List.range owners.size)).Nodup := by
  apply List.pairwise_map.mpr
  have n : ((List.range owners.size).reverse.filter (· != joined)).Nodup :=
    ((List.reverse_perm _).nodup_iff.mpr List.nodup_range).filter _
  exact n.imp (fun ne eq => ne (congrArg Prod.snd eq))

private theorem singletonPairs_mem (owners : Array (List Nat)) (joined : Nat)
    (single : ∀ j, j < owners.size → j ≠ joined → ∃ i, owners[j]! = [i])
    (i j : Nat) :
    (i,j) ∈ singletonPairs owners joined (List.range owners.size) ↔
      j < owners.size ∧ j ≠ joined ∧ owners[j]! = [i] := by
  unfold singletonPairs
  constructor
  · intro hm
    obtain ⟨k,hk,hEq⟩ := List.mem_map.mp hm
    have same := congrArg Prod.snd hEq
    change k = j at same
    subst k
    obtain ⟨hRange,hNot⟩ := List.mem_filter.mp hk
    have jLt := List.mem_range.mp (List.mem_reverse.mp hRange)
    have uneq : j ≠ joined := (bne_iff_ne).mp hNot
    obtain ⟨m,hm⟩ := single j jLt uneq
    have hh := congrArg Prod.fst hEq
    change (owners[j]!).headD 0 = i at hh
    rw [hm] at hh
    change m = i at hh
    exact ⟨jLt,uneq,hh ▸ hm⟩
  · rintro ⟨hLt,ne,eq⟩
    refine List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨?_,?_⟩,?_⟩
    · exact List.mem_reverse.mpr (List.mem_range.mpr hLt)
    · exact bne_iff_ne.mpr ne
    · rw [eq]
      rfl

end Jones.Khovanov.Diagnostics

namespace Jones.Khovanov.Diagnostics

open ComponentGraph ResolutionLabelDegree

private theorem index_of_mem {xs : Array (List Vertex)} {x : List Vertex} (hx : x ∈ xs.toList) :
    ∃ i, i < xs.size ∧ xs[i]! = x := by
  obtain ⟨i,hi,eq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hx)
  exact ⟨i,hi,(getElem!_pos xs i hi).trans eq⟩

private theorem block_index_inj {xs : Array (List Vertex)} (nd : xs.toList.Nodup)
    {i j : Nat} (hi : i < xs.size) (hj : j < xs.size) (eq : xs[i]! = xs[j]!) :
    i = j := by
  rw [getElem!_pos xs i hi, getElem!_pos xs j hj] at eq
  have eq' : xs.toList[i]'(by simpa using hi) = xs.toList[j]'(by simpa using hj) := eq
  exact nd.getElem_inj.mp eq'

private theorem eq_pair_or_swap {α : Type} {xs : List α} {a b : α} (distinct : a ≠ b)
    (p : xs.Perm [a,b]) : xs = [a,b] ∨ xs = [b,a] := by
  have len := p.length_eq
  rcases xs with _ | ⟨x, _ | ⟨y,rest⟩⟩
  · simp at len
  · simp at len
  · change rest.length + 1 + 1 = 2 at len
    have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst rest
    have memX : x = a ∨ x = b := by
      simpa using p.mem_iff.mp (List.mem_cons_self (a := x) (l := [y]))
    have memY : y = a ∨ y = b := by
      simpa using p.mem_iff.mp (List.mem_cons_of_mem x (List.mem_cons_self (a := y) (l := [])))
    have ne : x ≠ y := by simpa using p.nodup_iff.mpr (by simp [distinct])
    rcases memX with rfl | rfl <;> rcases memY with rfl | rfl <;> simp_all

structure CoarseningCertificate (fine coarse : Resolution) (pairs : Unchanged)
    (i k j : Nat) (a b : Vertex) : Prop where
  leftLt : i < fine.circles.size
  rightLt : k < fine.circles.size
  joinedLt : j < coarse.circles.size
  distinct : i ≠ k
  sources : (a ∈ fine.circles[i]! ∧ b ∈ fine.circles[k]!) ∨
    (b ∈ fine.circles[i]! ∧ a ∈ fine.circles[k]!)
  joinedVertices : ∀ x, x ∈ coarse.circles[j]! ↔ x ∈ fine.circles[i]! ∨ x ∈ fine.circles[k]!
  joinedOwners : ∀ f, f < fine.circles.size →
    (fine.circles[f]! ⊆ coarse.circles[j]! ↔ f = i ∨ f = k)
  unchangedPairs : ∀ s t, (s,t) ∈ pairs ↔ s < fine.circles.size ∧ t < coarse.circles.size ∧
    t ≠ j ∧ fine.circles[s]! ⊆ coarse.circles[t]!
  unchangedNodup : pairs.Nodup
  unchangedVertices : ∀ s t, (s,t) ∈ pairs → ∀ x, x ∈ fine.circles[s]! ↔ x ∈ coarse.circles[t]!

/-- The actual diagnostic circle matcher succeeds on the certified
containment pattern, and returns the two changed indices together with
exactly the unchanged index pairs. -/
private theorem coarsening_correct (fine coarse : Resolution) (a b : Vertex)
    (fineNonempty : ∀ c ∈ fine.circles.toList, c ≠ [])
    (coarseNonempty : ∀ c ∈ coarse.circles.toList, c ≠ [])
    (fineNodup : fine.circles.toList.flatten.Nodup)
    (coarseNodup : coarse.circles.toList.flatten.Nodup)
    (join : Bridge.HasSingleJoin fine.circles.toList coarse.circles.toList a b) :
    ∃ pairs i k j, coarsening fine coarse = .ok (pairs,i,k,j) ∧
      CoarseningCertificate fine coarse pairs i k j a b := by
  obtain ⟨fa,hfa,fb,hfb,cj,hcj,ha,hb,distinct,hUnion,hPair,hParent,hUnchanged⟩ := join
  obtain ⟨map⟩ := findOwner_exists fine coarse fineNonempty coarseNonempty coarseNodup
    (fun f hf => by obtain ⟨d,hd,hs,_⟩ := hParent f hf; exact ⟨d,hd,hs⟩)
  obtain ⟨owners,collect,size,content⟩ := collectOwners_content map
  obtain ⟨ia,iaLt,faEq⟩ := index_of_mem hfa
  obtain ⟨ib,ibLt,fbEq⟩ := index_of_mem hfb
  obtain ⟨j,jLt,cjEq⟩ := index_of_mem hcj
  have jLt' : j < owners.size := by simpa only [size] using jLt
  have fBlocks := blocks_nodup_of_flatten _ fineNodup fineNonempty
  have cBlocks := blocks_nodup_of_flatten _ coarseNodup coarseNonempty
  have ne : ia ≠ ib := by
    intro he
    exact distinct (faEq.symm.trans (he ▸ fbEq))
  have fromIndex (res : Resolution) (k : Nat) (hk : k < res.circles.size) :
      res.circles[k]! ∈ res.circles.toList := by
    rw [getElem!_pos res.circles k hk]
    exact Array.getElem_mem_toList hk
  have inOwner (i k : Nat) (hk : k < coarse.circles.size) :
      i ∈ owners[k]! ↔ i < fine.circles.size ∧ fine.circles[i]! ⊆ coarse.circles[k]! := by
    have hk' : k < owners.size := by simpa only [size] using hk
    simp only [content k hk', List.mem_filter, List.mem_reverse, List.mem_range, beq_iff_eq]
    exact ⟨fun ⟨hi,h⟩ => ⟨hi,(map.contains i hi k hk).mp h⟩,
      fun ⟨hi,h⟩ => ⟨hi,(map.contains i hi k hk).mpr h⟩⟩
  have inMerged (i : Nat) (hi : i < fine.circles.size) :
      fine.circles[i]! ⊆ coarse.circles[j]! ↔ i = ia ∨ i = ib := by
    rw [cjEq, hPair _ (fromIndex _ _ hi)]
    constructor
    · exact fun h => h.imp (fun e => block_index_inj fBlocks hi iaLt (e.trans faEq.symm))
        (fun e => block_index_inj fBlocks hi ibLt (e.trans fbEq.symm))
    · rintro (rfl | rfl)
      · exact .inl faEq
      · exact .inr fbEq
  have bindMerged : (owners[j]!).Perm [ia,ib] := by
    have n : (owners[j]!).Nodup := by
      rw [content j jLt']
      exact ((List.reverse_perm _).nodup_iff.mpr List.nodup_range).filter _
    apply (List.perm_ext_iff_of_nodup n (by simp [ne])).mpr
    intro i
    rw [inOwner i j jLt]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun ⟨hi,h⟩ => (inMerged i hi).mp h, fun h => h.elim
      (fun eq => ⟨eq.symm ▸ iaLt,(inMerged i (eq.symm ▸ iaLt)).mpr (.inl eq)⟩)
      (fun eq => ⟨eq.symm ▸ ibLt,(inMerged i (eq.symm ▸ ibLt)).mpr (.inr eq)⟩)⟩
  have singleton (t : Nat) (ht : t < owners.size) (notJ : t ≠ j) :
      ∃ s, owners[t]! = [s] := by
    have ht' : t < coarse.circles.size := size ▸ ht
    have neBlock : coarse.circles[t]! ≠ cj := fun e =>
      notJ (block_index_inj cBlocks ht' jLt (e.trans cjEq.symm))
    obtain ⟨f,hf,vertices,unique⟩ := hUnchanged _ (fromIndex _ _ ht') neBlock
    obtain ⟨s,hs,sEq⟩ := index_of_mem hf
    have n : (owners[t]!).Nodup := by
      rw [content t ht]
      exact ((List.reverse_perm _).nodup_iff.mpr List.nodup_range).filter _
    have perm : (owners[t]!).Perm [s] := by
      apply (List.perm_ext_iff_of_nodup n (by simp)).mpr
      intro l
      rw [inOwner l t ht', List.mem_singleton]
      exact ⟨fun ⟨hl,sub⟩ => block_index_inj fBlocks hl hs
        ((unique _ (fromIndex _ _ hl) sub).trans sEq.symm),
        fun eq => by
          subst l
          exact ⟨hs, fun x hx => (vertices x).mpr (sEq ▸ hx)⟩⟩
    exact ⟨s,List.perm_singleton.mp perm⟩
  have unchanged (s t : Nat) :
      (s,t) ∈ singletonPairs owners j (List.range owners.size) ↔
        s < fine.circles.size ∧ t < coarse.circles.size ∧ t ≠ j ∧
          fine.circles[s]! ⊆ coarse.circles[t]! := by
    rw [singletonPairs_mem owners j singleton]
    constructor
    · rintro ⟨ht,notJ,hs⟩
      have ht' : t < coarse.circles.size := size ▸ ht
      have belong : s ∈ owners[t]! := hs.symm ▸ List.mem_cons_self
      exact ⟨((inOwner s t ht').mp belong).1,ht',notJ,((inOwner s t ht').mp belong).2⟩
    · rintro ⟨hs,ht,notJ,sub⟩
      have ht' : t < owners.size := size.symm ▸ ht
      obtain ⟨m,hm⟩ := singleton t ht' notJ
      have belong := (inOwner s t ht).mpr ⟨hs,sub⟩
      rw [hm, List.mem_singleton] at belong
      exact ⟨ht',notJ,belong.symm ▸ hm⟩
  have sameVertices (s t : Nat) (hm : (s,t) ∈ singletonPairs owners j (List.range owners.size)) :
      ∀ x, x ∈ fine.circles[s]! ↔ x ∈ coarse.circles[t]! := by
    obtain ⟨hs,ht,notJ,sub⟩ := (unchanged s t).mp hm
    have neBlock : coarse.circles[t]! ≠ cj := fun e =>
      notJ (block_index_inj cBlocks ht jLt (e.trans cjEq.symm))
    obtain ⟨f,_,vertices,unique⟩ := hUnchanged _ (fromIndex _ _ ht) neBlock
    rw [unique _ (fromIndex _ _ hs) sub]
    exact fun x => (vertices x).symm
  have joinedVertices (x : Vertex) : x ∈ coarse.circles[j]! ↔ x ∈ fine.circles[ia]! ∨ x ∈ fine.circles[ib]! := by
    simpa only [faEq, fbEq, cjEq] using hUnion x
  have hA : a ∈ fine.circles[ia]! := faEq.symm ▸ ha
  have hB : b ∈ fine.circles[ib]! := fbEq.symm ▸ hb
  rcases eq_pair_or_swap ne bindMerged with hf | hb'
  · refine ⟨_,ia,ib,j,?_,⟨iaLt,ibLt,jLt,ne,.inl ⟨hA,hB⟩,joinedVertices,inMerged,unchanged,singletonPairs_nodup _ _,sameVertices⟩⟩
    rw [coarsening_stages, collect]
    change (do
      let classified ← classifyOwners owners
      finishOwners classified) = _
    rw [classifyOwners_ok owners j ia ib jLt' hf singleton]
    rfl
  · refine ⟨_,ib,ia,j,?_,⟨ibLt,iaLt,jLt,Ne.symm ne,.inr ⟨hB,hA⟩,?_,?_,unchanged,singletonPairs_nodup _ _,sameVertices⟩⟩
    · rw [coarsening_stages, collect]
      change (do
        let classified ← classifyOwners owners
        finishOwners classified) = _
      rw [classifyOwners_ok owners j ib ia jLt' hb' singleton]
      rfl
    · exact fun x => (joinedVertices x).trans or_comm
    · exact fun i hi => (inMerged i hi).trans or_comm

end Jones.Khovanov.Diagnostics

namespace Jones.Khovanov.Diagnostics

open ComponentGraph ResolutionComponents SmoothingOrientation ResolutionLabelDegree

private theorem circleVertices_eq (rows : List (Fin n × Routing)) :
    circleVertices rows = closedComponents rows := by
  simp only [circleVertices, closedComponents, closedEdges, closedVertices, singletons,
    List.map_flatMap, List.map_map, Function.comp_def]

inductive MatchesSaddle (source target : Resolution) (a b : Vertex) : SaddleMap → Prop
  | merge {pairs i k j} (cert : CoarseningCertificate source target pairs i k j a b) :
      MatchesSaddle source target a b ⟨pairs,.merge i k j⟩
  | split {pairs i k j} (cert : CoarseningCertificate target source pairs i k j a b) :
      MatchesSaddle source target a b ⟨pairs.map Prod.swap,.split j i k⟩

/-- The actual diagnostic saddle matcher succeeds on every single
smoothing change and returns the indices dictated by circle containment.
The basis tables are arbitrary because the matcher reads only circles. -/
theorem makeSaddle_matches_braid_edge (rows : List (SmoothRow n)) {r : Nat} {i : Fin n} {p : Bool}
    (spec : rows[r]? = some (i,p)) (before after : Resolution)
    (bCircles : before.circles = (circleVertices (rows.map toRouting)).toArray)
    (aCircles : after.circles = (circleVertices ((rows.set r (i,!p)).map toRouting)).toArray) :
    ∃ edge, makeSaddle before after = .ok edge ∧
      MatchesSaddle before after (source r i.val) (source r (i.val + 1)) edge := by
  have bList : before.circles.toList = closedComponents (rows.map toRouting) := by
    simp [bCircles, circleVertices_eq]
  have aList : after.circles.toList = closedComponents ((rows.set r (i,!p)).map toRouting) := by
    simp [aCircles, circleVertices_eq]
  have emptyBefore : ∀ c ∈ before.circles.toList, c ≠ [] :=
    fun c hc => closedComponents_nonempty (bList ▸ hc)
  have emptyAfter : ∀ c ∈ after.circles.toList, c ≠ [] :=
    fun c hc => closedComponents_nonempty (aList ▸ hc)
  have ndBefore : before.circles.toList.flatten.Nodup := by
    rw [bList]
    exact (closedComponents_flatten_perm _).nodup_iff.mpr (closedVertices_nodup _ _)
  have ndAfter : after.circles.toList.flatten.Nodup := by
    rw [aList]
    exact (closedComponents_flatten_perm _).nodup_iff.mpr (closedVertices_nodup _ _)
  have congrLength (res : Resolution) : res.circles.size = res.circles.toList.length := rfl
  rcases braid_saddle_coarsening rows spec with ⟨count,join⟩ | ⟨count,join⟩
  · have count' : before.circles.size = after.circles.size + 1 := by
      rw [congrLength before, congrLength after, bList, aList]
      exact count.symm
    have hJoin : Bridge.HasSingleJoin before.circles.toList after.circles.toList
        (source r i.val) (source r (i.val + 1)) := by rwa [bList,aList]
    obtain ⟨pairs,x,y,j,hm,cert⟩ := coarsening_correct before after _ _
      emptyBefore emptyAfter ndBefore ndAfter hJoin
    refine ⟨_, ?_, .merge cert⟩
    simp [makeSaddle, count', hm]
    rfl
  · have count' : after.circles.size = before.circles.size + 1 := by
      rw [congrLength before, congrLength after, bList, aList]
      exact count.symm
    have noMerge : before.circles.size ≠ after.circles.size + 1 := by omega
    have hJoin : Bridge.HasSingleJoin after.circles.toList before.circles.toList
        (source r i.val) (source r (i.val + 1)) := by rwa [bList,aList]
    obtain ⟨pairs,x,y,j,hm,cert⟩ := coarsening_correct after before _ _
      emptyAfter emptyBefore ndAfter ndBefore hJoin
    have first : (before.circles.size == after.circles.size + 1) = false :=
      Bool.eq_false_iff.mpr (fun h => noMerge (beq_iff_eq.mp h))
    have second : (after.circles.size == before.circles.size + 1) = true := beq_iff_eq.mpr count'
    refine ⟨_, ?_, .split cert⟩
    simp only [makeSaddle, first, second, Bool.false_eq_true, ite_false, ite_true, hm]
    rfl

end Jones.Khovanov.Diagnostics
