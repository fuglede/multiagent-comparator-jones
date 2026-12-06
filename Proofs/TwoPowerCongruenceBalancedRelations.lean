import Proofs.TwoPowerCongruenceZeroRelations

/-! A signed pair relation joins the sign copies it identifies. If no
connected component of this graph identifies a source with its other
sign, the zero-target pair rows admit consistent signs. -/

namespace Jones.Khovanov.TwoPowerCongruence

open ComponentGraph (Components Connected)

private def signVertex (s : Fin c) (sign : Bool) : Vertex := (sign.toNat,s.val)

private def oppositeSign (v : Vertex) : Vertex := (1-v.1,v.2)

private def signVertices (c : Nat) : List Vertex :=
  (List.finRange c).map (fun s => signVertex s false) ++ (List.finRange c).map (fun s => signVertex s true)

private theorem signVertex_mem (s : Fin c) (sign : Bool) : signVertex s sign ∈ signVertices c := by
  cases sign
  · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange s))
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange s))

private theorem signVertices_nodup (c : Nat) : (signVertices c).Nodup := by
  rw [signVertices,List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · exact (List.nodup_finRange c).map _ (fun s t ne eq => ne (Fin.ext (congrArg Prod.snd eq)))
  · exact (List.nodup_finRange c).map _ (fun s t ne eq => ne (Fin.ext (congrArg Prod.snd eq)))
  · intro x hx y hy same
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
    exact Nat.zero_ne_one (congrArg Prod.fst same)

private def oddPair (p q : Int) : Bool := (p.natAbs == q.natAbs) && (p % 2 == 1)

private def pairEdges (a : Fin c → Int) : List Edge :=
  match rowSources a with
  | [s,t] =>
    if oddPair (a s) (a t) then
      let opposite := a s == a t
      [(signVertex s false,signVertex t opposite),(signVertex s true,signVertex t (!opposite))]
    else []
  | _ => []

private def signedRelations (a : Fin r → Fin c → Int) (b : Fin r → Int) : List Edge :=
  (List.finRange r).flatMap fun i => if b i = 0 then pairEdges (a i) else []

private def signBlocks (a : Fin r → Fin c → Int) (b : Fin r → Int) : Components :=
  (signedRelations a b).foldl joinComponents (ComponentGraph.singletons (signVertices c))

private theorem signBlocks_preserve_zero_pattern (a : Fin r → Fin c → Int) (b d : Fin r → Int)
    (zero : ∀ i, b i = 0 ↔ d i = 0) : signBlocks a b = signBlocks a d := by
  have same : (fun i : Fin r => if b i = 0 then pairEdges (a i) else []) =
      (fun i : Fin r => if d i = 0 then pairEdges (a i) else []) := by
    funext i
    simp only [zero i]
  unfold signBlocks signedRelations
  rw [same]

private theorem signBlocks_partition (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    (signBlocks a b).flatten.Perm (signVertices c) := by
  simpa only [signBlocks,ComponentGraph.flatten_singletons] using
    ComponentGraph.fold_flatten_perm (signedRelations a b) (ComponentGraph.singletons (signVertices c))

private theorem signedRelations_valid (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (e : Edge) (h : e ∈ signedRelations a b) :
    e.1 ∈ signVertices c ∧ e.2 ∈ signVertices c := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
  split at h
  · unfold pairEdges at h
    split at h
    · split at h
      · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
        rcases h with rfl | rfl <;> exact ⟨signVertex_mem ..,signVertex_mem ..⟩
      · contradiction
    · contradiction
  · contradiction

private theorem edge_of_pair (a : Fin r → Fin c → Int) (b : Fin r → Int) (i : Fin r)
    (zero : b i = 0) {s t : Fin c} (pair : rowSources (a i) = [s,t])
    (odd : oddPair (a i s) (a i t) = true) :
    let opposite := a i s == a i t
    (signVertex s false,signVertex t opposite) ∈ signedRelations a b ∧
      (signVertex s true,signVertex t (!opposite)) ∈ signedRelations a b := by
  refine ⟨List.mem_flatMap.mpr ⟨i,List.mem_finRange _,?_⟩,List.mem_flatMap.mpr ⟨i,List.mem_finRange _,?_⟩⟩
  · simp [pairEdges,zero,pair,odd]
  · simp [pairEdges,zero,pair,odd]

private theorem balanced_signs_of_cover (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1)
    (pairs : ∀ i, b i = 0 → (rowSources (a i)).length ≤ 2)
    (noSingleton : ∀ i, b i = 0 → (rowSources (a i)).length ≠ 1)
    (accepted : ∀ B ∈ signBlocks a b, ∀ v ∈ B, oppositeSign v ∉ B) :
    ∃ g : Fin c → Int, (∀ s, g s % 2 = 1) ∧
      ∀ i, b i = 0 → dot (List.finRange c) (a i) g = 0 := by
  classical
  let groups := signBlocks a b
  have partition := signBlocks_partition a b
  have distinct := partition.nodup_iff.mpr (signVertices_nodup c)
  have covers (s : Fin c) (p : Bool) : ∃ B ∈ groups, signVertex s p ∈ B :=
    List.mem_flatten.mp (partition.mem_iff.mpr (signVertex_mem s p))
  let owner (s : Fin c) (p : Bool) := Classical.choose (covers s p)
  have located (s : Fin c) (p : Bool) : owner s p ∈ groups ∧ signVertex s p ∈ owner s p :=
    Classical.choose_spec (covers s p)
  have owner_eq {s t : Fin c} {p q : Bool} (edge : (signVertex s p,signVertex t q) ∈ signedRelations a b) :
      owner s p = owner t q := by
    obtain ⟨B,hB,hs,ht⟩ := (ComponentGraph.together_fold_iff_connected
      (signedRelations a b) (signVertices c) (signVertices_nodup c)
      (signedRelations_valid a b) (signVertex_mem s p)).mpr (Connected.edge edge)
    exact (ComponentGraph.component_eq_of_mem groups distinct (located s p).1 hB (located s p).2 hs).trans
      (ComponentGraph.component_eq_of_mem groups distinct hB (located t q).1 ht (located t q).2)
  let index (s : Fin c) (p : Bool) := groups.idxOf (owner s p)
  have index_ne (s : Fin c) : index s false ≠ index s true := by
    have read (p : Bool) : groups[index s p]? = some (owner s p) := by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (located s p).1),List.getElem_idxOf]
    intro same
    have eq : owner s false = owner s true := by
      have h := read false
      rw [same,read true,Option.some.injEq] at h
      exact h.symm
    exact accepted (owner s false) (located s false).1 _ (located s false).2
      (show signVertex s true ∈ owner s false from eq.symm ▸ (located s true).2)
  let g (s : Fin c) : Int := if index s false < index s true then 1 else -1
  refine ⟨g,fun s => by dsimp [g]; split <;> decide,fun i zero => ?_⟩
  rw [← dot_rowSources (a i)]
  cases eq : rowSources (a i) with
  | nil => rfl
  | cons s rest =>
    cases rest with
    | nil => exact False.elim (noSingleton i zero (by simp [eq]))
    | cons t tail =>
      have empty : tail = [] := by
        have size := pairs i zero
        rw [eq,List.length_cons,List.length_cons] at size
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst tail
      have first : a i s ≠ 0 := by
        have mem : s ∈ rowSources (a i) := eq ▸ List.mem_cons_self
        simpa using (List.mem_filter.mp mem).2
      have second : a i t ≠ 0 := by
        have mem : t ∈ rowSources (a i) := eq ▸ List.mem_cons_of_mem _ List.mem_cons_self
        simpa using (List.mem_filter.mp mem).2
      have odd : oddPair (a i s) (a i t) = true := by
        simp only [oddPair,Bool.and_eq_true,beq_iff_eq]
        have hs := unitMatrix i s
        have ht := unitMatrix i t
        exact ⟨by omega,by omega⟩
      have edge := edge_of_pair a b i zero eq odd
      dsimp only at edge
      change a i s * g s + (a i t * g t + 0) = 0
      by_cases same : a i s = a i t
      · simp only [same,beq_self_eq_true,Bool.not_true] at edge
        have firstEq : index s false = index t true := congrArg groups.idxOf (owner_eq edge.1)
        have secondEq : index s true = index t false := congrArg groups.idxOf (owner_eq edge.2)
        have sign : g t = -g s := by
          have ne := index_ne s
          simp only [g,← firstEq,← secondEq]
          split <;> split <;> omega
        rw [sign,← same,Int.mul_neg,Int.add_zero]
        omega
      · have opp : a i t = -a i s := by
          have hs := unitMatrix i s
          have ht := unitMatrix i t
          omega
        simp only [beq_eq_false_iff_ne.mpr same,Bool.not_false] at edge
        have firstEq : index s false = index t false := congrArg groups.idxOf (owner_eq edge.1)
        have secondEq : index s true = index t true := congrArg groups.idxOf (owner_eq edge.2)
        have sign : g t = g s := by simp only [g,← firstEq,← secondEq]
        rw [sign,opp,Int.neg_mul,Int.add_zero]
        omega

/-- Check separation and balance of the zero-target pair relations. -/
def checkBalancedSeparatedZeroTargetPairs (a : Fin r → Fin c → Int) (b : Fin r → Int) : Bool :=
  checkSeparatedZeroTargetPairs a b &&
    ((List.finRange r).all fun i => b i != 0 || (rowSources (a i)).length != 1) &&
    ((signBlocks a b).all fun B => B.all fun v => !(B.contains (oppositeSign v)))

/-- The signed relation check lifts a modulus-two solution with
an odd denominator. -/
theorem threshold_none_of_checkBalancedSeparatedZeroTargetPairs (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (checked : checkBalancedSeparatedZeroTargetPairs a b = true)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1)
    (oddTarget : ∀ i, b i ≠ 0 → b i % 2 = 1)
    (modTwo : Soluble 1 (List.finRange r) a b) : threshold r c a b = none := by
  simp only [checkBalancedSeparatedZeroTargetPairs,Bool.and_eq_true] at checked
  obtain ⟨⟨separated,noSingleton⟩,balanced⟩ := checked
  obtain ⟨pairs,separate⟩ := separated_zero_target_pair_conditions a b separated
  have shapes (i : Fin r) (zero : b i = 0) : (rowSources (a i)).length ≠ 1 := by
    simpa [zero] using List.all_eq_true.mp noSingleton i (List.mem_finRange i)
  have condition (B : List Vertex) (hB : B ∈ signBlocks a b) (v : Vertex) (hv : v ∈ B) :
      oppositeSign v ∉ B := by
    simpa using List.all_eq_true.mp (List.all_eq_true.mp balanced B hB) v hv
  obtain ⟨g,odd,balances⟩ := balanced_signs_of_cover a b unitMatrix pairs shapes condition
  exact (threshold_none_iff r c a b).mpr
    (odd_denominator_of_separated_balanced_zero_target_pairs a b unitMatrix oddTarget pairs separate
      g odd balances modTwo)

section Collapse

private def signedValue (x : Fin c → Int) (v : Vertex) : Int :=
  if h : v.2 < c then
    if v.1 = 0 then x ⟨v.2,h⟩ else -x ⟨v.2,h⟩
  else 0

private theorem signedValue_vertex (x : Fin c → Int) (s : Fin c) (p : Bool) :
    signedValue x (signVertex s p) = if p then -x s else x s := by
  cases p <;> simp [signedValue,signVertex,s.isLt]

private theorem pair_divisibility (j : Nat) {p q x y : Int} (odd : oddPair p q = true)
    (divides : (2 : Int)^j ∣ p*x + q*y) :
    let m := (2 : Int)^j
    let opposite := p == q
    (m ∣ x - (if opposite then -y else y)) ∧ (m ∣ -x - (if !opposite then -y else y)) := by
  have shape : p.natAbs = q.natAbs ∧ p % 2 = 1 := by
    simpa only [oddPair,Bool.and_eq_true,beq_iff_eq] using odd
  have noTwo : ¬ (2 : Int)^1 ∣ p := by
    rw [Int.pow_one,Int.dvd_iff_emod_eq_zero,shape.2]
    decide
  rcases Int.natAbs_eq_natAbs_iff.mp shape.1.symm with same | opposite
  · subst q
    rw [← Int.mul_add] at divides
    have pair := two_pow_dvd_of_mul_of_not_dvd 0 j p (x+y) noTwo
      (by simpa only [Nat.zero_add] using divides)
    exact ⟨by simpa [Int.sub_neg] using pair,
      by simpa [Int.neg_add,Int.sub_eq_add_neg] using Int.dvd_neg.mpr pair⟩
  · subst q
    rw [Int.neg_mul,← Int.sub_eq_add_neg,← Int.mul_sub] at divides
    have pair := two_pow_dvd_of_mul_of_not_dvd 0 j p (x-y) noTwo
      (by simpa only [Nat.zero_add] using divides)
    have different : p ≠ -p := by have := shape.2; omega
    have negated : (2 : Int)^j ∣ -(x-y) := Int.dvd_neg.mpr pair
    rw [show -(x-y) = -x - -y by omega] at negated
    exact ⟨by simpa only [beq_eq_false_iff_ne.mpr different,Bool.false_eq_true,ite_false] using pair,
      by simpa only [beq_eq_false_iff_ne.mpr different,Bool.not_false,ite_true] using negated⟩

private theorem signed_relation_mod (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (j : Nat) (x : Fin c → Int)
    (sol : ∀ i, (2 : Int)^j ∣ b i - dot (List.finRange c) (a i) x) :
    ∀ e ∈ signedRelations a b, (2 : Int)^j ∣ signedValue x e.1 - signedValue x e.2 := by
  intro e member
  obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp member
  split at hit
  · rename_i zero
    unfold pairEdges at hit
    split at hit
    · rename_i s t shape
      split at hit
      · rename_i odd
        have row := sol i
        rw [zero,Int.zero_sub,Int.dvd_neg,← dot_rowSources,shape] at row
        have divides : (2 : Int)^j ∣ a i s*x s + a i t*x t := by simpa [dot] using row
        obtain ⟨first,second⟩ := pair_divisibility j odd divides
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
        rcases hit with rfl | rfl
        · simpa only [signedValue_vertex,Bool.false_eq_true,ite_false] using first
        · simpa only [signedValue_vertex,ite_true] using second
      · contradiction
    · contradiction
  · contradiction

private theorem signed_connected_mod (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (j : Nat) (x : Fin c → Int)
    (sol : ∀ i, (2 : Int)^j ∣ b i - dot (List.finRange c) (a i) x)
    {u v : Vertex} (path : Connected (signedRelations a b) u v) :
    (2 : Int)^j ∣ signedValue x u - signedValue x v := by
  induction path with
  | refl => simp
  | edge h => exact signed_relation_mod a b j x sol _ h
  | symm _ ih => simpa only [Int.neg_sub] using Int.dvd_neg.mpr ih
  | @trans u v w _ _ left right =>
    have sum := Int.dvd_add left right
    rwa [show signedValue x u - signedValue x v + (signedValue x v - signedValue x w) =
      signedValue x u - signedValue x w by omega] at sum

private def signIndex (groups : Components) (v : Vertex) : Nat :=
  groups.findIdx fun B => B.contains v

private theorem signIndex_lt (a : Fin r → Fin c → Int) (b : Fin r → Int) (s : Fin c) (p : Bool) :
    signIndex (signBlocks a b) (signVertex s p) < (signBlocks a b).length := by
  have partition := signBlocks_partition a b
  obtain ⟨B,hB,mem⟩ := List.mem_flatten.mp (partition.mem_iff.mpr (signVertex_mem s p))
  exact List.findIdx_lt_length_of_exists ⟨B,hB,by simpa using mem⟩

private theorem connected_of_signIndex_eq (a : Fin r → Fin c → Int) (b : Fin r → Int)
    {s t : Fin c} {p q : Bool}
    (same : signIndex (signBlocks a b) (signVertex s p) = signIndex (signBlocks a b) (signVertex t q)) :
    Connected (signedRelations a b) (signVertex s p) (signVertex t q) := by
  let groups := signBlocks a b
  let i := signIndex groups (signVertex s p)
  let j := signIndex groups (signVertex t q)
  have ij : i = j := same
  have hi : i < groups.length := signIndex_lt a b s p
  have hj : j < groups.length := signIndex_lt a b t q
  have smem : signVertex s p ∈ groups[i] := by
    have yes := @List.findIdx_getElem (List Vertex) (fun B => B.contains (signVertex s p)) groups hi
    exact List.contains_iff_mem.mp yes
  have tmem : signVertex t q ∈ groups[j] := by
    have yes := @List.findIdx_getElem (List Vertex) (fun B => B.contains (signVertex t q)) groups hj
    exact List.contains_iff_mem.mp yes
  exact (ComponentGraph.together_fold_iff_connected
    (signedRelations a b) (signVertices c) (signVertices_nodup c)
    (signedRelations_valid a b) (signVertex_mem s p)).mp
      ⟨groups[i],List.getElem_mem hi,smem,by simpa only [ij] using tmem⟩

private theorem signIndex_eq_of_edge (a : Fin r → Fin c → Int) (b : Fin r → Int) {s t : Fin c} {p q : Bool}
    (edge : (signVertex s p,signVertex t q) ∈ signedRelations a b) :
    signIndex (signBlocks a b) (signVertex s p) = signIndex (signBlocks a b) (signVertex t q) := by
  let groups := signBlocks a b
  have distinct := (signBlocks_partition a b).nodup_iff.mpr (signVertices_nodup c)
  obtain ⟨B,hB,hs,ht⟩ := (ComponentGraph.together_fold_iff_connected
    (signedRelations a b) (signVertices c) (signVertices_nodup c)
    (signedRelations_valid a b) (signVertex_mem s p)).mpr (Connected.edge edge)
  apply Nat.le_antisymm
  · apply List.findIdx_le_findIdx
    intro C hC hasT
    have same := ComponentGraph.component_eq_of_mem groups distinct hC hB
      (List.contains_iff_mem.mp hasT) ht
    exact List.contains_iff_mem.mpr (same.symm ▸ hs)
  · apply List.findIdx_le_findIdx
    intro C hC hasS
    have same := ComponentGraph.component_eq_of_mem groups distinct hC hB
      (List.contains_iff_mem.mp hasS) hs
    exact List.contains_iff_mem.mpr (same.symm ▸ ht)

private def chosenSign (groups : Components) (s : Fin c) : Bool :=
  signIndex groups (signVertex s true) < signIndex groups (signVertex s false)

private def chosenIndex (groups : Components) (s : Fin c) : Nat :=
  signIndex groups (signVertex s (chosenSign groups s))

private theorem chosenIndex_eq_min (groups : Components) (s : Fin c) :
    chosenIndex groups s = min (signIndex groups (signVertex s false)) (signIndex groups (signVertex s true)) := by
  by_cases less : signIndex groups (signVertex s true) < signIndex groups (signVertex s false)
  · simp [chosenIndex,chosenSign,less,Nat.min_eq_right (Nat.le_of_lt less)]
  · simp [chosenIndex,chosenSign,less,Nat.min_eq_left (Nat.le_of_not_gt less)]

private def chosenWeight (groups : Components) (s : Fin c) : Int :=
  if chosenSign groups s then -1 else 1

private def columnKeys (groups : Components) (c : Nat) : List Nat :=
  let used := (List.finRange c).map (chosenIndex groups)
  (List.range groups.length).filter used.contains

/-- Number of variables retained by identifying source columns along
two-source zero-target relations. -/
def signedPairColumnCount (a : Fin r → Fin c → Int) (b : Fin r → Int) : Nat :=
  (columnKeys (signBlocks a b) c).length

private theorem chosenIndex_mem (a : Fin r → Fin c → Int) (b : Fin r → Int) (s : Fin c) :
    chosenIndex (signBlocks a b) s ∈ columnKeys (signBlocks a b) c := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (signIndex_lt a b s _),?_⟩
  exact List.contains_iff_mem.mpr (List.mem_map_of_mem (List.mem_finRange s))

private def projectToKey (groups : Components) (keys : List Nat)
    {c : Nat} (valid : ∀ s : Fin c, chosenIndex groups s ∈ keys) (s : Fin c) :
    Fin keys.length :=
  ⟨keys.idxOf (chosenIndex groups s),List.idxOf_lt_length_of_mem (valid s)⟩

/-- Reduced variable assigned to an original source column. -/
def signedPairSourceClass (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    Fin c → Fin (signedPairColumnCount a b) :=
  let groups := signBlocks a b
  projectToKey groups (columnKeys groups c) (chosenIndex_mem a b)

/-- The two sources of a zero-target pair with equal odd magnitudes use
the same reduced variable. -/
theorem signedPairSourceClass_eq_of_zero_pair (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (i : Fin r) (zero : b i = 0) {s t : Fin c} (pair : rowSources (a i) = [s,t])
    (magnitude : (a i s).natAbs = (a i t).natAbs) (odd : a i s % 2 = 1) :
    signedPairSourceClass a b s = signedPairSourceClass a b t := by
  obtain ⟨first,second⟩ := edge_of_pair a b i zero pair (by simp [oddPair,magnitude,odd])
  have firstEq := signIndex_eq_of_edge a b first
  have secondEq := signIndex_eq_of_edge a b second
  have same : chosenIndex (signBlocks a b) s = chosenIndex (signBlocks a b) t := by
    rw [chosenIndex_eq_min,chosenIndex_eq_min,firstEq,secondEq]
    cases a i s == a i t <;> simp [Nat.min_comm]
  exact Fin.ext (congrArg (columnKeys (signBlocks a b) c).idxOf same)

private theorem chosenIndex_eq_of_projection_eq (a : Fin r → Fin c → Int) (b : Fin r → Int)
    {s t : Fin c} (same : signedPairSourceClass a b s = signedPairSourceClass a b t) :
    chosenIndex (signBlocks a b) s = chosenIndex (signBlocks a b) t := by
  let keys := columnKeys (signBlocks a b) c
  have read s : keys[(signedPairSourceClass a b s).val]? = some (chosenIndex (signBlocks a b) s) := by
    have lt : keys.idxOf (chosenIndex (signBlocks a b) s) < keys.length :=
      List.idxOf_lt_length_of_mem (chosenIndex_mem a b s)
    change keys[keys.idxOf (chosenIndex (signBlocks a b) s)]? = _
    rw [List.getElem?_eq_getElem lt,List.getElem_idxOf]
  have right := read t
  rwa [← same,read s,Option.some.injEq] at right

private theorem projection_surjective (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (j : Fin (signedPairColumnCount a b)) : ∃ s, signedPairSourceClass a b s = j := by
  let keys := columnKeys (signBlocks a b) c
  have lt : j.val < keys.length := j.isLt
  have member : keys[j.val] ∈ keys := List.getElem_mem lt
  have found := List.contains_iff_mem.mp (List.mem_filter.mp member).2
  obtain ⟨s,_,found⟩ := List.mem_map.mp found
  have nd : keys.Nodup := (List.nodup_range).filter _
  refine ⟨s,Fin.ext ?_⟩
  change keys.idxOf (chosenIndex (signBlocks a b) s) = j.val
  rw [found,nd.idxOf_getElem _ lt]

theorem signedPairColumnCount_le (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    signedPairColumnCount a b ≤ c := by
  have subset : List.Subset (List.finRange (signedPairColumnCount a b))
      ((List.finRange c).map (signedPairSourceClass a b)) := by
    intro j _
    obtain ⟨s,hs⟩ := projection_surjective a b j
    exact List.mem_map.mpr ⟨s,List.mem_finRange s,hs⟩
  simpa only [List.length_map,List.length_finRange] using
    (List.nodup_finRange _).length_le_of_subset subset

/-- A row that identifies two variables at every power of two. -/
def IsOddPair (v : Fin c → Int) : Prop :=
  ∃ s t, rowSources v = [s,t] ∧ (v s).natAbs = (v t).natAbs ∧ v s % 2 = 1

theorem signedPairColumnCount_lt_of_zero_oddPair (a : Fin r → Fin c → Int) (b : Fin r → Int)
    {i : Fin r} (zero : b i = 0) (pair : IsOddPair (a i)) : signedPairColumnCount a b < c := by
  obtain ⟨s,t,shape,magnitude,odd⟩ := pair
  have same := signedPairSourceClass_eq_of_zero_pair a b i zero shape magnitude odd
  have distinct : t ≠ s := by
    have nd : (rowSources (a i)).Nodup := (List.nodup_finRange c).filter _
    rw [shape] at nd
    exact fun h => (List.nodup_cons.mp nd).1 (by simp [h])
  let rest := (List.finRange c).erase s
  have subset : List.Subset (List.finRange (signedPairColumnCount a b))
      (rest.map (signedPairSourceClass a b)) := by
    intro j _
    obtain ⟨u,hu⟩ := projection_surjective a b j
    by_cases removed : u = s
    · refine List.mem_map.mpr ⟨t,(List.mem_erase_of_ne distinct).mpr (List.mem_finRange t),?_⟩
      rw [removed,same] at hu
      exact hu
    · exact List.mem_map.mpr ⟨u,(List.mem_erase_of_ne removed).mpr (List.mem_finRange u),hu⟩
  have le := (List.nodup_finRange _).length_le_of_subset subset
  have length : rest.length = c-1 := by
    simp only [rest,List.length_erase_of_mem (List.mem_finRange s),List.length_finRange]
  rw [List.length_finRange,List.length_map,length] at le
  have := s.isLt
  omega

private def signedPairLift (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (y : Fin (signedPairColumnCount a b) → Int) : Fin c → Int :=
  fun s => chosenWeight (signBlocks a b) s * y (signedPairSourceClass a b s)

private theorem signedPairLift_of_solution (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (j : Nat) (x : Fin c → Int)
    (sol : ∀ i, (2 : Int)^j ∣ b i - dot (List.finRange c) (a i) x) :
    ∃ y, ∀ s, (2 : Int)^j ∣ x s - signedPairLift a b y s := by
  classical
  let groups := signBlocks a b
  let pick (k : Fin (signedPairColumnCount a b)) := Classical.choose (projection_surjective a b k)
  have picked (k : Fin (signedPairColumnCount a b)) : signedPairSourceClass a b (pick k) = k :=
    Classical.choose_spec (projection_surjective a b k)
  let y (k : Fin (signedPairColumnCount a b)) : Int :=
    signedValue x (signVertex (pick k) (chosenSign groups (pick k)))
  refine ⟨y,fun s => ?_⟩
  let t := pick (signedPairSourceClass a b s)
  have same : signedPairSourceClass a b s = signedPairSourceClass a b t := (picked (signedPairSourceClass a b s)).symm
  have path := connected_of_signIndex_eq a b (chosenIndex_eq_of_projection_eq a b same)
  have congr := signed_connected_mod a b j x sol path
  have diff : (2 : Int)^j ∣ signedValue x (signVertex s (chosenSign groups s)) - y (signedPairSourceClass a b s) :=
    congr
  rw [signedValue_vertex] at diff
  change (2 : Int)^j ∣ x s - chosenWeight groups s * y (signedPairSourceClass a b s)
  by_cases sign : chosenSign groups s = true
  · have d : (2 : Int)^j ∣ -x s - y (signedPairSourceClass a b s) := by simpa [sign] using diff
    simpa [chosenWeight,sign,Int.neg_one_mul,Int.neg_sub,Int.sub_neg,Int.add_comm] using Int.dvd_neg.mpr d
  · simpa [chosenWeight,sign] using diff

private def signedPairCombine (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (v : Fin c → Int) (k : Fin (signedPairColumnCount a b)) : Int :=
  dot (List.finRange c) v (fun s =>
    if signedPairSourceClass a b s = k then chosenWeight (signBlocks a b) s else 0)

private theorem dot_signedPairCombine (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (v : Fin c → Int) (y : Fin (signedPairColumnCount a b) → Int) :
    dot (List.finRange _) (signedPairCombine a b v) y =
      dot (List.finRange c) v (signedPairLift a b y) :=
  dot_grouped_columns (signedPairSourceClass a b) v (chosenWeight (signBlocks a b)) y

/-- Pull back a shared variable along each signed relation and sum
its contributions in every original row. -/
def signedPairCollapseMatrix (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    Fin r → Fin (signedPairColumnCount a b) → Int :=
  let groups := signBlocks a b
  let keys := columnKeys groups c
  let swaps := tabulate (chosenWeight groups : Fin c → Int)
  let indices : Fin c → Fin (signedPairColumnCount a b) :=
    tabulate (projectToKey groups keys (chosenIndex_mem a b))
  fun i j => dot (List.finRange c) (a i) (fun s =>
    if indices s = j then swaps s else 0)

private theorem signedPairCollapseMatrix_apply (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (i : Fin r) (k : Fin (signedPairColumnCount a b)) :
    signedPairCollapseMatrix a b i k = dot (List.finRange c) (a i) (fun s =>
      if signedPairSourceClass a b s = k then chosenWeight (signBlocks a b) s else 0) := by
  change dot (List.finRange c) (a i) (fun s =>
    if tabulate (signedPairSourceClass a b) s = k then tabulate (chosenWeight (signBlocks a b)) s else 0) = _
  simp only [tabulate_eq]

private theorem dot_signedPairCollapseMatrix (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (i : Fin r) (y : Fin (signedPairColumnCount a b) → Int) :
    dot (List.finRange _) (signedPairCollapseMatrix a b i) y =
      dot (List.finRange c) (a i) (signedPairLift a b y) := by
  rw [funext (signedPairCollapseMatrix_apply a b i)]
  exact dot_signedPairCombine a b (a i) y

/-- Collapsing the signed pair relations preserves solvability at every
power of two. Other rows are retained, including any residual
order-two constraint from inconsistent signs. -/
theorem oddSignedPairCollapse_soluble_iff (a : Fin r → Fin c → Int) (b : Fin r → Int) (j : Nat) :
    Soluble j (List.finRange r) (signedPairCollapseMatrix a b) b ↔ Soluble j (List.finRange r) a b := by
  constructor
  · rintro ⟨y,sol⟩
    refine ⟨signedPairLift a b y,fun i hi => ?_⟩
    rw [← dot_signedPairCollapseMatrix a b i y]
    exact sol i hi
  · rintro ⟨x,sol⟩
    obtain ⟨y,equivalent⟩ := signedPairLift_of_solution a b j x
      (fun i => sol i (List.mem_finRange i))
    refine ⟨y,fun i hi => ?_⟩
    rw [dot_signedPairCollapseMatrix a b i y]
    have delta := dot_mod_right (List.finRange c) ((2 : Int)^j) (a i) x
      (signedPairLift a b y) (fun s _ => equivalent s)
    have residual := Int.dvd_add (sol i hi) delta
    rwa [show b i - dot (List.finRange c) (a i) x +
      (dot (List.finRange c) (a i) x - dot (List.finRange c) (a i) (signedPairLift a b y)) =
      b i - dot (List.finRange c) (a i) (signedPairLift a b y) by omega] at residual

theorem signedPairCollapse_soluble_iff (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (_unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (j : Nat) :
    Soluble j (List.finRange r) (signedPairCollapseMatrix a b) b ↔ Soluble j (List.finRange r) a b :=
  oddSignedPairCollapse_soluble_iff a b j

/- Materialize the signs and classes once for all combinations. -/
private def withSignedPairCombine (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (f : ((Fin c → Int) → Fin (signedPairColumnCount a b) → Int) → α) : α :=
  let groups := signBlocks a b
  let keys := columnKeys groups c
  let weights := Array.ofFn (chosenWeight groups : Fin c → Int)
  let classify : Fin c → Fin (signedPairColumnCount a b) :=
    projectToKey groups keys (chosenIndex_mem a b)
  let classes := Array.ofFn fun s => (classify s).val
  f fun v j => dot (List.finRange c) v (fun s =>
    if classes[s.val]'(by simp [classes]) = j.val then
      weights[s.val]'(by simp [weights]) else 0)

private theorem withSignedPairCombine_eq (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (f : ((Fin c → Int) → Fin (signedPairColumnCount a b) → Int) → α) :
    withSignedPairCombine a b f = f (signedPairCombine a b) := by
  unfold withSignedPairCombine
  dsimp only
  congr 1
  funext v j
  simp only [signedPairCombine,Array.getElem_ofFn]
  congr 1
  funext s
  change (if (signedPairSourceClass a b s).val = j.val then _ else _) = _
  by_cases same : signedPairSourceClass a b s = j
  · simp [same]
  · have values : (signedPairSourceClass a b s).val ≠ j.val := fun h => same (Fin.ext h)
    simp [same,values]

private def signedPairPackedSystem (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    (Fin r → Fin (signedPairColumnCount a b) → Int) × (Fin r → Int) :=
  withSignedPairCombine a b fun combine => packSystem fun i => (combine (a i),b i)

private theorem signedPairPackedSystem_eq (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    signedPairPackedSystem a b = (signedPairCollapseMatrix a b,b) := by
  rw [signedPairPackedSystem,withSignedPairCombine_eq,packSystem_eq]
  apply Prod.ext
  · funext i j
    exact (signedPairCollapseMatrix_apply a b i j).symm
  · rfl

private abbrev transpose (a : ι → κ → Int) : κ → ι → Int := fun s i => a i s
private abbrev homogeneousTarget (n : Nat) : Fin n → Int := fun _ => 0

/-- Number of row classes identified by the two-entry columns. -/
abbrev signedRowCount (a : Fin r → Fin c → Int) : Nat :=
  signedPairColumnCount (transpose a) (homogeneousTarget c)

theorem signedRowCount_le (a : Fin r → Fin c → Int) : signedRowCount a ≤ r :=
  signedPairColumnCount_le (transpose a) (homogeneousTarget c)

theorem signedRowCount_lt_of_column_oddPair (a : Fin r → Fin c → Int) {s : Fin c}
    (pair : IsOddPair (fun i => a i s)) : signedRowCount a < r :=
  signedPairColumnCount_lt_of_zero_oddPair (transpose a) (homogeneousTarget c) (i := s) rfl pair

/-- Combine the equations and targets using the signed relations in
the homogeneous transpose system. -/
def signedRowSystem (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    (Fin (signedRowCount a) → Fin c → Int) × (Fin (signedRowCount a) → Int) :=
  withSignedPairCombine (transpose a) (homogeneousTarget c) fun combine =>
    packSystem fun k => (fun s => combine (transpose a s) k,combine b k)

theorem signedRowSystem_scale_target (a : Fin r → Fin c → Int) (b : Fin r → Int) (factor : Int) :
    signedRowSystem a (fun i => factor * b i) =
      ((signedRowSystem a b).1,fun k => factor * (signedRowSystem a b).2 k) := by
  simp only [signedRowSystem,withSignedPairCombine_eq,packSystem_eq]
  congr 1
  funext k
  exact dot_scale _ _ _ _

private theorem signedRowSystem_pairings (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (y : Fin (signedRowCount a) → Int) :
    let lift := signedPairLift (transpose a) (homogeneousTarget c) y
    dot (List.finRange _) y (signedRowSystem a b).2 = dot (List.finRange r) lift b ∧
      ∀ s, dot (List.finRange _) y (fun k => (signedRowSystem a b).1 k s) =
        dot (List.finRange r) lift (transpose a s) := by
  have pair (v : Fin r → Int) :
      dot (List.finRange _) y (signedPairCombine (transpose a) (homogeneousTarget c) v) =
        dot (List.finRange r) (signedPairLift (transpose a) (homogeneousTarget c) y) v := by
    rw [dot_comm _ y,dot_signedPairCombine,dot_comm _ v]
  simp only [signedRowSystem,withSignedPairCombine_eq]
  rw [packSystem_eq (fun k s => signedPairCombine (transpose a) (homogeneousTarget c) (transpose a s) k)
    (signedPairCombine (transpose a) (homogeneousTarget c) b)]
  exact ⟨pair b,fun s => pair (transpose a s)⟩

/-- Signed relations in the transpose preserve the primal solvability
test. The signed sums are applied to the coefficients and targets alike. -/
theorem oddSignedRowSystem_soluble_iff (a : Fin r → Fin c → Int) (b : Fin r → Int) (j : Nat) :
    Soluble j (List.finRange (signedRowCount a)) (signedRowSystem a b).1 (signedRowSystem a b).2 ↔
      Soluble j (List.finRange r) a b := by
  rw [soluble_iff_annihilator_dvd,soluble_iff_annihilator_dvd]
  constructor
  · intro test w annihilates
    have homogeneous (s : Fin c) : (2 : Int)^j ∣ homogeneousTarget c s -
        dot (List.finRange r) (transpose a s) w := by
      change (2 : Int)^j ∣ 0 - dot (List.finRange r) (fun i => a i s) w
      rw [Int.zero_sub,Int.dvd_neg,dot_comm]
      exact annihilates s
    obtain ⟨y,equivalent⟩ := signedPairLift_of_solution (transpose a) (homogeneousTarget c) j w homogeneous
    have difference (v : Fin r → Int) :
        (2 : Int)^j ∣ dot (List.finRange r) w v -
          dot (List.finRange r) (signedPairLift (transpose a) (homogeneousTarget c) y) v := by
      rw [dot_comm _ w v,dot_comm _ (signedPairLift (transpose a) (homogeneousTarget c) y) v]
      exact dot_mod_right _ _ v w _ (fun i _ => equivalent i)
    obtain ⟨target,columns⟩ := signedRowSystem_pairings a b y
    have reduced : ∀ s, (2 : Int)^j ∣ dot (List.finRange _) y (fun k => (signedRowSystem a b).1 k s) := by
      intro s
      rw [columns]
      simpa only [Int.sub_sub_self] using Int.dvd_sub (annihilates s) (difference (transpose a s))
    have value := test y reduced
    rw [target] at value
    simpa only [Int.sub_add_cancel] using Int.dvd_add (difference b) value
  · intro test y annihilates
    obtain ⟨target,columns⟩ := signedRowSystem_pairings a b y
    rw [target]
    exact test (signedPairLift (transpose a) (homogeneousTarget c) y)
      (fun s => by rw [← columns]; exact annihilates s)

theorem signedRowSystem_soluble_iff (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (_unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (j : Nat) :
    Soluble j (List.finRange (signedRowCount a)) (signedRowSystem a b).1 (signedRowSystem a b).2 ↔
      Soluble j (List.finRange r) a b :=
  oddSignedRowSystem_soluble_iff a b j

/-- Compute the threshold by grouping signed rows before splitting
into support components. -/
def signedRowThreshold (a : Fin r → Fin c → Int) (b : Fin r → Int) : Option Nat :=
  let packed := signedRowSystem a b
  componentThreshold packed.1 packed.2

theorem oddSignedRowThreshold_eq_threshold (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    signedRowThreshold a b = threshold r c a b := by
  apply eq_of_allows_iff
  intro j
  rw [signedRowThreshold,componentThreshold_eq_threshold,← threshold_valid,← threshold_valid]
  exact oddSignedRowSystem_soluble_iff a b j

theorem signedRowThreshold_eq_threshold (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (_unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) :
    signedRowThreshold a b = threshold r c a b :=
  oddSignedRowThreshold_eq_threshold a b

/-- Check incidence after combining the signed rows. The target weight
counts absolute coefficients in the combined target. -/
def signedRowIncidenceProfile (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (baseExponent : Nat) : IncidenceProfile :=
  let packed := signedRowSystem a b
  activeIncidenceProfile packed.1 packed.2 baseExponent

theorem threshold_signedRow_incidence_weight_bound (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (base : Nat)
    (checked : (signedRowIncidenceProfile a b (base+1)).checked = true)
    (e : Nat) (finite : threshold r c a b = some e) (started : base+1 ≤ e) :
    2^e ≤ (signedRowIncidenceProfile a b (base+1)).maxTargetWeight := by
  let packed := signedRowSystem a b
  have reduced := (componentThreshold_eq_threshold packed.1 packed.2).symm.trans
    ((signedRowThreshold_eq_threshold a b unitMatrix).trans finite)
  exact threshold_checked_incidence_weight_bound_of_active_blocks
    packed.1 packed.2 base checked e reduced started

/-- Exact threshold computed after collapsing zero-target pair rows. -/
def signedPairCollapseThreshold (a : Fin r → Fin c → Int) (b : Fin r → Int) : Option Nat :=
  let packed := signedPairPackedSystem a b
  componentThreshold packed.1 packed.2

theorem signedPairCollapseThreshold_eq_components (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    signedPairCollapseThreshold a b = componentThreshold (signedPairCollapseMatrix a b) b := by
  rw [signedPairCollapseThreshold,signedPairPackedSystem_eq]

theorem oddSignedPairCollapseThreshold_eq_threshold (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    signedPairCollapseThreshold a b = threshold r c a b := by
  apply eq_of_allows_iff
  intro j
  rw [signedPairCollapseThreshold_eq_components,componentThreshold_eq_threshold,
    ← threshold_valid,← threshold_valid]
  exact oddSignedPairCollapse_soluble_iff a b j

theorem signedPairCollapseThreshold_eq_threshold (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (_unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) :
    signedPairCollapseThreshold a b = threshold r c a b :=
  oddSignedPairCollapseThreshold_eq_threshold a b

/-- Packed system after identifying sources along signed pairs. -/
def signedColumnSystem (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    (Fin r → Fin (signedPairColumnCount a b) → Int) × (Fin r → Int) :=
  signedPairPackedSystem a b

private def columnsFromBlocks (a : Fin r → Fin c → Int) (groups : Components) :
    Fin r → Fin (columnKeys groups c).length → Int :=
  fun i k => dot (List.finRange c) (a i) (fun s =>
    if (columnKeys groups c).idxOf (chosenIndex groups s) = k.val then chosenWeight groups s else 0)

private theorem signedColumnSystem_eq_columnsFromBlocks (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    signedColumnSystem a b = (columnsFromBlocks a (signBlocks a b),b) := by
  rw [signedColumnSystem,signedPairPackedSystem_eq]
  congr 1
  funext i k
  rw [signedPairCollapseMatrix_apply]
  simp only [columnsFromBlocks,signedPairSourceClass,projectToKey]
  congr 1
  funext s
  congr 1
  exact propext ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩

/-- Scaling a target by a nonzero factor commutes with the signed column reduction. -/
theorem signedColumnSystem_scale_target (a : Fin r → Fin c → Int) (b : Fin r → Int)
    {factor : Int} (nonzero : factor ≠ 0) :
    let scaled := fun i => factor * b i
    (⟨signedPairColumnCount a scaled,(signedColumnSystem a scaled).1,(signedColumnSystem a scaled).2⟩ :
      Σ k, (Fin r → Fin k → Int) × (Fin r → Int)) =
    ⟨signedPairColumnCount a b,(signedColumnSystem a b).1,fun i => factor * (signedColumnSystem a b).2 i⟩ := by
  dsimp only
  rw [signedColumnSystem_eq_columnsFromBlocks,signedColumnSystem_eq_columnsFromBlocks]
  simp only [signedPairColumnCount]
  rw [signBlocks_preserve_zero_pattern a _ b (fun i => by simp [Int.mul_eq_zero,nonzero])]

theorem signedColumnSystem_threshold (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    let reduced := signedColumnSystem a b
    threshold _ _ reduced.1 reduced.2 = threshold r c a b := by
  let reduced := signedColumnSystem a b
  exact (componentThreshold_eq_threshold reduced.1 reduced.2).symm.trans
    (oddSignedPairCollapseThreshold_eq_threshold a b)

/-- Combine signed rows and then substitute the signed relations in the
resulting zero-target equations. -/
def combinedSignedSystem (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    let rows := signedRowSystem a b
    (Fin (signedRowCount a) → Fin (signedPairColumnCount rows.1 rows.2) → Int) × (Fin (signedRowCount a) → Int) :=
  let rows := signedRowSystem a b
  signedPairPackedSystem rows.1 rows.2

theorem combinedSignedSystem_threshold (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    let reduced := combinedSignedSystem a b
    threshold _ _ reduced.1 reduced.2 = threshold r c a b := by
  let rows := signedRowSystem a b
  let reduced := combinedSignedSystem a b
  change threshold _ _ reduced.1 reduced.2 = threshold r c a b
  have rowReduction := oddSignedRowThreshold_eq_threshold a b
  rw [signedRowThreshold,componentThreshold_eq_threshold] at rowReduction
  exact (componentThreshold_eq_threshold reduced.1 reduced.2).symm.trans
    ((oddSignedPairCollapseThreshold_eq_threshold rows.1 rows.2).trans rowReduction)

/-- Exact threshold after one signed row and column reduction. -/
def combinedSignedThreshold (a : Fin r → Fin c → Int) (b : Fin r → Int) : Option Nat :=
  let reduced := combinedSignedSystem a b
  componentThreshold reduced.1 reduced.2

theorem combinedSignedThreshold_eq_threshold (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    combinedSignedThreshold a b = threshold r c a b := by
  rw [combinedSignedThreshold,componentThreshold_eq_threshold]
  exact combinedSignedSystem_threshold a b

/-- Check incidence after combining both rows and columns. -/
def combinedSignedIncidenceProfile (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (baseExponent : Nat) : IncidenceProfile :=
  let reduced := combinedSignedSystem a b
  activeIncidenceProfile reduced.1 reduced.2 baseExponent

theorem threshold_combinedSigned_incidence_weight_bound (a : Fin r → Fin c → Int)
    (b : Fin r → Int) (base : Nat) (checked : (combinedSignedIncidenceProfile a b (base+1)).checked = true)
    (e : Nat) (finite : threshold r c a b = some e) (started : base+1 ≤ e) :
    2^e ≤ (combinedSignedIncidenceProfile a b (base+1)).maxTargetWeight := by
  let reduced := combinedSignedSystem a b
  exact threshold_checked_incidence_weight_bound_of_active_blocks reduced.1 reduced.2 base checked e
    ((combinedSignedSystem_threshold a b).trans finite) started

/-- Check incidence in the signed pair reduction, where the coefficients
need not be units. -/
def signedPairIncidenceProfile (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (baseExponent : Nat) : IncidenceProfile :=
  let packed := signedPairPackedSystem a b
  activeIncidenceProfile packed.1 packed.2 baseExponent

theorem threshold_signedPair_incidence_order_bound (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (base : Nat) (checked : (signedPairIncidenceProfile a b (base+1)).checked = true)
    (e : Nat) (finite : threshold r c a b = some e) (started : base+1 ≤ e) :
    2^e ≤ (signedPairIncidenceProfile a b (base+1)).maxTargets := by
  have collapsed : threshold r _ (signedPairCollapseMatrix a b) b = some e := by
    rw [← componentThreshold_eq_threshold,← signedPairCollapseThreshold_eq_components,
      signedPairCollapseThreshold_eq_threshold a b unitMatrix]
    exact finite
  simp only [signedPairIncidenceProfile,signedPairPackedSystem_eq] at checked ⊢
  exact threshold_checked_incidence_order_bound_of_active_blocks (signedPairCollapseMatrix a b) b
    unitTarget base checked e collapsed started

/-- Number of original columns represented by a reduced variable. -/
def signedPairClassSize (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (j : Fin (signedPairColumnCount a b)) : Nat :=
  ((List.finRange c).map (signedPairSourceClass a b)).count j

/-- Largest number of original columns represented by a reduced variable. -/
def signedPairMaxClassSize (a : Fin r → Fin c → Int) (b : Fin r → Int) : Nat :=
  let classes := (List.finRange c).map (signedPairSourceClass a b)
  (((List.finRange (signedPairColumnCount a b)).map fun j => classes.count j).max?).getD 0

theorem signedPairClassSize_le_max (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (j : Fin (signedPairColumnCount a b)) :
    signedPairClassSize a b j ≤ signedPairMaxClassSize a b :=
  List.le_max?_getD_of_mem (List.mem_map_of_mem (List.mem_finRange j))

private theorem natAbs_masked_dot_le (xs : List (Fin c)) (f weight : Fin c → Int)
    (group : Fin c → Fin d) (j : Fin d) (m : Nat)
    (fBound : ∀ s, (f s).natAbs ≤ m) (weightUnit : ∀ s, (weight s).natAbs ≤ 1) :
    (dot xs f (fun s => if group s = j then weight s else 0)).natAbs ≤
      m * (xs.filter fun s => group s == j).length := by
  induction xs with
  | nil => simp [dot]
  | cons s xs ih =>
    change (f s * (if group s = j then weight s else 0) +
      dot xs f (fun t => if group t = j then weight t else 0)).natAbs ≤ _
    by_cases same : group s = j
    · simp only [List.filter_cons,beq_iff_eq,ite_eq_left same,List.length_cons,Nat.mul_add,Nat.mul_one]
      have entry := Nat.mul_le_mul (fBound s) (weightUnit s)
      rw [Nat.mul_one] at entry
      have bound := Int.natAbs_add_le (f s * weight s)
        (dot xs f (fun t => if group t = j then weight t else 0))
      rw [Int.natAbs_mul] at bound
      omega
    · simpa only [List.filter_cons,beq_iff_eq,ite_eq_right same,Int.mul_zero,Int.zero_add] using ih

private theorem signedPair_dot_le (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (j : Fin (signedPairColumnCount a b)) (f : Fin c → Int) (m : Nat)
    (bounded : ∀ s, (f s).natAbs ≤ m) :
    (dot (List.finRange c) f (fun s =>
      if signedPairSourceClass a b s = j then chosenWeight (signBlocks a b) s else 0)).natAbs ≤
      m * signedPairClassSize a b j := by
  simpa only [signedPairClassSize,List.count_eq_length_filter,List.filter_map,List.length_map,
    Function.comp_def] using natAbs_masked_dot_le (List.finRange c) f (chosenWeight (signBlocks a b))
      (signedPairSourceClass a b) j m bounded (fun s => by unfold chosenWeight; split <;> decide)

private theorem row_cross_unit (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (unique : ∀ i k s, b i ≠ 0 → b k ≠ 0 → a i s ≠ 0 → a k s ≠ 0 → i = k)
    (i k : Fin r) (s : Fin c) : (a i s * b k - a k s * b i).natAbs ≤ 1 := by
  have left := Nat.mul_le_mul (unitMatrix i s) (unitTarget k)
  have right := Nat.mul_le_mul (unitMatrix k s) (unitTarget i)
  by_cases first : b i = 0
  · simpa [first,Int.natAbs_mul] using left
  by_cases second : b k = 0
  · simpa [second,Int.natAbs_mul] using right
  by_cases same : i = k
  · simp [same]
  by_cases entry : a i s = 0
  · simpa [entry,Int.natAbs_mul] using right
  have other : a k s = 0 := Classical.byContradiction fun nonzero =>
    same (unique i k s first second entry nonzero)
  simpa [other,Int.natAbs_mul] using left

private theorem signedPair_cross_le (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (unique : ∀ i k s, b i ≠ 0 → b k ≠ 0 → a i s ≠ 0 → a k s ≠ 0 → i = k)
    (i k : Fin r) (s : Fin (signedPairColumnCount a b)) :
    (signedPairCollapseMatrix a b i s * b k - signedPairCollapseMatrix a b k s * b i).natAbs ≤
      signedPairClassSize a b s := by
  rw [signedPairCollapseMatrix_apply,signedPairCollapseMatrix_apply,← dot_cross]
  simpa only [Nat.one_mul] using signedPair_dot_le a b s (fun t => a i t * b k - a k t * b i) 1
    (row_cross_unit a b unitMatrix unitTarget unique i k)

private theorem order_le_natAbs {e : Nat} {n : Int} (nonzero : n ≠ 0) (divides : (2 : Int)^e ∣ n) :
    2^e ≤ n.natAbs := Nat.le_of_dvd
  (Nat.pos_of_ne_zero (fun h => nonzero (Int.natAbs_eq_zero.mp h)))
  (by simpa only [Int.natAbs_pow,show (2 : Int).natAbs = 2 by decide] using
    Int.natAbs_dvd_natAbs.mpr divides)

/-- When active reduced blocks have at most one variable and each original
source meets at most one nonzero target, its class size bounds the full
order of a finite positive obstruction. -/
theorem exists_large_signedPair_class_of_finite (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (width : activeSupportColumnCount (signedPairCollapseMatrix a b) b ≤ 1)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (unique : ∀ i k s, b i ≠ 0 → b k ≠ 0 → a i s ≠ 0 → a k s ≠ 0 → i = k)
    (e : Nat) (finite : threshold r c a b = some e) (positive : 0 < e) :
    ∃ j, 2^e ≤ signedPairClassSize a b j := by
  have collapsed : threshold r _ (signedPairCollapseMatrix a b) b = some e := by
    rw [← componentThreshold_eq_threshold,← signedPairCollapseThreshold_eq_components,
      signedPairCollapseThreshold_eq_threshold a b unitMatrix]
    exact finite
  obtain ⟨i,k,j,_,divisible,fails⟩ :=
    threshold_one_column_residual_of_active_blocks (signedPairCollapseMatrix a b) b width
      unitTarget e collapsed positive
  let residual := signedPairCollapseMatrix a b i j * b k - signedPairCollapseMatrix a b k j * b i
  have nonzero : residual ≠ 0 := fun h =>
    fails (show (2 : Int)^(e+1) ∣ residual by rw [h]; exact Int.dvd_zero _)
  exact ⟨j,Nat.le_trans (order_le_natAbs nonzero divisible)
    (signedPair_cross_le a b unitMatrix unitTarget unique i k j)⟩

private theorem signedPair_minor_le (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (unique : ∀ i k s, b i ≠ 0 → b k ≠ 0 → a i s ≠ 0 → a k s ≠ 0 → i = k)
    (i j k : Fin r) (s t : Fin (signedPairColumnCount a b)) (hi : b i ≠ 0) :
    (augmentedTwoColumnMinor (signedPairCollapseMatrix a b) b i j k s t).natAbs ≤
      2 * signedPairClassSize a b s * signedPairClassSize a b t := by
  let p n := signedPairCollapseMatrix a b n s
  let cross n l := p n * b l - p l * b n
  let u v := a j v * cross i k
  let v w := a k w * cross i j
  let w z := a i z * cross k j
  let weight z := if signedPairSourceClass a b z = t then chosenWeight (signBlocks a b) z else 0
  have linear : augmentedTwoColumnMinor (signedPairCollapseMatrix a b) b i j k s t =
      dot (List.finRange c) (fun z => u z - v z + w z) weight := by
    change signedPairCollapseMatrix a b j t * cross i k -
      signedPairCollapseMatrix a b k t * cross i j +
      signedPairCollapseMatrix a b i t * cross k j = _
    rw [signedPairCollapseMatrix_apply a b j t,signedPairCollapseMatrix_apply a b k t,
      signedPairCollapseMatrix_apply a b i t]
    simp only [u,v,w,dot_add,dot_cross,Int.mul_comm _ (cross k j),dot_scale,weight]
  have termBound (l n m : Fin r) (z : Fin c) : (a l z * cross n m).natAbs ≤ signedPairClassSize a b s := by
    rw [Int.natAbs_mul]
    simpa only [Nat.one_mul] using Nat.mul_le_mul (unitMatrix l z)
      (signedPair_cross_le a b unitMatrix unitTarget unique n m s)
  have vanishes (z : Fin c) : u z = 0 ∨ v z = 0 ∨ w z = 0 := by
    by_cases hj : a j z = 0
    · exact .inl (by simp [u,hj])
    by_cases hk : a k z = 0
    · exact .inr (.inl (by simp [v,hk]))
    by_cases h : a i z = 0
    · exact .inr (.inr (by simp [w,h]))
    by_cases ij : i = j
    · exact .inr (.inl (by simp [v,cross,← ij]))
    by_cases ik : i = k
    · exact .inl (by simp [u,cross,← ik])
    have bj : b j = 0 := Classical.byContradiction fun present => ij (unique i j z hi present h hj)
    have bk : b k = 0 := Classical.byContradiction fun present => ik (unique i k z hi present h hk)
    exact .inr (.inr (by simp [w,cross,bj,bk]))
  rw [linear]
  apply signedPair_dot_le
  intro z
  have h₁ := termBound j i k z
  have h₂ := termBound k i j z
  have h₃ := termBound i k j z
  change (u z).natAbs ≤ _ at h₁
  change (v z).natAbs ≤ _ at h₂
  change (w z).natAbs ≤ _ at h₃
  have sum := Nat.le_trans (Int.natAbs_add_le (u z - v z) (w z))
    (Nat.add_le_add_right (Int.natAbs_sub_le (u z) (v z)) _)
  rcases vanishes z with eq | eq | eq <;> simp only [eq,Int.natAbs_zero] at sum <;> omega

/-- In an active block with at most two reduced variables, a finite positive
order is bounded by one class size or twice the product of two class sizes. -/
theorem signedPair_class_bounds_of_finite (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (width : activeSupportColumnCount (signedPairCollapseMatrix a b) b ≤ 2)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (unique : ∀ i k s, b i ≠ 0 → b k ≠ 0 → a i s ≠ 0 → a k s ≠ 0 → i = k)
    (e : Nat) (finite : threshold r c a b = some e) (positive : 0 < e) :
    (∃ s, 2^e ≤ signedPairClassSize a b s) ∨
      ∃ s t, s ≠ t ∧ 2^e ≤ 2 * signedPairClassSize a b s * signedPairClassSize a b t := by
  have collapsed : threshold r _ (signedPairCollapseMatrix a b) b = some e := by
    rw [← componentThreshold_eq_threshold,← signedPairCollapseThreshold_eq_components,
      signedPairCollapseThreshold_eq_threshold a b unitMatrix]
    exact finite
  rcases threshold_small_column_obstruction_of_active_blocks (signedPairCollapseMatrix a b) b width
      unitTarget e collapsed positive with ⟨i,k,s,_,nonzero,divides⟩ | ⟨i,j,k,s,t,hi,ne,nonzero,divides⟩
  · exact .inl ⟨s,Nat.le_trans (order_le_natAbs nonzero divides)
      (signedPair_cross_le a b unitMatrix unitTarget unique i k s)⟩
  · exact .inr ⟨s,t,ne,Nat.le_trans (order_le_natAbs nonzero divides)
      (signedPair_minor_le a b unitMatrix unitTarget unique i j k s t hi)⟩

/-- The largest single class size or twice the largest product of
distinct class sizes, whichever is greater. -/
def signedPairTwoColumnOrderBound (a : Fin r → Fin c → Int) (b : Fin r → Int) : Nat :=
  let indices := List.finRange (signedPairColumnCount a b)
  let classes := (List.finRange c).map (signedPairSourceClass a b)
  let size := tabulate fun s => classes.count s
  let localMaximum s :=
    (((indices.filter (· != s)).map fun t => 2 * size s * size t).max?).getD 0
  max (signedPairMaxClassSize a b) (((indices.map localMaximum).max?).getD 0)

theorem signedPair_two_column_order_bound (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (width : activeSupportColumnCount (signedPairCollapseMatrix a b) b ≤ 2)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (unique : ∀ i k s, b i ≠ 0 → b k ≠ 0 → a i s ≠ 0 → a k s ≠ 0 → i = k)
    (e : Nat) (finite : threshold r c a b = some e) (positive : 0 < e) :
    2^e ≤ signedPairTwoColumnOrderBound a b := by
  unfold signedPairTwoColumnOrderBound
  dsimp only
  rcases signedPair_class_bounds_of_finite a b width unitMatrix unitTarget unique e finite positive with
    ⟨s,bound⟩ | ⟨s,t,ne,bound⟩
  · exact Nat.le_trans bound (Nat.le_trans (signedPairClassSize_le_max a b s) (Nat.le_max_left ..))
  · apply Nat.le_trans bound
    apply Nat.le_trans _ (Nat.le_max_right ..)
    refine Nat.le_trans ?_ (List.le_max?_getD_of_mem (List.mem_map_of_mem (List.mem_finRange s)))
    have member : t ∈ (List.finRange (signedPairColumnCount a b)).filter (· != s) :=
      List.mem_filter.mpr ⟨List.mem_finRange t,bne_iff_ne.mpr (Ne.symm ne)⟩
    simpa only [tabulate_eq,signedPairClassSize] using
      List.le_max?_getD_of_mem (k := 0) (List.mem_map_of_mem
      (f := fun k => 2 * tabulate (signedPairClassSize a b) s * tabulate (signedPairClassSize a b) k)
      member)

end Collapse

end Jones.Khovanov.TwoPowerCongruence
