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

private def pairEdges (a : Fin c → Int) : List Edge :=
  match rowSources a with
  | [s,t] =>
    let opposite := a s == a t
    [(signVertex s false,signVertex t opposite),(signVertex s true,signVertex t (!opposite))]
  | _ => []

private def signedRelations (a : Fin r → Fin c → Int) (b : Fin r → Int) : List Edge :=
  (List.finRange r).flatMap fun i => if b i = 0 then pairEdges (a i) else []

private def signBlocks (a : Fin r → Fin c → Int) (b : Fin r → Int) : Components :=
  (signedRelations a b).foldl joinComponents (ComponentGraph.singletons (signVertices c))

private theorem signedRelations_valid (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (e : Edge) (h : e ∈ signedRelations a b) :
    e.1 ∈ signVertices c ∧ e.2 ∈ signVertices c := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
  split at h
  · unfold pairEdges at h
    split at h
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl <;> exact ⟨signVertex_mem ..,signVertex_mem ..⟩
    · contradiction
  · contradiction

private theorem edge_of_pair (a : Fin r → Fin c → Int) (b : Fin r → Int) (i : Fin r)
    (zero : b i = 0) {s t : Fin c} (pair : rowSources (a i) = [s,t]) :
    let opposite := a i s == a i t
    (signVertex s false,signVertex t opposite) ∈ signedRelations a b ∧
      (signVertex s true,signVertex t (!opposite)) ∈ signedRelations a b := by
  refine ⟨List.mem_flatMap.mpr ⟨i,List.mem_finRange _,?_⟩,List.mem_flatMap.mpr ⟨i,List.mem_finRange _,?_⟩⟩
  · simp [pairEdges,zero,pair]
  · simp [pairEdges,zero,pair]

private theorem balanced_signs_of_cover (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1)
    (pairs : ∀ i, b i = 0 → (rowSources (a i)).length ≤ 2)
    (noSingleton : ∀ i, b i = 0 → (rowSources (a i)).length ≠ 1)
    (accepted : ∀ B ∈ signBlocks a b, ∀ v ∈ B, oppositeSign v ∉ B) :
    ∃ g : Fin c → Int, (∀ s, g s % 2 = 1) ∧
      ∀ i, b i = 0 → dot (List.finRange c) (a i) g = 0 := by
  classical
  let groups := signBlocks a b
  have partition : groups.flatten.Perm (signVertices c) := by
    simpa only [groups,signBlocks,ComponentGraph.flatten_singletons] using
      ComponentGraph.fold_flatten_perm (signedRelations a b) (ComponentGraph.singletons (signVertices c))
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
      have edge := edge_of_pair a b i zero eq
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

end Jones.Khovanov.TwoPowerCongruence
