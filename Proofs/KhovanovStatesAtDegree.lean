import Proofs.KhovanovConcreteCube

/-! Enumerate only those cube resolutions with a specified normalized degree. -/

namespace Jones.Khovanov.ConcreteCube

open ChainBasis ResolutionComponents

private def bitsAtHeight : (n k : Nat) → List (Fin n → Bool)
  | 0, k => if k = 0 then [Fin.elim0] else []
  | n + 1, k =>
    if n + 1 < k then []
    else (bitsAtHeight n k).map (fun tail => Fin.cases false tail) ++
      (if k = 0 then [] else (bitsAtHeight n (k - 1)).map (fun tail => Fin.cases true tail))

private theorem mem_prefix {n : Nat} (xs : List (Fin n → Bool)) (add : Bool) (bits : Fin (n + 1) → Bool) :
    bits ∈ xs.map (fun tail => Fin.cases add tail) ↔ bits 0 = add ∧ (fun i => bits i.succ) ∈ xs := by
  constructor
  · intro hm
    obtain ⟨tail,member,rfl⟩ := List.mem_map.mp hm
    simpa using member
  · rintro ⟨first,tail⟩
    refine List.mem_map.mpr ⟨_,tail,?_⟩
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simpa using first.symm
    · simp

private theorem codeHeight_split {n : Nat} (bits : Fin (n + 1) → Bool) :
    codeHeight bits = codeHeight (fun i => bits i.succ) + (if bits 0 then 1 else 0) := by
  rw [codeHeight, List.ofFn_succ, List.countP_cons]
  rfl

private theorem mem_bitsAtHeight (n k : Nat) (bits : Fin n → Bool) :
    bits ∈ bitsAtHeight n k ↔ codeHeight bits = k := by
  induction n generalizing k with
  | zero =>
    have unique : bits = Fin.elim0 := funext (fun i => i.elim0)
    subst bits
    by_cases zero : k = 0 <;> simp [bitsAtHeight,codeHeight,zero,eq_comm]
  | succ n ih =>
    by_cases tooHigh : n + 1 < k
    · have bounded : codeHeight bits ≤ n + 1 := by
        unfold codeHeight
        simpa using (List.countP_le_length (p := id) (l := List.ofFn bits))
      simp [bitsAtHeight,tooHigh,show codeHeight bits ≠ k by omega]
    · rw [bitsAtHeight, ite_eq_right tooHigh]
      simp only [List.mem_append,mem_prefix,ih,codeHeight_split]
      cases first : bits 0 <;> cases k <;> simp [first,mem_prefix,ih] <;> omega

private theorem bitsAtHeight_nodup (n k : Nat) : (bitsAtHeight n k).Nodup := by
  induction n generalizing k with
  | zero => by_cases empty : k = 0 <;> simp [bitsAtHeight, empty]
  | succ n ih =>
    have prefix_nodup (height : Nat) (bit : Bool) :
        ((bitsAtHeight n height).map (fun tail => (Fin.cases bit tail : Fin (n+1) → Bool))).Nodup := by
      apply List.pairwise_map.mpr
      exact (ih height).imp (fun ne same => ne (funext fun j => congrFun same j.succ))
    by_cases tooHigh : n + 1 < k
    · simp [bitsAtHeight, tooHigh]
    · rw [bitsAtHeight, ite_eq_right tooHigh]
      by_cases empty : k = 0
      · simpa only [empty, ite_true, List.append_nil] using prefix_nodup k false
      · rw [ite_eq_right empty, List.nodup_append]
        refine ⟨prefix_nodup k false, prefix_nodup (k-1) true, ?_⟩
        intro a ha b hb same
        have first := (mem_prefix _ _ _).mp ha |>.1
        have second := (mem_prefix _ _ _).mp hb |>.1
        exact Bool.false_ne_true (first.symm.trans ((congrFun same 0).trans second))

/-- Enumerate enhancements only after selecting the resolutions in a
specified homological degree. -/
def statesAtDegree (word : BraidWord n) (degree : Int) : List (State word) :=
  let height := degree + negativeCrossings word
  if height < 0 then []
  else (bitsAtHeight word.length height.toNat).flatMap fun bits =>
    (labelings (closedComponents (rows word bits))).attach.map fun t => ⟨bits,t.val,t.property⟩

theorem mem_statesAtDegree {word : BraidWord n} (s : State word) (degree : Int) :
    s ∈ statesAtDegree word degree ↔ s.bidegree.1 = degree := by
  let k := degree + (negativeCrossings word : Int)
  change s ∈ (if k < 0 then [] else (bitsAtHeight word.length k.toNat).flatMap fun bits =>
    (labelings (closedComponents (rows word bits))).attach.map fun t => ⟨bits,t.val,t.property⟩) ↔
    (codeHeight s.bits : Int) - (negativeCrossings word : Int) = degree
  by_cases negative : k < 0
  · rw [ite_eq_left negative]
    exact ⟨fun empty => False.elim (List.not_mem_nil empty),fun same => by dsimp [k] at negative; omega⟩
  · rw [ite_eq_right negative]
    have cast : (k.toNat : Int) = k := Int.toNat_of_nonneg (Int.le_of_not_gt negative)
    constructor
    · intro present
      obtain ⟨bits,hm,hl⟩ := List.mem_flatMap.mp present
      obtain ⟨label,_,equal⟩ := List.mem_map.mp hl
      have bitsEqual := congrArg State.bits equal
      change bits = s.bits at bitsEqual
      have height := (mem_bitsAtHeight word.length k.toNat s.bits).mp (bitsEqual ▸ hm)
      dsimp [k] at cast
      omega
    · intro equal
      have height : codeHeight s.bits = k.toNat := by dsimp [k] at cast; omega
      exact List.mem_flatMap.mpr ⟨s.bits,(mem_bitsAtHeight _ _ _).mpr height,
        List.mem_map.mpr ⟨⟨s.labels,s.valid⟩,List.mem_attach _ _,rfl⟩⟩

theorem statesAtDegree_nodup (word : BraidWord n) (degree : Int) : (statesAtDegree word degree).Nodup := by
  unfold statesAtDegree
  dsimp only
  split
  · simp
  · rw [List.Nodup, List.pairwise_flatMap]
    constructor
    · intro bits _
      let labels := labelings (closedComponents (rows word bits))
      have nd : (labels.attach.map Subtype.val).Nodup := by
        rw [show labels.attach.map Subtype.val = labels from
          (List.attach_map_val (f := id) (l := labels)).trans (List.map_id _)]
        exact labelings_nodup _
      apply List.pairwise_map.mpr
      exact (List.pairwise_map.mp nd).imp (fun ne eq => ne (congrArg State.labels eq))
    · refine (bitsAtHeight_nodup _ _).imp ?_
      intro a b ne x hx y hy eq
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg State.bits eq)

end Jones.Khovanov.ConcreteCube
