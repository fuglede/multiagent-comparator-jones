import Proofs.KhovanovConcreteCube
import Init.Data.List.Sort.Lemmas

/-! Enumerate only those cube resolutions with a specified normalized degree. -/

namespace Jones.Khovanov.ConcreteCube

open ChainBasis ResolutionComponents

private def prefixBit (bit : Bool) (tail : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.cases bit tail

private def prefixBitCompiled (bit : Bool) (tail : Fin n → Bool) (i : Fin (n+1)) : Bool :=
  if zero : i.val = 0 then bit
  else tail ⟨i.val-1,by have := i.isLt; omega⟩

-- Fin.cases reduces by induction on the index. Reading a generated resolution
-- needs only the zero test and one read from the tail.
@[csimp] private theorem prefixBit_csimp : @prefixBit = @prefixBitCompiled := by
  funext n bit tail i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [prefixBit,prefixBitCompiled]
  · simp [prefixBit,prefixBitCompiled]

private def bitsAtHeight : (n k : Nat) → List (Fin n → Bool)
  | 0, k => if k = 0 then [Fin.elim0] else []
  | n + 1, k =>
    if n + 1 < k then []
    else (bitsAtHeight n k).map (prefixBit false) ++
      (if k = 0 then [] else (bitsAtHeight n (k - 1)).map (prefixBit true))

private theorem mem_prefix {n : Nat} (xs : List (Fin n → Bool)) (add : Bool) (bits : Fin (n + 1) → Bool) :
    bits ∈ xs.map (prefixBit add) ↔ bits 0 = add ∧ (fun i => bits i.succ) ∈ xs := by
  constructor
  · intro hm
    obtain ⟨tail,member,rfl⟩ := List.mem_map.mp hm
    simpa [prefixBit] using member
  · rintro ⟨first,tail⟩
    refine List.mem_map.mpr ⟨_,tail,?_⟩
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simpa [prefixBit] using first.symm
    · simp [prefixBit]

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
        ((bitsAtHeight n height).map (prefixBit bit)).Nodup := by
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
  else (bitsAtHeight word.length height.toNat).flatMap (statesAtResolution word)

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
  unfold statesAtDegree statesAtResolution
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

/-- A binary key that orders resolutions as in the reference cube. -/
private def resolutionIndex : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, bits => 2 * resolutionIndex (fun i => bits i.succ) + if bits 0 then 1 else 0

private theorem resolutionIndex_prefix (bit : Bool) (tail : Fin n → Bool) :
    resolutionIndex (Fin.cases bit tail) = 2 * resolutionIndex tail + if bit then 1 else 0 := rfl

private theorem resolutionIndex_injective (n : Nat) :
    ∀ {a b : Fin n → Bool}, resolutionIndex a = resolutionIndex b → a = b := by
  induction n with
  | zero => intro a b _; funext i; exact i.elim0
  | succ n ih =>
    intro a b eq
    have tail : resolutionIndex (fun i => a i.succ) = resolutionIndex (fun i => b i.succ) := by
      simp only [resolutionIndex] at eq
      cases ha : a 0 <;> cases hb : b 0 <;> simp [ha,hb] at eq <;> omega
    have head : a 0 = b 0 := by
      simp only [resolutionIndex,tail] at eq
      cases ha : a 0 <;> cases hb : b 0 <;> simp_all
    have equalTail := ih tail
    funext j
    exact Fin.cases head (fun i => congrFun equalTail i) j

private theorem bitVectors_ordered (n : Nat) :
    (BraidCubeStates.bitVectors n).Pairwise (fun a b => resolutionIndex a < resolutionIndex b) := by
  induction n with
  | zero => simp [BraidCubeStates.bitVectors]
  | succ n ih =>
    rw [BraidCubeStates.bitVectors,List.pairwise_flatMap]
    constructor
    · intro bits _
      simp [resolutionIndex_prefix]
    · apply ih.imp
      intro a b smaller x hx y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [resolutionIndex_prefix] <;> omega

private def bitsAtHeightInReferenceOrder (n k : Nat) : List (Fin n → Bool) :=
  (bitsAtHeight n k).mergeSort (fun a b => decide (resolutionIndex a ≤ resolutionIndex b))

private theorem bitsAtHeightInReferenceOrder_eq (n k : Nat) :
    bitsAtHeightInReferenceOrder n k = (BraidCubeStates.bitVectors n).filter (fun bits => decide (codeHeight bits = k)) := by
  let le (a b : Fin n → Bool) : Bool := decide (resolutionIndex a ≤ resolutionIndex b)
  have permutation : (bitsAtHeight n k).Perm
      ((BraidCubeStates.bitVectors n).filter (fun bits => decide (codeHeight bits = k))) :=
    (List.perm_ext_iff_of_nodup (bitsAtHeight_nodup n k) ((BraidCubeStates.bitVectors_nodup n).filter _)).mpr
      (fun bits => by simp [mem_bitsAtHeight,BraidCubeStates.mem_bitVectors])
  have ordered := List.pairwise_mergeSort (le := le)
    (fun a b c => by simp only [le,decide_eq_true_eq]; omega)
    (fun a b => by simp only [le,Bool.or_eq_true,decide_eq_true_eq]; omega) (bitsAtHeight n k)
  have referenceOrdered := ((bitVectors_ordered n).filter (fun bits => decide (codeHeight bits = k))).imp
    (fun h => show le _ _ from decide_eq_true (Nat.le_of_lt h))
  exact List.Perm.eq_of_pairwise (le := fun a b => le a b = true)
    (fun a b _ _ ab ba => resolutionIndex_injective n (Nat.le_antisymm (of_decide_eq_true ab) (of_decide_eq_true ba)))
    ordered referenceOrdered ((List.mergeSort_perm _ le).trans permutation)

/-- Enumerate enhancements in a fixed homological degree in the reference
state order used by coordinate certificates. -/
def statesAtHomologicalDegree (word : BraidWord n) (degree : Int) : List (State word) :=
  ((BraidCubeStates.bitVectors word.length).filter fun bits =>
    decide (homologicalDegree word (codeHeight bits) = degree)).flatMap (statesAtResolution word)

private def statesAtHomologicalDegreeCompiled (word : BraidWord n) (degree : Int) : List (State word) :=
  let height := degree + negativeCrossings word
  if height < 0 then []
  else (bitsAtHeightInReferenceOrder word.length height.toNat).flatMap (statesAtResolution word)

theorem statesAtHomologicalDegree_eq (word : BraidWord n) (degree : Int) :
    statesAtHomologicalDegree word degree = (states word).filter (fun s => decide (s.bidegree.1 = degree)) := by
  rw [statesAtHomologicalDegree,states_eq_flatMap_statesAtResolution,List.filter_flatMap]
  generalize BraidCubeStates.bitVectors word.length = codes
  induction codes with
  | nil => rfl
  | cons bits codes ih =>
    have same : ((statesAtResolution word bits).filter (fun s => decide (s.bidegree.1 = degree))) =
        if homologicalDegree word (codeHeight bits) = degree then statesAtResolution word bits else [] := by
      unfold statesAtResolution
      rw [List.filter_map]
      by_cases good : homologicalDegree word (codeHeight bits) = degree
      · simp only [Function.comp_def,State.bidegree,State.height,good,decide_true,ite_true]
        rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
      · simp [Function.comp_def,State.bidegree,State.height,good]
    by_cases good : homologicalDegree word (codeHeight bits) = degree <;>
      simp [List.flatMap_cons,good,same,ih]

private theorem statesAtHomologicalDegreeCompiled_eq (word : BraidWord n) (degree : Int) :
    statesAtHomologicalDegreeCompiled word degree = statesAtHomologicalDegree word degree := by
  rw [statesAtHomologicalDegreeCompiled,statesAtHomologicalDegree]
  let height := degree + (negativeCrossings word : Int)
  by_cases negative : height < 0
  · rw [ite_eq_left negative]
    have empty : ((BraidCubeStates.bitVectors word.length).filter (fun bits =>
        decide (homologicalDegree word (codeHeight bits) = degree))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro bits _
      have off : homologicalDegree word (codeHeight bits) ≠ degree := by
        unfold homologicalDegree
        dsimp [height] at negative
        omega
      simp [off]
    rw [empty,List.flatMap_nil]
  · rw [ite_eq_right negative,bitsAtHeightInReferenceOrder_eq]
    congr 2
    funext bits
    have cast : (height.toNat : Int) = height := Int.toNat_of_nonneg (Int.le_of_not_gt negative)
    have test : codeHeight bits = height.toNat ↔ homologicalDegree word (codeHeight bits) = degree := by
      dsimp [height,homologicalDegree] at cast ⊢
      omega
    change decide (codeHeight bits = height.toNat) = decide (homologicalDegree word (codeHeight bits) = degree)
    simp only [test]

/-- Compiled evaluation generates only the selected resolutions. Kernel
reduction can still unfold the reference-order filter directly. -/
@[csimp] private theorem statesAtHomologicalDegree_csimp :
    @statesAtHomologicalDegree = @statesAtHomologicalDegreeCompiled := by
  funext n word degree
  exact (statesAtHomologicalDegreeCompiled_eq word degree).symm

end Jones.Khovanov.ConcreteCube
