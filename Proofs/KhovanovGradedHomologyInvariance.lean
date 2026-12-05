import Proofs.KhovanovReduction

/-! Recover the multiplicities of the reduced basis from graded homology. -/

namespace Jones.Khovanov.Reduction

open Pivot

/-- A degree-preserving equivalence of the two homology spaces. -/
structure GradedHomologyEquivalence (c d : FiniteComplex) where
  forward : c.differential.Homology → d.differential.Homology
  backward : d.differential.Homology → c.differential.Homology
  backward_forward : ∀ x, backward (forward x) = x
  forward_backward : ∀ y, forward (backward y) = y
  forward_degree : ∀ {q x}, c.hasDegree q x → d.hasDegree q (forward x)
  backward_degree : ∀ {q y}, d.hasDegree q y → c.hasDegree q (backward y)

private def nodesAt (c : FiniteComplex) (q : Int × Int) : List c.Index :=
  c.nodes.filter (fun a => c.degree a == q)

private theorem mem_nodesAt (c : FiniteComplex) (q : Int × Int) (a : c.Index) :
    a ∈ nodesAt c q ↔ c.degree a = q := by
  simp [nodesAt,c.complete a]

private def readBits (c : FiniteComplex) (q : Int × Int) (v : Vector c.Index)
    (i : Fin (nodesAt c q).length) : Bool := v (nodesAt c q)[i.val]

private def writeBits (c : FiniteComplex) (q : Int × Int) (bits : Fin (nodesAt c q).length → Bool) :
    Vector c.Index := fun a =>
  if has : a ∈ nodesAt c q then bits ⟨(nodesAt c q).idxOf a,List.idxOf_lt_length_of_mem has⟩
  else false

private theorem writeBits_supported (c : FiniteComplex) (q : Int × Int) (bits : Fin (nodesAt c q).length → Bool) :
    supportedIn c.degree q (writeBits c q bits) := by
  intro a outside
  have absent : a ∉ nodesAt c q := fun present => outside ((mem_nodesAt c q a).mp present)
  simp [writeBits,absent]

private theorem read_writeBits (c : FiniteComplex) (q : Int × Int) (bits : Fin (nodesAt c q).length → Bool) :
    readBits c q (writeBits c q bits) = bits := by
  funext i
  have member : (nodesAt c q)[i.val] ∈ nodesAt c q := List.getElem_mem i.isLt
  have nodup : (nodesAt c q).Nodup := c.nodup.filter _
  have idx : (nodesAt c q).idxOf (nodesAt c q)[i.val] = i.val := nodup.idxOf_getElem i.val i.isLt
  unfold readBits writeBits
  rw [dite_eq_left member]
  exact congrArg bits (Fin.ext idx)

private theorem write_readBits (c : FiniteComplex) (q : Int × Int) {v : Vector c.Index}
    (supported : supportedIn c.degree q v) : writeBits c q (readBits c q v) = v := by
  funext a
  by_cases member : a ∈ nodesAt c q
  · rw [writeBits, dite_eq_left member, readBits, List.getElem_idxOf]
  · have outside := fun inside => member ((mem_nodesAt c q a).mpr inside)
    simp [writeBits,member,supported a outside]

private abbrev DegreeClass (c : FiniteComplex) (q : Int × Int) := {x : c.differential.Homology // c.hasDegree q x}

private def encode (r : NormalForm c) (q : Int × Int) (x : DegreeClass c q) :
    Fin (nodesAt r.terminal q).length → Bool := readBits r.terminal q (r.homologyCoordinates x.val)

private def decode (r : NormalForm c) (q : Int × Int) (bits : Fin (nodesAt r.terminal q).length → Bool) :
    DegreeClass c q := by
  let vector := writeBits r.terminal q bits
  refine ⟨r.classOfCoordinates vector,?_⟩
  apply (r.homologyCoordinates_degree (q := q)).mp
  rw [r.homologyCoordinates_classOfCoordinates]
  exact writeBits_supported _ _ _

private theorem encode_decode (r : NormalForm c) (q : Int × Int) (bits : Fin (nodesAt r.terminal q).length → Bool) :
    encode r q (decode r q bits) = bits := by
  change readBits r.terminal q (r.homologyCoordinates (r.classOfCoordinates (writeBits r.terminal q bits))) = bits
  rw [r.homologyCoordinates_classOfCoordinates, read_writeBits]

private theorem decode_encode (r : NormalForm c) (q : Int × Int) (x : DegreeClass c q) :
    decode r q (encode r q x) = x := by
  apply Subtype.ext
  change r.classOfCoordinates (writeBits r.terminal q (readBits r.terminal q (r.homologyCoordinates x.val))) = x.val
  rw [write_readBits _ _ ((r.homologyCoordinates_degree (q := q)).mpr x.property), r.classOfCoordinates_homologyCoordinates]

private theorem bitVectors_length (n : Nat) : (BraidCubeStates.bitVectors n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have size (xs : List (Fin n → Bool)) :
        (xs.flatMap fun tail => ([Fin.cases false tail,Fin.cases true tail] : List (Fin (n+1) → Bool))).length =
          2 * xs.length := by
      induction xs with
      | nil => rfl
      | cons x tail h => simp [h] <;> omega
    rw [BraidCubeStates.bitVectors,size,ih,Nat.pow_succ,Nat.mul_comm]

private theorem sameBitVectorCount {m n : Nat} (f : (Fin m → Bool) → (Fin n → Bool))
    (g : (Fin n → Bool) → (Fin m → Bool)) (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) : m = n := by
  classical
  have nd : ((BraidCubeStates.bitVectors m).map f).Nodup := by
    apply List.pairwise_map.mpr
    refine (BraidCubeStates.bitVectors_nodup m).imp ?_
    intro x y distinct equal
    exact distinct ((gf x).symm.trans ((congrArg g equal).trans (gf y)))
  have perm : ((BraidCubeStates.bitVectors m).map f).Perm (BraidCubeStates.bitVectors n) := by
    apply (List.perm_ext_iff_of_nodup nd (BraidCubeStates.bitVectors_nodup n)).mpr
    intro v
    constructor
    · intro _
      exact BraidCubeStates.mem_bitVectors n v
    · intro _
      exact List.mem_map.mpr ⟨g v,BraidCubeStates.mem_bitVectors m _,fg v⟩
  have equal := perm.length_eq
  rw [List.length_map,bitVectors_length,bitVectors_length] at equal
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp equal

/-- Graded homology equivalences preserve the number of ordinary
surviving generators in each bidegree. -/
theorem GradedHomologyEquivalence.count_degree (same : GradedHomologyEquivalence c d)
    (rc : NormalForm c) (rd : NormalForm d) (q : Int × Int) :
    (nodesAt rc.terminal q).length = (nodesAt rd.terminal q).length := by
  let toDegree (x : DegreeClass c q) : DegreeClass d q := ⟨same.forward x.val,same.forward_degree x.property⟩
  let fromDegree (y : DegreeClass d q) : DegreeClass c q := ⟨same.backward y.val,same.backward_degree y.property⟩
  have inverseC (x : DegreeClass c q) : fromDegree (toDegree x) = x :=
    Subtype.ext (same.backward_forward x.val)
  have inverseD (y : DegreeClass d q) : toDegree (fromDegree y) = y :=
    Subtype.ext (same.forward_backward y.val)
  apply sameBitVectorCount (fun bits => encode rd q (toDegree (decode rc q bits)))
    (fun bits => encode rc q (fromDegree (decode rd q bits)))
  · intro bits
    rw [decode_encode,inverseC,encode_decode]
  · intro bits
    rw [decode_encode,inverseD,encode_decode]

/-- Any two equivalent graded complexes have the same certified
ordinary homology degree table, including multiplicities. -/
theorem GradedHomologyEquivalence.degreeTable_perm (same : GradedHomologyEquivalence c d)
    (rc : NormalForm c) (rd : NormalForm d) : rc.terminal.degreeTable.Perm rd.terminal.degreeTable := by
  apply List.perm_iff_count.mpr
  intro q
  simp only [FiniteComplex.degreeTable,List.count_eq_countP,List.countP_map]
  simpa [nodesAt,List.countP_eq_length_filter,Function.comp_def] using same.count_degree rc rd q

private def mapCycle {α β : Type} {c : Complex α} {d : Complex β} (f : Vector α → Vector β)
    (zeroMap : f zero = zero) (chain : ∀ v, f (c.d v) = d.d (f v)) (cycle : c.Cycle) : d.Cycle :=
  ⟨f cycle.val,(chain cycle.val).symm.trans ((congrArg f cycle.property).trans zeroMap)⟩

private def homologyMap {α β : Type} {c : Complex α} {d : Complex β} (f : Vector α → Vector β)
    (zeroMap : f zero = zero) (addMap : ∀ v w, f (add v w) = add (f v) (f w))
    (chain : ∀ v, f (c.d v) = d.d (f v)) : c.Homology → d.Homology :=
  Quotient.lift (fun cycle => Quotient.mk _ (mapCycle f zeroMap chain cycle)) (by
    rintro u v ⟨w,relation⟩
    apply Quotient.sound
    refine ⟨f w,?_⟩
    change d.d (f w) = add (f u.val) (f v.val)
    rw [← chain,relation,addMap])

private theorem homologyMap_homotopy_inverse {α β : Type} {c : Complex α} {d : Complex β}
    (f : Vector α → Vector β) (g : Vector β → Vector α)
    (fZero : f zero = zero) (gZero : g zero = zero)
    (fAdd : ∀ u v, f (add u v) = add (f u) (f v)) (gAdd : ∀ u v, g (add u v) = add (g u) (g v))
    (fChain : ∀ v, f (c.d v) = d.d (f v)) (gChain : ∀ v, g (d.d v) = c.d (g v))
    (witness : c.Cycle → Vector α) (boundary : ∀ u : c.Cycle, c.d (witness u) = add (g (f u.val)) u.val)
    (x : c.Homology) : homologyMap g gZero gAdd gChain (homologyMap f fZero fAdd fChain x) = x := by
  refine Quotient.inductionOn x (fun cycle => ?_)
  apply Quotient.sound
  exact ⟨witness cycle,boundary cycle⟩

/-- Inverse graded maps on cycle classes identify the ordinary graded homology. -/
def GradedHomologyEquivalence.ofBoundaryWitnesses (c d : FiniteComplex)
    (f : Vector c.Index → Vector d.Index) (g : Vector d.Index → Vector c.Index)
    (fZero : f zero = zero) (gZero : g zero = zero)
    (fAdd : ∀ u v, f (add u v) = add (f u) (f v)) (gAdd : ∀ u v, g (add u v) = add (g u) (g v))
    (fChain : ∀ v, f (c.differential.d v) = d.differential.d (f v))
    (gChain : ∀ v, g (d.differential.d v) = c.differential.d (g v))
    (hc : c.differential.Cycle → Vector c.Index) (hd : d.differential.Cycle → Vector d.Index)
    (gf : ∀ u : c.differential.Cycle, c.differential.d (hc u) = add (g (f u.val)) u.val)
    (fg : ∀ u : d.differential.Cycle, d.differential.d (hd u) = add (f (g u.val)) u.val)
    (fDegree : ∀ {q v}, supportedIn c.degree q v → supportedIn d.degree q (f v))
    (gDegree : ∀ {q v}, supportedIn d.degree q v → supportedIn c.degree q (g v)) :
    GradedHomologyEquivalence c d where
  forward := homologyMap f fZero fAdd fChain
  backward := homologyMap g gZero gAdd gChain
  backward_forward := homologyMap_homotopy_inverse f g fZero gZero fAdd gAdd fChain gChain hc gf
  forward_backward := homologyMap_homotopy_inverse g f gZero fZero gAdd fAdd gChain fChain hd fg
  forward_degree := by
    rintro q x ⟨cycle,representative,support⟩
    exact ⟨mapCycle f fZero fChain cycle,congrArg (homologyMap f fZero fAdd fChain) representative,fDegree support⟩
  backward_degree := by
    rintro q y ⟨cycle,representative,support⟩
    exact ⟨mapCycle g gZero gChain cycle,congrArg (homologyMap g gZero gAdd gChain) representative,gDegree support⟩

/-- Inverse graded chain maps identify the whole graded homology, including
the multiplicities recorded by finite cancellation. -/
def GradedHomologyEquivalence.ofChainMaps (c d : FiniteComplex)
    (f : Vector c.Index → Vector d.Index) (g : Vector d.Index → Vector c.Index)
    (fZero : f zero = zero) (gZero : g zero = zero)
    (fAdd : ∀ u v, f (add u v) = add (f u) (f v)) (gAdd : ∀ u v, g (add u v) = add (g u) (g v))
    (fChain : ∀ v, f (c.differential.d v) = d.differential.d (f v))
    (gChain : ∀ v, g (d.differential.d v) = c.differential.d (g v))
    (gf : ∀ v, g (f v) = v) (fg : ∀ v, f (g v) = v)
    (fDegree : ∀ {q v}, supportedIn c.degree q v → supportedIn d.degree q (f v))
    (gDegree : ∀ {q v}, supportedIn d.degree q v → supportedIn c.degree q (g v)) :
    GradedHomologyEquivalence c d :=
  .ofBoundaryWitnesses c d f g fZero gZero fAdd gAdd fChain gChain (fun _ => zero) (fun _ => zero)
    (fun u => by rw [c.differential.map_zero,gf,add_self])
    (fun u => by rw [d.differential.map_zero,fg,add_self]) fDegree gDegree

open Linearization in
private theorem chainMapOfBasisReindexing (c d : FiniteComplex)
    (f : c.Index → d.Index) (g : d.Index → c.Index) (gf : ∀ s, g (f s) = s) (fg : ∀ t, f (g t) = t)
    (entry : ∀ s t, c.differential.d (basis s) t = d.differential.d (basis (f s)) (f t))
    (v : Vector c.Index) : (fun t => c.differential.d v (g t)) = d.differential.d (v ∘ g) := by
  have nodup : (c.nodes.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact c.nodup.imp (fun ne eq => ne ((gf _).symm.trans ((congrArg g eq).trans (gf _))))
  have basisPerm : (c.nodes.map f).Perm d.nodes := by
    classical
    apply (List.perm_ext_iff_of_nodup nodup d.nodup).mpr
    exact fun t => ⟨fun _ => d.complete t,fun _ => List.mem_map.mpr ⟨g t,c.complete _,fg t⟩⟩
  funext t
  rw [FiniteComplex.differential_columns c.nodes c.nodup c.complete,
    FiniteComplex.differential_columns d.nodes d.nodup d.complete,← sum_perm basisPerm,sum_map_eq]
  apply sum_congr
  intro s _
  simp [entry,gf,fg]

/-- A degree-preserving reindexing of differential columns is a graded
homology equivalence. -/
def GradedHomologyEquivalence.ofBasisReindexing (c d : FiniteComplex)
    (f : c.Index → d.Index) (g : d.Index → c.Index) (gf : ∀ s, g (f s) = s) (fg : ∀ t, f (g t) = t)
    (degree : ∀ s, d.degree (f s) = c.degree s)
    (entry : ∀ s t, c.differential.d (basis s) t = d.differential.d (basis (f s)) (f t)) :
    GradedHomologyEquivalence c d := by
  refine .ofChainMaps c d (fun v => v ∘ g) (fun v => v ∘ f) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (chainMapOfBasisReindexing c d f g gf fg entry) ?_ ?_ ?_ ?_ ?_
  · apply chainMapOfBasisReindexing d c g f fg gf
    intro u v
    simpa [fg] using (entry (g u) (g v)).symm
  · intro v
    funext a
    exact congrArg v (gf a)
  · intro v
    funext a
    exact congrArg v (fg a)
  · intro q v support a wrong
    exact support (g a) (fun eq => wrong ((fg a).symm ▸ (degree (g a)).trans eq))
  · intro q v support a wrong
    exact support (f a) (fun eq => wrong ((degree a).symm.trans eq))


end Jones.Khovanov.Reduction
