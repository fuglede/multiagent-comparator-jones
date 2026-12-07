import Proofs.AdjacentTraceAssembly
import Proofs.UnsignedCycleReplay

/-! A canonical order for the distant-commutation class, obtained by assembling
its adjacent projections. -/

namespace Jones.AdjacentProjection

open OverlapPartition SignedArtin

private def prescribedOrders (w : List Nat) (n : Nat) : List (List Nat) :=
  assembleWords (fun i => w.count i) (fun k => [unsignedAdjacentTrace k w]) n

private theorem prescribedOrders_singleton (w : List Nat) (n : Nat) :
    ∃ v, prescribedOrders w n = [v] := by
  induction n with
  | zero => exact ⟨[],rfl⟩
  | succ k ih =>
    cases k with
    | zero => exact ⟨_,rfl⟩
    | succ k =>
      obtain ⟨v,hv⟩ := ih
      unfold prescribedOrders at hv ⊢
      simp only [assembleWords, hv, List.flatMap_cons, List.map_cons, List.map_nil,
        List.flatMap_nil, List.append_nil]
      exact ⟨_,rfl⟩

/-- Assemble the unique prescribed order at the given width. -/
def normalOrder (n : Nat) (w : List Nat) : List Nat := (prescribedOrders w n).headD []

private theorem prescribedOrders_eq (w : List Nat) (n : Nat) :
    prescribedOrders w n = [normalOrder n w] := by
  obtain ⟨v,h⟩ := prescribedOrders_singleton w n
  simp [normalOrder,h]

/-- The order retains every generator multiplicity and every adjacent projection. -/
theorem normalOrder_realizes (n : Nat) (w : List Nat) (bound : ∀ i ∈ w, i < n) :
    (∀ i ∈ normalOrder n w, i < n) ∧
      (∀ i < n, (normalOrder n w).count i = w.count i) ∧
      ∀ k, 0 < k → k < n →
        unsignedAdjacentTrace k (normalOrder n w) = unsignedAdjacentTrace k w := by
  obtain ⟨v,member,range,counts,trace⟩ :=
    assembly_cover (w.count ·) (fun k => [unsignedAdjacentTrace k w]) n w bound
      (fun _ _ => rfl) (fun _ _ _ => List.mem_cons_self)
  change v ∈ prescribedOrders w n at member
  rw [prescribedOrders_eq] at member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨range,counts,trace⟩

/-- Assemble the signed braid without changing the order of its adjacent crossings. -/
theorem normalOrder_lift (w : BraidWord n) :
    ∃ v : BraidWord n, unsigned v = normalOrder n (unsigned w) ∧ v.Perm w ∧ Equivalent w v := by
  have bound : ∀ i ∈ unsigned w, i < n := by
    intro i member
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp member
    exact c.index.isLt
  obtain ⟨range,counts,traces⟩ := normalOrder_realizes n (unsigned w) bound
  exact lift_unsigned_word w _ range counts traces

private theorem chosen_eq {u v : List Nat} (n : Nat)
    (counts : ∀ i < n, u.count i = v.count i)
    (traces : ∀ k, 0 < k → k < n → unsignedAdjacentTrace k u = unsignedAdjacentTrace k v) :
    ∀ k ≤ n, prescribedOrders u k = prescribedOrders v k := by
  intro k bound
  induction k with
  | zero => rfl
  | succ i ih =>
    cases i with
    | zero =>
      simp only [prescribedOrders,assembleWords,counts 0 (by omega)]
    | succ i =>
      specialize ih (by omega)
      unfold prescribedOrders at ih ⊢
      simp only [assembleWords, ih, traces (i+1) (by omega) (by omega)]

theorem normalOrder_idem (n : Nat) (w : List Nat) (bound : ∀ i ∈ w, i < n) :
    normalOrder n (normalOrder n w) = normalOrder n w := by
  obtain ⟨_,counts,traces⟩ := normalOrder_realizes n w bound
  exact congrArg (·.headD []) (chosen_eq n counts traces n (Nat.le_refl n))

/-- If every prescribed trace is allowed, the assembled list contains the normal order. -/
theorem normalOrder_mem_assemble (n : Nat) (w : List Nat)
    (counts : Nat → Nat) (allowed : Nat → List (List Bool))
    (count : ∀ i < n, w.count i = counts i)
    (trace : ∀ i, 0 < i → i < n → unsignedAdjacentTrace i w ∈ allowed i) :
    normalOrder n w ∈ assembleWords counts allowed n := by
  have subset : ∀ k ≤ n, prescribedOrders w k ⊆ assembleWords counts allowed k := by
    intro k width
    induction k with
    | zero => exact fun _ h => h
    | succ k ih =>
      cases k with
      | zero =>
        change [List.replicate (w.count 0) 0] ⊆ [List.replicate (counts 0) 0]
        rw [count 0 (by omega)]
        exact fun _ h => h
      | succ k =>
        intro v hv
        simp only [prescribedOrders,assembleWords] at hv ⊢
        obtain ⟨u,member,child⟩ := List.mem_flatMap.mp hv
        obtain ⟨bits,eq,rfl⟩ := List.mem_map.mp child
        obtain rfl := List.mem_singleton.mp eq
        exact List.mem_flatMap.mpr ⟨u,ih (by omega) member,
          List.mem_map_of_mem (trace (k+1) (by omega) (by omega))⟩
  apply subset n (Nat.le_refl n)
  rw [prescribedOrders_eq]
  exact List.mem_cons_self

/-- Fixed-length unsigned words are compared by their base-width codes. -/
def orderCode (n : Nat) (order : List Nat) : Nat := order.foldl (fun c i => n*c+i) 0

def IsNormal (w : BraidWord n) : Prop := normalOrder n (unsigned w) = unsigned w

def IsLeastNormal (w : BraidWord n) : Prop :=
  ∀ v : BraidWord n, MarkovEquivalent ⟨n,w⟩ ⟨n,v⟩ → v.length = w.length →
    IsNormal v → orderCode n (unsigned w) ≤ orderCode n (unsigned v)

/-- Minimize the unsigned order among fixed-length Markov-equivalent
braids in adjacent projection normal form. -/
theorem minimizeNormal (w : BraidWord n) (normal : IsNormal w) :
    ∃ v : BraidWord n, MarkovEquivalent ⟨n,w⟩ ⟨n,v⟩ ∧ v.length = w.length ∧
      IsNormal v ∧ IsLeastNormal v := by
  classical
  by_cases lower : ∃ v : BraidWord n, MarkovEquivalent ⟨n,w⟩ ⟨n,v⟩ ∧
      v.length = w.length ∧ IsNormal v ∧ orderCode n (unsigned v) < orderCode n (unsigned w)
  · obtain ⟨v,move,size,next,less⟩ := lower
    obtain ⟨z,later,equal,normalZ,leastZ⟩ := minimizeNormal v next
    exact ⟨z,move.trans later,equal.trans size,normalZ,leastZ⟩
  · exact ⟨w,.refl _,rfl,normal,fun v move size next =>
      Nat.le_of_not_gt (fun less => lower ⟨v,move,size,next,less⟩)⟩
termination_by orderCode n (unsigned w)

/-- Every signed word has a least normal representative at the same width and length. -/
theorem leastNormal (w : BraidWord n) :
    ∃ v : BraidWord n, MarkovEquivalent ⟨n,w⟩ ⟨n,v⟩ ∧ v.length = w.length ∧
      IsNormal v ∧ IsLeastNormal v := by
  obtain ⟨u,indices,perm,move⟩ := normalOrder_lift w
  have bound : ∀ i ∈ unsigned w, i < n := by
    intro i member
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp member
    exact c.index.isLt
  have normal : IsNormal u := by
    unfold IsNormal
    rw [indices,normalOrder_idem n (unsigned w) bound]
  obtain ⟨v,later,equal,normalV,leastV⟩ := minimizeNormal u normal
  exact ⟨v,move.markov.trans later,equal.trans perm.length_eq,normalV,leastV⟩

/-- Adding one gap extends the prescribed order by its adjacent projection. -/
theorem normalOrder_add_gap (k : Nat) (w : List Nat) :
    normalOrder (k+2) w = extendTrace k (normalOrder (k+1) w) (unsignedAdjacentTrace (k+1) w) := by
  have lower : assembleWords (fun i => w.count i) (fun i => [unsignedAdjacentTrace i w]) (k+1) =
      [normalOrder (k+1) w] := prescribedOrders_eq w (k+1)
  rw [normalOrder,prescribedOrders,assembleWords,lower]
  rfl

end Jones.AdjacentProjection
