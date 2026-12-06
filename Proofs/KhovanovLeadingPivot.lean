import Proofs.KhovanovMinimumPivot

/-! Cancel a minimum-increase pivot in the leading component of a
filtered differential, and read the resulting homology coordinates. -/

namespace Jones.Khovanov.Pivot

open Reduction

variable {α : Type} [DecidableEq α]

/-- Two complexes on the same basis agree in the indicated filtration
increase, and the leading complex has no entries at other increases. -/
def IsLeadingComponent (grade : α → Int) (step : Int) (leading total : Complex α) : Prop :=
  ∀ s t, leading.d (basis s) t = if grade t - grade s = step then total.d (basis s) t else false

variable {leading total : Complex α} {grade : α → Int} {step : Int}

/-- A pivot of the indicated increase is also an entry of the leading complex. -/
def Entry.inLeading (e : Entry total) (component : IsLeadingComponent grade step leading total)
    (gap : grade e.target - grade e.source = step) : Entry leading :=
  ⟨e.source,e.target,e.distinct, by rw [component, ite_eq_left gap]; exact e.nonzero⟩

theorem Entry.reduced_basis_entry {d : Complex α} (e : Entry d) (s t : e.Surviving) :
    e.reduced.d (basis s) t =
      (d.d (basis s.val) t.val ^^ (d.d (basis s.val) e.target && d.d (basis e.source) t.val)) := by
  have extended : e.extend (basis s) = basis s.val := by
    funext a
    by_cases keep : a ≠ e.source ∧ a ≠ e.target
    · simp [Entry.extend, basis, keep, Subtype.ext_iff]
    · have ne : s.val ≠ a := fun eq => keep (eq ▸ s.property)
      simp [Entry.extend, basis, keep, ne]
  rw [e.reduced_apply, extended]
  rfl

/-- Taking the leading component commutes with cancellation at a pivot
of minimum filtration increase. -/
theorem Entry.reduced_isLeadingComponent (e : Entry total)
    (component : IsLeadingComponent grade step leading total)
    (gap : grade e.target - grade e.source = step) (raises : RaisesFiltration grade step total) :
    IsLeadingComponent (fun x : e.Surviving => grade x.val) step (e.inLeading component gap).reduced e.reduced := by
  intro s t
  let e₀ := e.inLeading component gap
  have firstFormula := e₀.reduced_basis_entry (show e₀.Surviving from s) (show e₀.Surviving from t)
  change e₀.reduced.d (basis s) t = _ at firstFormula
  refine firstFormula.trans ?_
  rw [e.reduced_basis_entry]
  change
    (leading.d (basis s.val) t.val ^^ (leading.d (basis s.val) e.target && leading.d (basis e.source) t.val)) =
      if grade t.val - grade s.val = step then
        (total.d (basis s.val) t.val ^^ (total.d (basis s.val) e.target && total.d (basis e.source) t.val))
      else false
  rw [component, component, component]
  by_cases a : grade e.target - grade s.val = step <;>
    by_cases b : grade t.val - grade e.source = step <;> by_cases endGap : grade t.val - grade s.val = step
  all_goals simp only [a, b, endGap, ite_true, ite_false, Bool.false_and, Bool.and_false, Bool.xor_false]
  · omega
  · have below : grade t.val < grade e.source + step := by omega
    rw [raises (basis_above grade e.source) t.val below, Bool.and_false, Bool.xor_false]
  · have below : grade e.target < grade s.val + step := by omega
    rw [raises (basis_above grade s.val) e.target below, Bool.false_and, Bool.xor_false]
  · have leftBelow : grade e.target < grade s.val + step ∨ grade t.val < grade e.source + step := by omega
    rcases leftBelow with low | low
    · rw [raises (basis_above grade s.val) e.target low, Bool.false_and, Bool.xor_false]
    · rw [raises (basis_above grade e.source) t.val low, Bool.and_false, Bool.xor_false]

/-- If the total differential raises filtration strictly farther than
the chosen step, its leading complex has zero differential. -/
theorem IsLeadingComponent.zero_of_larger_increase (component : IsLeadingComponent grade step leading total)
    (nodes : List α) (nd : nodes.Nodup) (complete : ∀ a, a ∈ nodes)
    {later : Int} (strict : step < later) (raises : RaisesFiltration grade later total) :
    ∀ v, leading.d v = zero := by
  intro v
  funext t
  rw [FiniteComplex.differential_columns nodes nd complete]
  change _ = false
  rw [← Linearization.sum_false nodes]
  apply Linearization.sum_congr
  intro s _
  rw [component]
  split
  · rename_i gap
    rw [raises (basis_above grade s) t (by omega), Bool.and_false]
  · exact Bool.and_false _

variable {d : Complex α}

/-- The homology is linearly isomorphic to binary vectors of the stated
dimension. -/
def HasHomologyRank (d : Complex α) (rank : Nat) : Prop :=
  ∃ read : d.Homology → Vector (Fin rank),
    (Function.Injective read ∧ Function.Surjective read) ∧
      ∀ a b, read (d.addClasses a b) = add (read a) (read b)

private def extendBit {n : Nat} (b : Bool) (v : Vector (Fin n)) : Vector (Fin (n+1)) :=
  fun i => Fin.cases b v i

private def binaryVectors : (n : Nat) → List (Vector (Fin n))
  | 0 => [Fin.elim0]
  | n+1 => (binaryVectors n).map (extendBit false) ++ (binaryVectors n).map (extendBit true)

private theorem binaryVectors_length (n : Nat) : (binaryVectors n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binaryVectors, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

private theorem binaryVectors_complete (n : Nat) (v : Vector (Fin n)) : v ∈ binaryVectors n := by
  induction n with
  | zero =>
    have same : v = Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [same]
    exact List.mem_cons_self
  | succ n ih =>
    let tail (i : Fin n) := v i.succ
    have assembled : extendBit (v 0) tail = v := funext (fun i => Fin.cases rfl (fun _ => rfl) i)
    have present := List.mem_map_of_mem (f := extendBit (v 0)) (ih tail)
    rw [assembled] at present
    cases head : v 0 with
    | false => exact List.mem_append_left _ (head ▸ present)
    | true => exact List.mem_append_right _ (head ▸ present)

private theorem nodup_map_of_injective {β γ : Type} {nodes : List β} {f : β → γ}
    (nd : nodes.Nodup) (injective : Function.Injective f) : (nodes.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact nd.imp (fun ne eq => ne (injective eq))

private theorem binaryVectors_nodup (n : Nat) : (binaryVectors n).Nodup := by
  induction n with
  | zero => simp [binaryVectors]
  | succ n ih =>
    have injective (b : Bool) : Function.Injective (extendBit (n := n) b) :=
      fun _ _ eq => funext (fun i => congrFun eq i.succ)
    rw [binaryVectors]
    refine List.nodup_append.mpr ⟨nodup_map_of_injective ih (injective false), nodup_map_of_injective ih (injective true), ?_⟩
    intro a ha b hb eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    exact Bool.false_ne_true (congrFun eq 0)

/-- Two bijective binary coordinate maps on the same type have the
same number of coordinates. -/
theorem binary_dimension_unique {β : Type} {m n : Nat} {readM : β → Vector (Fin m)} {readN : β → Vector (Fin n)}
    (injM : Function.Injective readM) (ontoM : Function.Surjective readM)
    (injN : Function.Injective readN) (ontoN : Function.Surjective readN) : m = n := by
  let decode (a : Vector (Fin m)) := (ontoM a).choose
  let convert (a : Vector (Fin m)) := readN (decode a)
  have roundtrip (a : Vector (Fin m)) : readM (decode a) = a := (ontoM a).choose_spec
  have injective : Function.Injective convert := by
    intro a b same
    have eq := congrArg readM (injN same)
    rw [roundtrip, roundtrip] at eq
    exact eq
  have surjective : Function.Surjective convert := by
    intro b
    obtain ⟨h, rfl⟩ := ontoN b
    exact ⟨readM h, congrArg readN (injM (roundtrip _))⟩
  have perm : ((binaryVectors m).map convert).Perm (binaryVectors n) := by
    apply (List.perm_ext_iff_of_nodup (nodup_map_of_injective (binaryVectors_nodup m) injective) (binaryVectors_nodup n)).mpr
    intro b
    constructor
    · intro _
      exact binaryVectors_complete n b
    · intro _
      obtain ⟨a,rfl⟩ := surjective b
      exact List.mem_map_of_mem (binaryVectors_complete m a)
  have length := perm.length_eq
  rw [List.length_map, binaryVectors_length, binaryVectors_length] at length
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp length

omit [DecidableEq α] in
/-- The number of coordinates in a binary homology basis is unique. -/
theorem HasHomologyRank.unique {d : Complex α} {m n : Nat}
    (left : HasHomologyRank d m) (right : HasHomologyRank d n) : m = n := by
  obtain ⟨_, ⟨injM, ontoM⟩, _⟩ := left
  obtain ⟨_, ⟨injN, ontoN⟩, _⟩ := right
  exact binary_dimension_unique injM ontoM injN ontoN

theorem Entry.homologyRank_of_reduced (e : Entry d) {rank : Nat} (reduced : HasHomologyRank e.reduced rank) :
    HasHomologyRank d rank := by
  obtain ⟨read, ⟨injective, surjective⟩, linear⟩ := reduced
  refine ⟨fun h => read (e.fromHomology h), ⟨?_, ?_⟩, ?_⟩
  · intro h k eq
    have same := congrArg e.onHomology (injective eq)
    simpa only [e.onHomology_fromHomology] using same
  · intro v
    obtain ⟨h, rfl⟩ := surjective v
    exact ⟨e.onHomology h, congrArg read (e.fromHomology_onHomology h)⟩
  · intro a b
    change read (e.fromHomology (d.addClasses a b)) = add (read (e.fromHomology a)) (read (e.fromHomology b))
    rw [e.fromHomology_add, linear]

omit [DecidableEq α] in
theorem homologyRank_of_zero (d : Complex α) (nodes : List α) (nd : nodes.Nodup) (complete : ∀ a, a ∈ nodes)
    (vanishes : ∀ v, d.d v = zero) : HasHomologyRank d nodes.length := by
  let read : d.Homology → Vector (Fin nodes.length) :=
    Quotient.lift (fun z i => z.val (nodes.get i)) (by
      rintro u v ⟨w, boundary⟩
      rw [vanishes] at boundary
      funext i
      have same := congrFun boundary (nodes.get i)
      change false = (u.val (nodes.get i) ^^ v.val (nodes.get i)) at same
      cases hu : u.val (nodes.get i) <;> cases hv : v.val (nodes.get i) <;> simp_all)
  have getInj : Function.Injective nodes.get := fun i j eq =>
    Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt eq)
  have onList (a : α) : ∃ i : Fin nodes.length, nodes.get i = a := by
    obtain ⟨i, valid, same⟩ := List.mem_iff_getElem.mp (complete a)
    exact ⟨⟨i,valid⟩,same⟩
  refine ⟨read, ⟨?_, ?_⟩, ?_⟩
  · intro h k
    refine Quotient.inductionOn₂ h k (fun u v same => ?_)
    apply congrArg (Quotient.mk d.homologySetoid)
    apply Subtype.ext
    funext a
    obtain ⟨i,rfl⟩ := onList a
    exact congrFun same i
  · intro v
    let representative (a : α) := v ((onList a).choose)
    refine ⟨Quotient.mk _ ⟨representative, vanishes representative⟩, ?_⟩
    funext i
    change representative (nodes.get i) = v i
    exact congrArg v (getInj ((onList (nodes.get i)).choose_spec))
  · intro h k
    exact Quotient.inductionOn₂ h k (fun _ _ => rfl)

/-- Count the initial minimum-increase cancellations at the indicated
step, stopping as soon as the minimum increases. -/
def countLeadingPivots (fuel : Nat) {β : Type} [DecidableEq β]
    (nodes : List β) (d : Complex β) (grade : β → Int) (step : Int) : Nat :=
  match fuel with
  | 0 => 0
  | k+1 =>
    match minimumEntry nodes d grade with
    | none => 0
    | some e =>
      if grade e.target - grade e.source = step then
        countLeadingPivots k (e.remaining nodes) e.reduced (fun a => grade a.val) step + 1
      else 0
termination_by structural fuel

/-- The homology of the leading component has two fewer basis vectors
for every cancellation at its step. The pivot search uses the total
differential. -/
theorem leadingHomologyRank (fuel : Nat) :
    ∀ {β : Type} [DecidableEq β] (nodes : List β) (_ : nodes.Nodup) (_ : ∀ a, a ∈ nodes)
      (_ : nodes.length ≤ fuel) (leading total : Complex β) (grade degree : β → Int) (step : Int),
      IsLeadingComponent grade step leading total → RaisesFiltration grade step total →
      RaisesDegree degree total →
      HasHomologyRank leading (nodes.length - 2 * countLeadingPivots fuel nodes total grade step) := by
  induction fuel with
  | zero =>
    intro β _ nodes nd complete fits leading total grade degree step component raises adjacent
    have empty : nodes = [] := List.length_eq_zero_iff.mp (by omega)
    rw [empty, countLeadingPivots]
    exact homologyRank_of_zero leading [] (by simp) (by rwa [← empty])
      (fun _ => funext (fun t => (List.not_mem_nil (empty ▸ complete t)).elim))
  | succ k ih =>
    intro β _ nodes nd complete fits leading total grade degree step component raises adjacent
    cases first : minimumEntry nodes total grade with
    | none =>
      have vanishes := minimumEntry_none nd complete degree adjacent first
      have leadingZero := component.zero_of_larger_increase nodes nd complete
        (by omega : step < step+1) (fun {q v} _ t _ => congrFun (vanishes v) t)
      simpa [countLeadingPivots, first] using homologyRank_of_zero leading nodes nd complete leadingZero
    | some e =>
      by_cases gap : grade e.target - grade e.source = step
      · let e₀ := e.inLeading component gap
        let rest := e.remaining nodes
        have ndRest : rest.Nodup := e.remaining_nodup nodes nd
        have completeRest (a : e.Surviving) : a ∈ rest := (e.mem_remaining nodes a).mpr (complete a.val)
        have size := e.remaining_length nodes nd (complete e.source) (complete e.target)
        change rest.length + 2 = nodes.length at size
        have next := ih rest ndRest completeRest (by omega) e₀.reduced e.reduced
          (fun a => grade a.val) (fun a => degree a.val) step
          (e.reduced_isLeadingComponent component gap raises)
          (e.reduced_raises_filtration (Int.le_of_eq gap) raises)
          (e.reduced_raises_degree (degree_nonzero adjacent e.nonzero) adjacent)
        have remainingRank := e₀.homologyRank_of_reduced next
        simp only [countLeadingPivots, first, ite_eq_left gap]
        change HasHomologyRank leading (nodes.length - 2 * (countLeadingPivots k rest e.reduced (fun a => grade a.val) step + 1))
        have eq : nodes.length - 2 * (countLeadingPivots k rest e.reduced (fun a => grade a.val) step + 1) =
            rest.length - 2 * countLeadingPivots k rest e.reduced (fun a => grade a.val) step := by omega
        exact eq ▸ remainingRank
      · have minimum := gap_nonzero raises e.nonzero
        have strict : step < grade e.target - grade e.source := by omega
        have later : RaisesFiltration grade (grade e.target - grade e.source) total :=
          differential_raises_from_columns nodes nd complete
          (fun _ _ nz => minimumEntry_bound complete first degree adjacent nz)
        have leadingZero := component.zero_of_larger_increase nodes nd complete strict later
        simpa [countLeadingPivots, first, gap] using homologyRank_of_zero leading nodes nd complete leadingZero

/-- On five coordinates there can be at most two pivots. If the first
has the indicated increase, the second decides whether the leading
component has one or two cancellations. -/
theorem countLeadingPivots_of_five {nodes : List α} (nd : nodes.Nodup) (complete : ∀ a, a ∈ nodes)
    (size : nodes.length = 5) {e : Entry d} {f : Entry e.reduced}
    (first : minimumEntry nodes d grade = some e)
    (second : minimumEntry (e.remaining nodes) e.reduced (fun a => grade a.val) = some f)
    (gap : grade e.target - grade e.source = step) :
    countLeadingPivots 5 nodes d grade step =
      if grade f.target.val - grade f.source.val = step then 2 else 1 := by
  let rest := e.remaining nodes
  let last := f.remaining rest
  have restNd : rest.Nodup := e.remaining_nodup nodes nd
  have restComplete (s : e.Surviving) : s ∈ rest := (e.mem_remaining nodes s).mpr (complete s.val)
  have restSize := e.remaining_length nodes nd (complete e.source) (complete e.target)
  have lastNd : last.Nodup := f.remaining_nodup rest restNd
  have lastComplete (s : f.Surviving) : s ∈ last := (f.mem_remaining rest s).mpr (restComplete s.val)
  have lastSize := f.remaining_length rest restNd (restComplete f.source) (restComplete f.target)
  change rest.length + 2 = nodes.length at restSize
  change last.length + 2 = rest.length at lastSize
  have noThird := minimumEntry_none_of_short last lastNd lastComplete (by omega) f.reduced (fun a => grade a.val.val)
  change minimumEntry (f.remaining (e.remaining nodes)) f.reduced (fun a => grade a.val.val) = none at noThird
  by_cases next : grade f.target.val - grade f.source.val = step
  · simp [countLeadingPivots, first, second, noThird, gap, next]
  · simp [countLeadingPivots, first, second, gap, next]

end Jones.Khovanov.Pivot
