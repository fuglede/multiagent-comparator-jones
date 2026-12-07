import Proofs.KhovanovConcreteCube
import Proofs.MinimalBraid
import Proofs.KhovanovEuler
import Proofs.JonesCoefficientSupport
import Proofs.ClosurePermutation
import Proofs.KhovanovConcreteCube
import Proofs.MinimalBraid
import Proofs.SmoothingOrientation

/-!
# Extreme Euler coefficients under two-sided adequacy

The hypotheses are expressed as local loop-count statements on the braid
resolution cube. The resulting coefficient separation takes place in the
reduced quantum grading and transfers to Jones via the normalization theorem.
-/

namespace Jones.Khovanov.Adequacy

/-- An edge directed away from the constant state with bit `base`. -/
inductive FlipFrom (base : Bool) : List Bool → List Bool → Prop where
  | here (tail : List Bool) : FlipFrom base (base :: tail) ((!base) :: tail)
  | there (head : Bool) {xs ys} (edge : FlipFrom base xs ys) :
      FlipFrom base (head :: xs) (head :: ys)

private def distance (base : Bool) (bits : List Bool) : Nat :=
  bits.countP (· != base)

private theorem distance_eq_zero (base : Bool) (bits : List Bool) :
    distance base bits = 0 ↔ bits = List.replicate bits.length base := by
  induction bits with
  | nil => simp [distance]
  | cons head tail ih =>
    cases base <;> cases head <;>
      simp [distance, List.replicate_succ] at ih ⊢ <;> omega

/-- Changing one resolution can add at most one free circle. -/
def SaddleBound (n : Nat) (loops : List Bool → Nat) : Prop :=
  ∀ base xs ys, xs.length = n → FlipFrom base xs ys → loops ys ≤ loops xs + 1

/-- All neighbors of the constant state have fewer free circles. -/
def AdequateAt (n : Nat) (loops : List Bool → Nat) (base : Bool) : Prop :=
  ∀ ys, FlipFrom base (List.replicate n base) ys →
    loops ys < loops (List.replicate n base)

/-- Along a path from an adequate state, the first flip loses a circle and
every other flip adds at most one. -/
private theorem circle_deficit (base : Bool) (bits : List Bool) (loops : List Bool → Nat)
    (edge : SaddleBound bits.length loops) (adequate : AdequateAt bits.length loops base)
    (nonconstant : bits ≠ List.replicate bits.length base) :
    loops bits + 2 ≤ loops (List.replicate bits.length base) + distance base bits := by
  induction bits generalizing loops with
  | nil => exact (nonconstant rfl).elim
  | cons head tail ih =>
    let const := List.replicate tail.length base
    have hEdge : SaddleBound tail.length (fun xs => loops (base :: xs)) := by
      intro dir xs ys hlen step
      exact edge dir _ _ (by simp [hlen]) (.there base step)
    have hAdequate : AdequateAt tail.length (fun xs => loops (base :: xs)) base := by
      intro ys step
      exact adequate _ (.there base step)
    have hConst : List.replicate (head :: tail).length base = base :: const := rfl
    by_cases h : head = base
    · subst head
      have htail : tail ≠ const := by
        intro ht
        exact nonconstant (by rw [hConst, ht])
      have hbound := ih _ hEdge hAdequate htail
      simpa [distance, List.replicate_succ] using hbound
    · have hnot : head = !base := by cases head <;> cases base <;> simp_all
      subst head
      have hd : distance base ((!base) :: tail) = distance base tail + 1 := by
        cases base <;> simp [distance]
      by_cases ht : tail = const
      · have first : FlipFrom base (List.replicate ((!base) :: tail).length base) ((!base) :: tail) := by
          rw [hConst, ht]
          exact .here _
        have hf := adequate _ first
        have hdist : distance base tail = 0 := (distance_eq_zero base tail).2 ht
        rw [hd, hdist]
        omega
      · have hbound := ih _ hEdge hAdequate ht
        have hg := edge base (base :: tail) ((!base) :: tail) rfl (.here tail)
        rw [hConst, hd]
        change loops (base :: tail) + 2 ≤ loops (base :: const) + distance base tail at hbound
        omega

/-- All Boolean smoothing choices of the given length. -/
def choices : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (choices n).flatMap fun ys => [false :: ys, true :: ys]

/-- The smoothing row associated with a crossing and a cube bit. -/
def smoothingRow (bit : Bool) (c : Crossing n) : Fin n × Routing :=
  let routing := match c.sign with
    | .positive => if bit then Routing.capCup else Routing.vertical
    | .negative => if bit then Routing.vertical else Routing.capCup
  (c.index,routing)

private def resolve : BraidWord n → List Bool → ResolvedRows n
  | c :: word, bit :: bits => smoothingRow bit c :: resolve word bits
  | _, _ => []

private theorem resolve_constant (w : BraidWord n) (base : Bool) :
    resolve w (List.replicate w.length base) = w.map (smoothingRow base) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.length_cons, List.replicate_succ, resolve, List.map_cons, ih]

private theorem split_flipped_resolution (base : Bool) (w : BraidWord n) {bits : List Bool}
    (edge : FlipFrom base (List.replicate w.length base) bits) :
    ∃ (front back : BraidWord n) (c : Crossing n), w = front ++ c :: back ∧
      resolve w bits = front.map (smoothingRow base) ++ smoothingRow (!base) c :: back.map (smoothingRow base) := by
  induction w generalizing bits with
  | nil => cases edge
  | cons a w ih =>
    rw [List.length_cons, List.replicate_succ] at edge
    cases edge with
    | here _ =>
      exact ⟨[],w,a,rfl,by simp [resolve, resolve_constant]⟩
    | there _ edge =>
      obtain ⟨front,back,c,rfl,eq⟩ := ih edge
      exact ⟨a :: front,back,c,rfl,by simp only [resolve, List.map_cons, List.cons_append, eq]⟩

private def height (bits : List Bool) : Nat := distance false bits

private theorem distance_true (bits : List Bool) : distance true bits + height bits = bits.length := by
  induction bits with
  | nil => rfl
  | cons head tail ih =>
    cases head <;> simp [distance, height] at ih ⊢ <;> omega

theorem choices_length {n : Nat} {bits : List Bool} (h : bits ∈ choices n) :
    bits.length = n := by
  induction n generalizing bits with
  | zero => simpa [choices] using congrArg List.length (by simpa [choices] using h : bits = [])
  | succ n ih =>
    rw [choices, List.mem_flatMap] at h
    obtain ⟨tail, ht, hbits⟩ := h
    simp at hbits
    rcases hbits with rfl | rfl <;> simp [ih ht]

private theorem cubeStates_eq (word : BraidWord n) :
    cubeStates word = (choices word.length).map fun bits => (resolve word bits, height bits) := by
  induction word with
  | nil => rfl
  | cons c word ih =>
    simp only [cubeStates, List.length_cons, choices, ih, List.flatMap_map, List.map_flatMap]
    apply congrArg ((choices word.length).flatMap)
    funext bits
    cases c with
    | mk index sign => cases sign <;> simp [resolve, smoothingRow, height, distance]

theorem sum_map_flatMap (xs : List α) (f : α → List β) (g : β → Int) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, List.sum_append]

/-- At each corner of the cube the constant state appears once. -/
private theorem sum_choices_eq_corner (n : Nat) (base : Bool) (f : List Bool → Int)
    (h : ∀ bits ∈ choices n, bits ≠ List.replicate n base → f bits = 0) :
    ((choices n).map f).sum = f (List.replicate n base) := by
  induction n generalizing f with
  | zero => simp [choices]
  | succ n ih =>
    rw [choices, sum_map_flatMap]
    have hex (b : Bool) {tail : List Bool} (ht : tail ∈ choices n) :
        b :: tail ∈ choices (n + 1) := by
      apply List.mem_flatMap.mpr
      refine ⟨tail, ht, ?_⟩
      cases b <;> simp
    have rewritePair :
        ((choices n).map fun tail => ([false :: tail, true :: tail].map f).sum) =
          (choices n).map (fun tail => f (base :: tail)) := by
      apply List.map_congr_left
      intro tail ht
      cases base
      · have hz := h _ (hex true ht) (by simp [List.replicate_succ])
        simp [hz]
      · have hz := h _ (hex false ht) (by simp [List.replicate_succ])
        simp [hz]
    rw [rewritePair, ih (fun tail => f (base :: tail))]
    · rfl
    · intro tail ht hne
      exact h _ (hex base ht) (by simpa [List.replicate_succ])

/-- Free circle count of the state with the given zero/one choices. -/
def freeCircles (b : Braid) (bits : List Bool) : Nat :=
  componentCount (resolve b.word bits) - 1

private theorem resolve_ofFn (word : BraidWord n) (bits : Fin word.length → Bool) :
    resolve word (List.ofFn bits) = ConcreteCube.rows word bits := by
  induction word with
  | nil => rfl
  | cons c word ih =>
    have tail := ih (fun i => bits i.succ)
    simp only [List.ofFn_succ, resolve, ConcreteCube.rows, ConcreteCube.orientedRows, List.map_cons]
    change _ :: resolve word (List.ofFn fun i => bits i.succ) = _ :: ConcreteCube.rows word _
    rw [tail]
    cases hs : c.sign <;> cases hb : bits 0 <;>
      simp [ConcreteCube.atCrossing, SmoothingOrientation.toRouting, smoothingRow, hs, hb]

theorem freeCircles_ofFn (b : Braid) (bits : Fin b.word.length → Bool) :
    freeCircles b (List.ofFn bits) = componentCount (ConcreteCube.rows b.word bits) - 1 := by
  rw [freeCircles, resolve_ofFn]

def HasSaddleBound (b : Braid) : Prop := SaddleBound b.word.length (freeCircles b)

private def orientedRows :
    BraidWord n → List Bool → List (SmoothingOrientation.SmoothRow n)
  | c :: word, bit :: bits =>
    (c.index, match c.sign with
      | .positive => bit
      | .negative => !bit) :: orientedRows word bits
  | _, _ => []

private theorem orientedRows_toRouting (word : BraidWord n) (bits : List Bool) :
    (orientedRows word bits).map SmoothingOrientation.toRouting = resolve word bits := by
  induction word generalizing bits with
  | nil => rfl
  | cons c word ih =>
    cases bits with
    | nil => rfl
    | cons bit bits =>
      have tail := ih bits
      cases c with
      | mk index sign =>
        cases sign <;> cases bit <;>
          simp [orientedRows, SmoothingOrientation.toRouting,
            resolve, smoothingRow, tail]

private theorem orientedRows_flip {base : Bool} {xs ys : List Bool} (flip : FlipFrom base xs ys)
    (word : BraidWord n) (length : xs.length = word.length) :
    ∃ (r : Nat) (i : Fin n) (p : Bool), (orientedRows word xs)[r]? = some (i, p) ∧
      orientedRows word ys = (orientedRows word xs).set r (i, !p) := by
  induction flip generalizing word with
  | here tail =>
    cases word with
    | nil => simp at length
    | cons c word =>
      cases c with
      | mk i sign =>
        cases sign <;> cases base
        · exact ⟨0, i, false, rfl, rfl⟩
        · exact ⟨0, i, true, rfl, rfl⟩
        · exact ⟨0, i, true, rfl, rfl⟩
        · exact ⟨0, i, false, rfl, rfl⟩
  | there head edge ih =>
    cases word with
    | nil => simp at length
    | cons c word =>
      have len : _ := Nat.succ.inj length
      obtain ⟨r,i,p,hr,he⟩ := ih word len
      refine ⟨r + 1, i, p, ?_, ?_⟩
      · simpa only [orientedRows, List.getElem?_cons_succ] using hr
      · simp only [orientedRows, List.set_cons_succ, he]

/-- Every cube edge on a braid resolution changes the number of circles by
exactly one. Both signs use the same local vertical-to-cap-and-cup exchange. -/
private theorem resolution_circles_change_by_one (b : Braid) (base : Bool) (xs ys : List Bool)
    (length : xs.length = b.word.length) (edge : FlipFrom base xs ys) :
    componentCount (resolve b.word xs) + 1 = componentCount (resolve b.word ys) ∨
      componentCount (resolve b.word ys) + 1 = componentCount (resolve b.word xs) := by
  obtain ⟨r,i,p,hr,he⟩ := orientedRows_flip edge b.word length
  rw [← orientedRows_toRouting, ← orientedRows_toRouting, he]
  cases p
  · exact SmoothingOrientation.componentCount_switch _ hr
  · let rs := orientedRows b.word xs
    change rs[r]? = some (i, true) at hr
    obtain ⟨hlt, hs⟩ := List.getElem?_eq_some_iff.mp hr
    have hr' : (rs.set r (i,false))[r]? = some (i,false) := List.getElem?_set_self hlt
    have h := SmoothingOrientation.componentCount_switch _ hr'
    change componentCount ((rs.set r (i,false)).map SmoothingOrientation.toRouting) + 1 =
        componentCount (((rs.set r (i,false)).set r (i,true)).map SmoothingOrientation.toRouting) ∨
      componentCount (((rs.set r (i,false)).set r (i,true)).map SmoothingOrientation.toRouting) + 1 =
        componentCount ((rs.set r (i,false)).map SmoothingOrientation.toRouting) at h
    have restore : (rs.set r (i,false)).set r (i,true) = rs := by
      rw [List.set_set, ← hs, List.set_getElem_self hlt]
    rw [restore] at h
    exact h.symm

/-- Along an edge of the reduced cube, the number of unmarked circles
changes by exactly one. -/
theorem freeCircles_switch_exact (b : Braid) (base : Bool) {xs ys : List Bool}
    (length : xs.length = b.word.length) (edge : FlipFrom base xs ys) :
    freeCircles b ys + 1 = freeCircles b xs ∨ freeCircles b xs + 1 = freeCircles b ys := by
  have countPos (bits : List Bool) : 0 < componentCount (resolve b.word bits) := by
    obtain ⟨block, member, _, _⟩ :=
      ResolutionComponents.marked_vertex_unique_block (resolve b.word bits)
    rw [← ResolutionComponents.closedComponents_length]
    exact List.length_pos_of_mem member
  have px := countPos xs
  have py := countPos ys
  have h := resolution_circles_change_by_one b base xs ys length edge
  unfold freeCircles
  omega

/-- All braids satisfy the saddle bound in the adequacy theorem. -/
theorem hasSaddleBound (b : Braid) : HasSaddleBound b := by
  intro base xs ys length edge
  have h := freeCircles_switch_exact b base length edge
  omega

def IsAdequateAt (b : Braid) (base : Bool) : Prop :=
  AdequateAt b.word.length (freeCircles b) base

/-- To certify adequacy at a constant state, check the circle count
after switching the smoothing at an arbitrary crossing. -/
theorem isAdequateAt_of_smoothing_counts (b : Braid) (base : Bool)
    (losesCircle : ∀ (front back : BraidWord b.gaps) (c : Crossing b.gaps),
      b.word = front ++ c :: back →
      componentCount (front.map (smoothingRow base) ++ smoothingRow (!base) c :: back.map (smoothingRow base)) <
        componentCount (b.word.map (smoothingRow base))) : IsAdequateAt b base := by
  intro bits edge
  obtain ⟨front,back,c,eq,smoothing⟩ := split_flipped_resolution base b.word edge
  have smaller := losesCircle front back c eq
  have positive : 0 < componentCount (resolve b.word bits) := by
    obtain ⟨block,member,_,_⟩ := ResolutionComponents.marked_vertex_unique_block (resolve b.word bits)
    rw [← ResolutionComponents.closedComponents_length]
    exact List.length_pos_of_mem member
  unfold freeCircles
  rw [resolve_constant, smoothing]
  rw [smoothing] at positive
  omega

theorem ofFn_const_eq_replicate (len : Nat) (base : Bool) :
    List.ofFn (fun _ : Fin len => base) = List.replicate len base := by
  induction len with
  | zero => rfl
  | succ len ih => simp [List.ofFn_succ, List.replicate_succ, ih]

theorem freeCircles_const_code (b : Braid) (base : Bool) :
    freeCircles b (List.replicate b.word.length base) =
      componentCount (ConcreteCube.rows b.word (fun _ => base)) - 1 := by
  rw [← ofFn_const_eq_replicate, freeCircles_ofFn]

private theorem flip_const_ofFn (base : Bool) {len : Nat} (i : Fin len) :
    FlipFrom base (List.replicate len base) (List.ofFn fun j : Fin len => if j = i then !base else base) := by
  induction len with
  | zero => exact Fin.elim0 i
  | succ len ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [List.ofFn_succ, List.replicate_succ, Fin.succ_ne_zero, ofFn_const_eq_replicate] using
        (FlipFrom.here (base := base) (List.replicate len base))
    · have distinct : (0 : Fin (len+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simpa [List.ofFn_succ, List.replicate_succ, distinct] using FlipFrom.there base (ih j)

/-- Adequacy gives a component drop for every one-bit change from
the corresponding constant concrete cube code. -/
theorem concrete_corner_switch_lt (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (i : Fin b.word.length) :
    componentCount (ConcreteCube.rows b.word (fun j => if j = i then !base else base)) <
      componentCount (ConcreteCube.rows b.word (fun _ => base)) := by
  have lt := adequate _ (flip_const_ofFn base i)
  have constant := (ofFn_const_eq_replicate b.word.length base).symm
  rw [constant, freeCircles_ofFn, freeCircles_ofFn] at lt
  omega

theorem labelCoefficient_outside (m : Nat) (d : Int)
    (h : d < -(m : Int) ∨ (m : Int) < d) : labelCoefficient m d = 0 := by
  induction m generalizing d with
  | zero =>
    have hne : d ≠ 0 := by omega
    simp [labelCoefficient, oneCoefficient, hne]
  | succ m ih =>
    rw [labelCoefficient, ih (d - 1) (by omega), ih (d + 1) (by omega)]
    rfl

theorem labelCoefficient_endpoints (m : Nat) :
    labelCoefficient m (-(m : Int)) = 1 ∧ labelCoefficient m (m : Int) = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    constructor
    · rw [labelCoefficient, labelCoefficient_outside m (_ - 1) (by omega),
        show -((m + 1 : Nat) : Int) + 1 = -(m : Int) by omega, ih.1]
      rfl
    · rw [labelCoefficient, labelCoefficient_outside m (_ + 1) (by omega),
        show ((m + 1 : Nat) : Int) - 1 = (m : Int) by omega, ih.2]
      rfl

theorem labelCoefficient_second_endpoints (m : Nat) :
    labelCoefficient m (-(m : Int) + 2) = m ∧ labelCoefficient m ((m : Int) - 2) = m := by
  induction m with
  | zero => decide
  | succ m ih =>
    constructor
    · rw [labelCoefficient,
        show -((m + 1 : Nat) : Int) + 2 - 1 = -(m : Int) by omega,
        show -((m + 1 : Nat) : Int) + 2 + 1 = -(m : Int) + 2 by omega,
        (labelCoefficient_endpoints _).1, ih.1]
      omega
    · rw [labelCoefficient,
        show ((m + 1 : Nat) : Int) - 2 - 1 = (m : Int) - 2 by omega,
        show ((m + 1 : Nat) : Int) - 2 + 1 = (m : Int) by omega,
        ih.2, (labelCoefficient_endpoints _).2]
      omega

private theorem height_corner_false (n : Nat) : height (List.replicate n false) = 0 :=
  (distance_eq_zero false _).2 (by simp)

private theorem height_corner_true (n : Nat) : height (List.replicate n true) = n := by
  have hd : distance true (List.replicate n true) = 0 :=
    (distance_eq_zero true _).2 (by simp)
  have he := distance_true (List.replicate n true)
  simpa [hd] using he

/-- The quantum lower endpoint from the all-zero resolution. -/
def lowerDegree (b : Braid) : Int :=
  quantumShift b.word 0 - freeCircles b (List.replicate b.word.length false)

/-- The quantum upper endpoint from the all-one resolution. -/
def upperDegree (b : Braid) : Int :=
  quantumShift b.word b.word.length + freeCircles b (List.replicate b.word.length true)

private theorem shift_eq (word : BraidWord n) (r : Nat) :
    quantumShift word r = quantumShift word 0 + r := by
  unfold quantumShift homologicalDegree
  omega

/-- At an adequate all-zero corner, every other resolution has lowest
label degree at least two above the corner's lowest quantum degree. -/
theorem cubeState_lower_of_adequate (b : Braid) (adequate : IsAdequateAt b false)
    {rs : ResolvedRows b.gaps} {r : Nat} (state : (rs,r) ∈ cubeStates b.word) :
    let low := quantumShift b.word r - ((componentCount rs - 1 : Nat) : Int)
    lowerDegree b ≤ low ∧ (r ≠ 0 → lowerDegree b + 2 ≤ low) := by
  rw [cubeStates_eq] at state
  obtain ⟨bits, mem, eq⟩ := List.mem_map.mp state
  cases eq
  have length := choices_length mem
  by_cases corner : bits = List.replicate b.word.length false
  · rw [corner, height_corner_false]
    exact ⟨Int.le_refl _, fun nonzero => (nonzero rfl).elim⟩
  have deficit := circle_deficit false bits (freeCircles b)
    (by rw [length]; exact hasSaddleBound b) (by rw [length]; exact adequate)
    (by simpa only [length] using corner)
  rw [length] at deficit
  change freeCircles b bits + 2 ≤ _ + height bits at deficit
  change lowerDegree b ≤ quantumShift b.word (height bits) - freeCircles b bits ∧
    (height bits ≠ 0 → lowerDegree b + 2 ≤ quantumShift b.word (height bits) - freeCircles b bits)
  rw [shift_eq b.word (height bits)]
  unfold lowerDegree
  constructor <;> omega

/-- At an adequate all-one corner, every other resolution has highest
label degree at least two below the corner's highest quantum degree. -/
theorem cubeState_upper_of_adequate (b : Braid) (adequate : IsAdequateAt b true)
    {rs : ResolvedRows b.gaps} {r : Nat} (state : (rs,r) ∈ cubeStates b.word) :
    let high := quantumShift b.word r + ((componentCount rs - 1 : Nat) : Int)
    high ≤ upperDegree b ∧ (r ≠ b.word.length → high + 2 ≤ upperDegree b) := by
  rw [cubeStates_eq] at state
  obtain ⟨bits, mem, eq⟩ := List.mem_map.mp state
  cases eq
  have length := choices_length mem
  by_cases corner : bits = List.replicate b.word.length true
  · rw [corner, height_corner_true]
    exact ⟨Int.le_refl _, fun nonmaximal => (nonmaximal rfl).elim⟩
  have deficit := circle_deficit true bits (freeCircles b)
    (by rw [length]; exact hasSaddleBound b) (by rw [length]; exact adequate)
    (by simpa only [length] using corner)
  rw [length] at deficit
  have dist := distance_true bits
  change quantumShift b.word (height bits) + freeCircles b bits ≤ upperDegree b ∧
    (height bits ≠ b.word.length → quantumShift b.word (height bits) + freeCircles b bits + 2 ≤ upperDegree b)
  unfold upperDegree
  rw [shift_eq b.word (height bits), shift_eq b.word b.word.length]
  constructor <;> omega

private theorem expand_euler (b : Braid) (j : Int) :
    reducedChainEulerCoefficient b j = ((choices b.word.length).map fun bits =>
      paritySign (homologicalDegree b.word (height bits)) *
        labelCoefficient (freeCircles b bits) (j - quantumShift b.word (height bits))).sum := by
  unfold reducedChainEulerCoefficient
  rw [cubeStates_eq, List.map_map]
  rfl

def codeOfChoice {m : Nat} (choice : {bits // bits ∈ choices m}) (i : Fin m) : Bool :=
  choice.val[i.val]'(by rw [choices_length choice.property]; exact i.isLt)

@[simp] theorem ofFn_codeOfChoice {m : Nat} (choice : {bits // bits ∈ choices m}) :
    List.ofFn (codeOfChoice choice) = choice.val := by
  apply List.ext_getElem (by simp [choices_length choice.property])
  intro i hi hj
  simp [codeOfChoice]

def cubeEulerTerm (word : BraidWord n) (q : Int) (bits : Fin word.length → Bool) : Int :=
  paritySign (homologicalDegree word (ConcreteCube.codeHeight bits)) *
    labelCoefficient (componentCount (ConcreteCube.rows word bits) - 1)
      (q - quantumShift word (ConcreteCube.codeHeight bits))

/-- The Euler sum over list choices, with each choice read by its
concrete cube code. -/
theorem reducedEuler_sum_codes (b : Braid) (q : Int) :
    reducedChainEulerCoefficient b q = ((choices b.word.length).attach.map
      (fun c => cubeEulerTerm b.word q (codeOfChoice c))).sum := by
  rw [expand_euler]
  have attach := List.attach_map_val (l := choices b.word.length)
    (f := fun bits => paritySign (homologicalDegree b.word (height bits)) *
      labelCoefficient (freeCircles b bits) (q - quantumShift b.word (height bits)))
  rw [← attach]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  change paritySign (homologicalDegree b.word (height c.val)) *
    labelCoefficient (freeCircles b c.val) (q - quantumShift b.word (height c.val)) = _
  rw [← ofFn_codeOfChoice c, freeCircles_ofFn]
  simp [cubeEulerTerm, height, distance, ConcreteCube.codeHeight]
  rfl

private theorem below_eq_corner (b : Braid) (saddle : HasSaddleBound b)
    (adequate : IsAdequateAt b false) (j : Int) (hj : j ≤ lowerDegree b) :
    reducedChainEulerCoefficient b j =
      paritySign (homologicalDegree b.word 0) *
        labelCoefficient (freeCircles b (List.replicate b.word.length false))
          (j - quantumShift b.word 0) := by
  rw [expand_euler, sum_choices_eq_corner _ false]
  · rw [height_corner_false]
  · intro bits hm hn
    have len := choices_length hm
    have h := circle_deficit false bits (freeCircles b)
      (by rw [len]; exact saddle) (by rw [len]; exact adequate) (by simpa [len] using hn)
    rw [len] at h
    change freeCircles b bits + 2 ≤ _ + height bits at h
    rw [shift_eq, labelCoefficient_outside, Int.mul_zero]
    unfold lowerDegree at hj
    omega

private theorem above_eq_corner (b : Braid) (saddle : HasSaddleBound b)
    (adequate : IsAdequateAt b true) (j : Int) (hj : upperDegree b ≤ j) :
    reducedChainEulerCoefficient b j =
      paritySign (homologicalDegree b.word b.word.length) *
        labelCoefficient (freeCircles b (List.replicate b.word.length true))
          (j - quantumShift b.word b.word.length) := by
  rw [expand_euler, sum_choices_eq_corner _ true]
  · rw [height_corner_true]
  · intro bits hm hn
    have len := choices_length hm
    have h := circle_deficit true bits (freeCircles b)
      (by rw [len]; exact saddle) (by rw [len]; exact adequate) (by simpa [len] using hn)
    rw [len] at h
    have hd := distance_true bits
    rw [shift_eq _ (height bits), labelCoefficient_outside, Int.mul_zero]
    unfold upperDegree at hj
    rw [shift_eq] at hj
    omega

theorem lower_coefficient (b : Braid) (saddle : HasSaddleBound b) (adequate : IsAdequateAt b false) :
    reducedChainEulerCoefficient b (lowerDegree b) =
      paritySign (homologicalDegree b.word 0) := by
  rw [below_eq_corner b saddle adequate _ (Int.le_refl _)]
  unfold lowerDegree
  rw [show quantumShift b.word 0 - freeCircles b (List.replicate b.word.length false) -
        quantumShift b.word 0 = -(freeCircles b (List.replicate b.word.length false) : Int) by omega,
      (labelCoefficient_endpoints _).1, Int.mul_one]

theorem upper_coefficient (b : Braid) (saddle : HasSaddleBound b) (adequate : IsAdequateAt b true) :
    reducedChainEulerCoefficient b (upperDegree b) =
      paritySign (homologicalDegree b.word b.word.length) := by
  rw [above_eq_corner b saddle adequate _ (Int.le_refl _)]
  unfold upperDegree
  rw [show quantumShift b.word b.word.length + freeCircles b (List.replicate b.word.length true) -
        quantumShift b.word b.word.length = (freeCircles b (List.replicate b.word.length true) : Int)
        by omega, (labelCoefficient_endpoints _).2, Int.mul_one]

theorem reducedEuler_zero_outside (b : Braid) (saddle : HasSaddleBound b)
    (zero : IsAdequateAt b false) (one : IsAdequateAt b true) (j : Int)
    (outside : j < lowerDegree b ∨ upperDegree b < j) : reducedChainEulerCoefficient b j = 0 := by
  rcases outside with h | h
  · rw [below_eq_corner b saddle zero j (by omega), labelCoefficient_outside, Int.mul_zero]
    unfold lowerDegree at h
    omega
  · rw [above_eq_corner b saddle one j (by omega), labelCoefficient_outside, Int.mul_zero]
    unfold upperDegree at h
    omega

private theorem paritySign_ne_zero (i : Int) : paritySign i ≠ 0 := by
  unfold paritySign
  split <;> decide

private theorem unit_eq_paritySign_degree (j i : Int) (h : oneCoefficient j = paritySign i) : j = 0 := by
  by_cases hj : j = 0
  · exact hj
  · exact (paritySign_ne_zero i (by simpa [oneCoefficient, hj] using h.symm)).elim

theorem lowerDegree_eq_zero_of_unit (b : Braid) (adequate : IsAdequateAt b false)
    (unit : jonesCoefficient b = oneCoefficient) : lowerDegree b = 0 := by
  have lower := lower_coefficient b (hasSaddleBound b) adequate
  rw [(jonesCoefficient_eq_one_iff b).mp unit] at lower
  exact unit_eq_paritySign_degree _ _ lower

theorem upperDegree_eq_zero_of_unit (b : Braid) (adequate : IsAdequateAt b true)
    (unit : jonesCoefficient b = oneCoefficient) : upperDegree b = 0 := by
  have upper := upper_coefficient b (hasSaddleBound b) adequate
  rw [(jonesCoefficient_eq_one_iff b).mp unit] at upper
  exact unit_eq_paritySign_degree _ _ upper

/-- The two extreme powers of the normalized Jones polynomial in the
statement's `A` variable. -/
theorem jonesCoefficient_nonzero_at_extremes (b : Braid) (saddle : HasSaddleBound b)
    (zero : IsAdequateAt b false) (one : IsAdequateAt b true) :
    jonesCoefficient b (-2 * upperDegree b) ≠ 0 ∧ jonesCoefficient b (-2 * lowerDegree b) ≠ 0 := by
  rw [jonesCoefficient_at_quantumDegree, jonesCoefficient_at_quantumDegree,
    upper_coefficient b saddle one, lower_coefficient b saddle zero]
  exact ⟨Int.mul_ne_zero (paritySign_ne_zero _) (paritySign_ne_zero _),
    Int.mul_ne_zero (paritySign_ne_zero _) (paritySign_ne_zero _)⟩

/-- For a nonempty braid word with writhe zero, adequacy at either
constant state gives a nonzero Jones coefficient away from degree zero. -/
theorem jones_ne_one_of_writhe_zero_of_adequate (b : Braid) (nonempty : 0 < b.word.length)
    (writheZero : writhe b.word = 0) {base : Bool} (adequate : IsAdequateAt b base) :
    jonesCoefficient b ≠ oneCoefficient := by
  have length := length_eq_writhe_add b.word
  rw [writheZero] at length
  intro unit
  cases base
  · have degree : lowerDegree b < 0 := by
      unfold lowerDegree quantumShift homologicalDegree
      omega
    have coeff := congrFun unit (-2 * lowerDegree b)
    rw [jonesCoefficient_at_quantumDegree, lower_coefficient b (hasSaddleBound b) adequate] at coeff
    rw [show oneCoefficient (-2 * lowerDegree b) = 0 by simp [oneCoefficient]; omega] at coeff
    exact Int.mul_ne_zero (paritySign_ne_zero _) (paritySign_ne_zero _) coeff
  · have degree : 0 < upperDegree b := by
      unfold upperDegree quantumShift homologicalDegree
      omega
    have coeff := congrFun unit (-2 * upperDegree b)
    rw [jonesCoefficient_at_quantumDegree, upper_coefficient b (hasSaddleBound b) adequate] at coeff
    rw [show oneCoefficient (-2 * upperDegree b) = 0 by simp [oneCoefficient]; omega] at coeff
    exact Int.mul_ne_zero (paritySign_ne_zero _) (paritySign_ne_zero _) coeff

theorem jonesCoefficient_zero_outside (b : Braid) (saddle : HasSaddleBound b)
    (zero : IsAdequateAt b false) (one : IsAdequateAt b true) (e : Int)
    (outside : e < -2 * upperDegree b ∨ -2 * lowerDegree b < e) :
    jonesCoefficient b e = 0 := by
  by_cases he : e % 2 = 0
  · let j := -(e / 2)
    have hE : e = -2 * j := by omega
    rw [hE, jonesCoefficient_at_quantumDegree, reducedEuler_zero_outside b saddle zero one,
      Int.mul_zero]
    omega
  · exact jonesCoefficient_eq_zero_of_odd b e he

/-- Under the local two-sided adequacy hypotheses, a unit Jones polynomial
forces the braid word to be empty. -/
theorem word_eq_nil_of_jones_unit (b : Braid) (saddle : HasSaddleBound b)
    (zero : IsAdequateAt b false) (one : IsAdequateAt b true)
    (unit : jonesCoefficient b = oneCoefficient) : b.word = [] := by
  have hu := (jonesCoefficient_eq_one_iff b).1 unit
  have hLower := lower_coefficient b saddle zero
  have hUpper := upper_coefficient b saddle one
  rw [hu] at hLower hUpper
  have hlo := unit_eq_paritySign_degree _ _ hLower
  have hhi := unit_eq_paritySign_degree _ _ hUpper
  unfold lowerDegree at hlo
  unfold upperDegree at hhi
  rw [shift_eq] at hhi
  exact List.length_eq_zero_iff.mp (by omega)

private theorem filter_vertex (vs : List Vertex) (v : Vertex)
    (nodup : vs.Nodup) (member : v ∈ vs) : vs.filter (· == v) = [v] := by
  induction vs with
  | nil => simp at member
  | cons u vs ih =>
    obtain ⟨nm, nd⟩ := List.nodup_cons.mp nodup
    by_cases h : u = v
    · subst u
      have empty : vs.filter (· == v) = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx he => nm (eq_of_beq he ▸ hx))
      simp [empty]
    · have ht : v ∈ vs := (List.mem_cons.mp member).resolve_left (Ne.symm h)
      simp [h, ih nd ht]

private theorem join_self (vs : List Vertex) (v : Vertex)
    (nodup : vs.Nodup) (member : v ∈ vs) :
    joinComponents (vs.map fun u => [u]) (v, v) =
      (v :: vs.filter (· != v)).map (fun u => [u]) := by
  unfold joinComponents
  rw [List.partition_eq_filter_filter]
  have test (u : Vertex) : [u].contains v = (u == v) := by
    simp only [List.contains_cons, List.contains_nil, Bool.or_false]
    exact Bool.beq_comm
  simp only [List.filter_map, Function.comp_def, test, Bool.or_self,
    filter_vertex vs v nodup member, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, bne]

private theorem fold_self_perm (vertices source : List Vertex) (nodup : vertices.Nodup)
    (subset : ∀ v ∈ source, v ∈ vertices) :
    List.Perm
      ((source.map fun v => (v, v)).foldl joinComponents (vertices.map fun v => [v]))
      (vertices.map fun v => [v]) := by
  induction source generalizing vertices with
  | nil => exact List.Perm.refl _
  | cons v source ih =>
    have hv := subset v (by simp)
    rw [List.map_cons, List.foldl_cons, join_self vertices v nodup hv]
    have perm : List.Perm (v :: vertices.filter (· != v)) vertices := by
      simpa only [filter_vertex vertices v nodup hv, List.singleton_append, Function.comp_def,
        bne, Bool.not_eq_true] using List.filter_append_perm (· == v) vertices
    have ns : (v :: vertices.filter (· != v)).Nodup := perm.nodup_iff.mpr nodup
    exact (ih _ ns (fun u hu => perm.mem_iff.mpr (subset u (by simp [hu])))).trans
      (perm.map fun u => [u])

/-- An empty braid word has one closure component per strand. -/
theorem componentCount_nil (n : Nat) : componentCount ([] : List (Fin n × Routing)) = n + 1 := by
  let vertices : List Vertex := (List.range (n + 1)).map fun col => (0, col)
  have nodup : vertices.Nodup := by
    exact List.nodup_range.map (fun col => ((0, col) : Vertex))
      (fun a b ne eq => ne (congrArg Prod.snd eq))
  have p := fold_self_perm vertices vertices nodup (fun _ hm => hm)
  have h := p.length_eq
  simpa [componentCount, vertices, List.map_map, List.range_succ, Function.comp_def] using h

/-- Two-sided adequate knot diagrams in the braid model satisfy unit-Jones detection. -/
theorem isUnknot_of_jones_unit (b : Braid) (knot : IsKnot b) (saddle : HasSaddleBound b)
    (zero : IsAdequateAt b false) (one : IsAdequateAt b true)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  have he := word_eq_nil_of_jones_unit b saddle zero one unit
  rcases b with ⟨gaps, word⟩
  change word = [] at he
  subst word
  change componentCount ([] : List (Fin gaps × Routing)) = 1 at knot
  rw [componentCount_nil] at knot
  have hg : gaps = 0 := by omega
  subst gaps
  exact MarkovEquivalent.refl unknot

/-- The adequacy criterion requires only the knot and the two adequate
corner hypotheses. The saddle bound follows from the smoothing graph. -/
theorem isUnknot_of_jones_unit_of_adequate (b : Braid) (knot : IsKnot b)
    (zero : IsAdequateAt b false) (one : IsAdequateAt b true)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b :=
  isUnknot_of_jones_unit b knot (hasSaddleBound b) zero one unit

private def positiveStabilization : Braid := ⟨1, [⟨0, .positive⟩]⟩

private theorem flip_singleton {base : Bool} {xs ys : List Bool}
    (length : xs.length = 1) (edge : FlipFrom base xs ys) :
    xs = [base] ∧ ys = [!base] := by
  cases edge with
  | here tail =>
    have ht : tail = [] := List.length_eq_zero_iff.mp (by simpa using length)
    simp [ht]
  | there head step => cases step <;> simp at length

example : HasSaddleBound positiveStabilization := by
  intro base xs ys len edge
  obtain ⟨rfl, rfl⟩ := flip_singleton len edge
  cases base <;> decide

example : IsAdequateAt positiveStabilization false := by
  intro ys edge
  have hy := (flip_singleton rfl edge).2
  rw [hy]
  decide

example : IsUnknot positiveStabilization :=
  .symm (.step (.stabilize [] .positive))

example : ¬ IsAdequateAt positiveStabilization true := by
  intro h
  have impossible := h [false] (.here [])
  exact (by decide : ¬ freeCircles positiveStabilization [false] <
    freeCircles positiveStabilization [true]) impossible

example : reducedChainEulerCoefficient positiveStabilization (upperDegree positiveStabilization) =
    0 := by decide

example : jonesCoefficient positiveStabilization = oneCoefficient := by
  apply (jonesCoefficient_eq_one_iff _).2
  funext j
  change ([1 * labelCoefficient 1 (j - 1), -1 * labelCoefficient 0 (j - 2)] : List Int).sum =
    oneCoefficient j
  simp [labelCoefficient]
  rw [show j - 1 - 1 = j - 2 by omega]
  omega

private theorem flip_height {xs ys : List Bool} (edge : FlipFrom false xs ys) :
    height ys = height xs + 1 := by
  induction edge with
  | here tail => simp [height, distance, Nat.add_comm]
  | there first edge ih =>
    cases first <;> simp [height, distance] at ih ⊢ <;> omega

private theorem equality_from_false (bits : List Bool) (f : List Bool → Int)
    (inv : ∀ a b, a.length = bits.length → FlipFrom false a b → f a = f b) :
    f bits = f (List.replicate bits.length false) := by
  induction bits generalizing f with
  | nil => rfl
  | cons x xs ih =>
    have h := ih (fun bits => f (false :: bits)) (by
      intro a b hl step
      exact inv _ _ (by simpa using hl) (.there false step))
    cases x
    · exact h
    · exact (inv (false :: xs) (true :: xs) rfl (.here xs)).symm.trans h

/-- All reduced chain generators in a diagram have one quantum parity.
It is enough to read the parity from the constant zero resolution. -/
def quantumParity (b : Braid) : Int :=
  (quantumShift b.word 0 + freeCircles b (List.replicate b.word.length false)) % 2

theorem every_vertex_quantumParity (b : Braid) (bits : List Bool)
    (length : bits.length = b.word.length) :
    (quantumShift b.word (height bits) + freeCircles b bits) % 2 = quantumParity b := by
  let f (z : List Bool) : Int := (quantumShift b.word (height z) + freeCircles b z) % 2
  have eq := equality_from_false bits f (by
    intro xs ys len edge
    have hh := flip_height edge
    have hc := freeCircles_switch_exact b false (len.trans length) edge
    unfold f
    rw [shift_eq b.word (height xs), shift_eq b.word (height ys), hh]
    omega)
  unfold f at eq
  rw [length, height_corner_false] at eq
  exact eq

theorem every_cubeState_quantumParity (b : Braid) {rs : ResolvedRows b.gaps} {r : Nat}
    (state : (rs,r) ∈ cubeStates b.word) :
    (quantumShift b.word r + ((componentCount rs - 1 : Nat) : Int)) % 2 = quantumParity b := by
  rw [cubeStates_eq] at state
  obtain ⟨bits, mem, eq⟩ := List.mem_map.mp state
  cases eq
  exact every_vertex_quantumParity b bits (choices_length mem)

private theorem labelCoefficient_zero_of_parity (m : Nat) (d : Int)
    (mismatch : d % 2 ≠ (m : Int) % 2) : labelCoefficient m d = 0 := by
  induction m generalizing d with
  | zero =>
    have hz : d ≠ 0 := by omega
    simp [labelCoefficient, oneCoefficient, hz]
  | succ m ih =>
    rw [labelCoefficient, ih (d - 1) (by omega), ih (d + 1) (by omega)]
    rfl

private theorem sum_zero_of_terms {α : Type} (xs : List α) (f : α → Int)
    (zero : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, zero x List.mem_cons_self,
      ih (fun y hy => zero y (List.mem_cons_of_mem _ hy))]
    rfl

theorem chainEulerCoefficient_zero_outside_parity (b : Braid) (j : Int)
    (mismatch : j % 2 ≠ quantumParity b) : reducedChainEulerCoefficient b j = 0 := by
  rw [expand_euler]
  apply sum_zero_of_terms
  intro bits mem
  have hp := every_vertex_quantumParity b bits (choices_length mem)
  rw [labelCoefficient_zero_of_parity, Int.mul_zero]
  omega

/-- The Laurent support uses a single residue class modulo four. -/
theorem jonesCoefficient_zero_outside_residue (b : Braid) (e : Int)
    (mismatch : e % 4 ≠ 2 * quantumParity b) : jonesCoefficient b e = 0 := by
  by_cases even : e % 2 = 0
  · let j := -(e / 2)
    have hE : e = -2 * j := by omega
    have hpar : 0 ≤ quantumParity b ∧ quantumParity b < 2 := by
      unfold quantumParity
      omega
    rw [hE, jonesCoefficient_at_quantumDegree, chainEulerCoefficient_zero_outside_parity, Int.mul_zero]
    omega
  · exact jonesCoefficient_eq_zero_of_odd b e even

private def seifertChoices (word : BraidWord n) : List Bool :=
  word.map fun c => c.sign == .negative

private theorem seifert_is_vertical (word : BraidWord n) :
    resolve word (seifertChoices word) = word.map fun c => (c.index, .vertical) := by
  induction word with
  | nil => rfl
  | cons c word ih =>
    rw [seifertChoices, List.map_cons, resolve]
    change (c.index, _) :: resolve word (seifertChoices word) = _
    rw [ih]
    cases c.sign <;> rfl

private theorem seifert_height (word : BraidWord n) :
    height (seifertChoices word) = negativeCrossings word := by
  induction word with
  | nil => rfl
  | cons c word ih =>
    change height ((c.sign == .negative) :: seifertChoices word) = negativeCrossings (c :: word)
    simp only [height, distance, List.countP_cons] at ih ⊢
    rw [ih]
    cases hc : c.sign <;> simp [negativeCrossings, hc]

/-- At the oriented resolution the homological shift cancels the height and
the free circles are exactly the braid gaps. -/
theorem quantumParity_writhe_gaps (b : Braid) : quantumParity b = (writhe b.word + b.gaps) % 2 := by
  have circ : freeCircles b (seifertChoices b.word) = b.gaps := by
    unfold freeCircles
    rw [seifert_is_vertical, ResolutionComponents.componentCount_all_vertical]
    · omega
    · intro row hm
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
      rfl
  have hp := every_vertex_quantumParity b (seifertChoices b.word) (by simp [seifertChoices])
  rw [circ, seifert_height] at hp
  simpa [quantumShift, homologicalDegree] using hp.symm

private theorem writhe_congr_length (word : BraidWord n) :
    writhe word % 2 = (word.length : Int) % 2 := by
  induction word with
  | nil => rfl
  | cons c word ih =>
    change (c.sign.exponent + writhe word) % 2 = ((word.length + 1 : Nat) : Int) % 2
    cases c.sign <;> simp only [Sign.exponent] <;> omega

theorem quantumParity_knot (b : Braid) (knot : IsKnot b) : quantumParity b = 0 := by
  have h := ClosurePermutation.word_length_parity_of_isKnot b knot
  have hw := writhe_congr_length b.word
  rw [quantumParity_writhe_gaps]
  omega

/-- In the challenge variable `A`, the Jones polynomial of a knot is
supported on powers of `A⁴`. -/
theorem jonesCoefficient_eq_zero_of_not_multiple_of_four (b : Braid) (knot : IsKnot b) (e : Int)
    (divisibility : e % 4 ≠ 0) : jonesCoefficient b e = 0 := by
  apply jonesCoefficient_zero_outside_residue b e
  simpa [quantumParity_knot b knot] using divisibility

open CoefficientSupport in
/-- For a knot, the unit-polynomial condition only checks the multiples of
four in the certified exponent interval. -/
theorem knot_jones_unit_iff_on_interval (b : Braid) (knot : IsKnot b) :
    jonesCoefficient b = oneCoefficient ↔
      ∀ k : Int, (exponentInterval b).1 ≤ 4 * k → 4 * k ≤ (exponentInterval b).2 →
        jonesCoefficient b (4 * k) = oneCoefficient (4 * k) := by
  constructor
  · intro unit k _ _
    rw [unit]
  · intro check
    funext e
    have ⟨hlo, hhi⟩ := exponentInterval_has_zero b
    by_cases inside : (exponentInterval b).1 ≤ e ∧ e ≤ (exponentInterval b).2
    · by_cases multiple : e % 4 = 0
      · have exponent : 4 * (e / 4) = e := by omega
        simpa only [exponent] using check (e / 4) (by omega) (by omega)
      · have nz : e ≠ 0 := by omega
        rw [jonesCoefficient_eq_zero_of_not_multiple_of_four b knot e multiple]
        simp [oneCoefficient, nz]
    · have outside : e < (exponentInterval b).1 ∨ (exponentInterval b).2 < e := by omega
      have nz : e ≠ 0 := by omega
      rw [jonesCoefficient_outside b e outside]
      simp [oneCoefficient, nz]

private def verticalSign (base : Bool) : Sign :=
  if base then .negative else .positive

private theorem resolve_uniform (word : BraidWord n) (base : Bool)
    (uniform : ∀ c ∈ word, c.sign = verticalSign base) :
    resolve word (List.replicate word.length base) = word.map fun c => (c.index, .vertical) := by
  induction word with
  | nil => rfl
  | cons c word ih =>
    have h := uniform c List.mem_cons_self
    have tail := ih (fun d hd => uniform d (List.mem_cons_of_mem _ hd))
    rw [List.length_cons, List.replicate_succ, resolve, tail]
    unfold smoothingRow
    rw [h]
    cases base <;> rfl

private theorem freeCircles_uniform (b : Braid) (base : Bool)
    (uniform : ∀ c ∈ b.word, c.sign = verticalSign base) :
    freeCircles b (List.replicate b.word.length base) = b.gaps := by
  unfold freeCircles
  rw [resolve_uniform b.word base uniform, ResolutionComponents.componentCount_all_vertical]
  · omega
  · intro row hr
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hr
    rfl

private theorem uniform_adequate (b : Braid) (base : Bool)
    (uniform : ∀ c ∈ b.word, c.sign = verticalSign base) : IsAdequateAt b base := by
  intro ys edge
  let bits := List.replicate b.word.length base
  let rows := orientedRows b.word bits
  have vRows (row : SmoothingOrientation.SmoothRow b.gaps) (h : row ∈ rows) : row.2 = false := by
    have mapped : SmoothingOrientation.toRouting row ∈ rows.map SmoothingOrientation.toRouting :=
      List.mem_map_of_mem h
    change _ ∈ (orientedRows b.word bits).map _ at mapped
    rw [orientedRows_toRouting, resolve_uniform b.word base uniform] at mapped
    obtain ⟨crossing, _, equal⟩ := List.mem_map.mp mapped
    cases row with
    | mk i capCup =>
      cases capCup
      · rfl
      · have impossible := congrArg Prod.snd equal
        cases impossible
  obtain ⟨r, i, capCup, hr, hy⟩ := orientedRows_flip edge b.word (by simp)
  have noCup : capCup = false := vRows _ (List.mem_of_getElem? hr)
  subst capCup
  have h := SmoothingOrientation.componentCount_switch_vertical rows hr vRows
  change componentCount ((rows.set r (i, true)).map _) + 1 = componentCount (rows.map _) at h
  have hOld : rows.map SmoothingOrientation.toRouting = resolve b.word bits :=
    orientedRows_toRouting b.word bits
  have hNew : orientedRows b.word ys = rows.set r (i, true) := hy
  rw [← hNew, orientedRows_toRouting, hOld] at h
  change componentCount (resolve b.word ys) + 1 =
    componentCount (resolve b.word (List.replicate b.word.length base)) at h
  have pos : 0 < componentCount (resolve b.word ys) := by
    obtain ⟨_, hm, _, _⟩ := ResolutionComponents.marked_vertex_unique_block (resolve b.word ys)
    rw [← ResolutionComponents.closedComponents_length]
    exact List.length_pos_of_mem hm
  unfold freeCircles
  omega

private theorem uniform_counts (word : BraidWord n) (base : Bool)
    (uniform : ∀ c ∈ word, c.sign = verticalSign base) :
    negativeCrossings word = (if base then word.length else 0) ∧
      writhe word = (if base then -(word.length : Int) else word.length) := by
  induction word with
  | nil => cases base <;> exact ⟨rfl, rfl⟩
  | cons c word ih =>
    have h := uniform c List.mem_cons_self
    obtain ⟨hn, hw⟩ := ih (fun d hd => uniform d (List.mem_cons_of_mem _ hd))
    cases base
    · have hs : c.sign = .positive := h
      have hw' : writhe word = (word.length : Int) := hw
      constructor
      · change ((c :: word).filter fun d => d.sign == .negative).length = 0
        rw [List.filter_cons, hs]
        exact hn
      · change c.sign.exponent + writhe word = ((word.length + 1 : Nat) : Int)
        rw [hs, hw']
        simp [Sign.exponent, Int.add_comm]
    · have hs : c.sign = .negative := h
      have hn' : negativeCrossings word = word.length := hn
      have hw' : writhe word = -(word.length : Int) := hw
      constructor
      · change ((c :: word).filter fun d => d.sign == .negative).length = word.length + 1
        rw [List.filter_cons, hs]
        change negativeCrossings word + 1 = word.length + 1
        rw [hn']
      · change c.sign.exponent + writhe word = -((word.length + 1 : Nat) : Int)
        rw [hs, hw']
        simp [Sign.exponent]
        omega

/-- Unit Jones detection for a braid whose crossings all have one sign. -/
private theorem detects_for_sign_uniform (b : Braid) (base : Bool)
    (uniform : ∀ c ∈ b.word, c.sign = verticalSign base)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  have circles := freeCircles_uniform b base uniform
  have adequate := uniform_adequate b base uniform
  have hu := (jonesCoefficient_eq_one_iff b).1 unit
  obtain ⟨neg, w⟩ := uniform_counts b.word base uniform
  have oneAt (j i : Int) (h : oneCoefficient j = paritySign i) : j = 0 := by
    by_cases hj : j = 0
    · exact hj
    · exact (paritySign_ne_zero i (by simpa [oneCoefficient, hj] using h.symm)).elim
  apply Jones.MinimalBraid.isUnknot_of_knot_length b.word knot
  cases base
  · have hc := lower_coefficient b (hasSaddleBound b) adequate
    rw [hu] at hc
    have hd := oneAt _ _ hc
    unfold lowerDegree quantumShift homologicalDegree at hd
    simp at neg w
    rw [neg, w, circles] at hd
    omega
  · have hc := upper_coefficient b (hasSaddleBound b) adequate
    rw [hu] at hc
    have hd := oneAt _ _ hc
    unfold upperDegree quantumShift homologicalDegree at hd
    simp at neg w
    rw [neg, w, circles] at hd
    omega

/-- A positive braid with knot closure and unit Jones polynomial is an unknot. -/
theorem detects_for_positive (b : Braid) (positive : ∀ c ∈ b.word, c.sign = .positive)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b :=
  detects_for_sign_uniform b false positive knot unit

/-- A negative braid with knot closure and unit Jones polynomial is an unknot. -/
theorem detects_for_negative (b : Braid) (negative : ∀ c ∈ b.word, c.sign = .negative)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b :=
  detects_for_sign_uniform b true negative knot unit

end Jones.Khovanov.Adequacy
