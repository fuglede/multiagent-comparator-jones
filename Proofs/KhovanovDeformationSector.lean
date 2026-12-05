import Proofs.KhovanovBooleanCube
import Proofs.KhovanovDeformationColoring

/-!
# The diagonalized characteristic-two deformation

The two colors label the orthogonal idempotents. At fixed colors the
incoming differential is a Boolean cube in the coordinates where both
smoothings are legal. For a knot, the single rigid state is the marked
all-vertical resolution.
-/

namespace Jones.Khovanov.DeformationSector

open DeformationColoring

abbrev Bits (w : BraidWord n) := Fin w.length → Bool
abbrev Cochain (w : BraidWord n) := Color → Bits w → Bool

/-- The oriented resolution is the zero smoothing at positive
crossings and the one smoothing at negative crossings. -/
def orientedBits (w : BraidWord n) : Bits w :=
  fun i => w[i.val].sign == .negative

def capChoice (w : BraidWord n) (bits : Bits w) : Choices w :=
  fun i => bits i ^^ orientedBits w i

theorem capChoice_oriented (w : BraidWord n) :
    capChoice w (orientedBits w) = fun _ => false := by
  funext i
  exact Bool.xor_self _

theorem capChoice_injective (w : BraidWord n) (left right : Bits w)
    (same : capChoice w left = capChoice w right) : left = right := by
  funext i
  have eq := congrFun same i
  change (left i ^^ orientedBits w i) = (right i ^^ orientedBits w i) at eq
  cases h : orientedBits w i <;> simpa [h] using eq

def Legal (w : BraidWord n) (l : Color) (bits : Bits w) : Prop :=
  l (0,0) = true ∧
    (∀ v, v ∉ ResolutionComponents.closedVertices n w.length → l v = false) ∧
      Admissible w (capChoice w bits) l

def free (w : BraidWord n) (l : Color) (r : Fin w.length) : Bool :=
  let q := corners l r.val (crossingIndex w r).val
  (q.topLeft == q.topRight) && (q.topLeft == q.bottomLeft) && (q.topLeft == q.bottomRight)

theorem free_iff (w : BraidWord n) (l : Color) (r : Fin w.length) :
    free w l r = true ↔ (corners l r.val (crossingIndex w r).val).allowed false ∧
      (corners l r.val (crossingIndex w r).val).allowed true := by
  rw [Corners.both_iff_monochrome]
  simp [free, Bool.and_eq_true, beq_iff_eq, and_assoc]

private theorem legal_stable (w : BraidWord n) (l : Color) (bits : Bits w)
    (r : Fin w.length) (b : Bool) (hf : free w l r = true) :
    Legal w l (BooleanCube.set bits r b) ↔ Legal w l bits := by
  have both := (free_iff w l r).mp hf
  have allowed (u : Bool) : (corners l r.val (crossingIndex w r).val).allowed u := by
    cases u
    · exact both.1
    · exact both.2
  simp only [Legal, admissible_iff]
  constructor
  · rintro ⟨mark,pad,fixed,choices⟩
    refine ⟨mark,pad,fixed,fun i => ?_⟩
    by_cases h : i = r
    · subst i
      exact allowed _
    · simpa only [capChoice, BooleanCube.set_other _ _ h] using choices i
  · rintro ⟨mark,pad,fixed,choices⟩
    refine ⟨mark,pad,fixed,fun i => ?_⟩
    by_cases h : i = r
    · subst i
      exact allowed _
    · simpa only [capChoice, BooleanCube.set_other _ _ h] using choices i

theorem legal_prescribed (w : BraidWord n) : Legal w (prescribedColor w) (orientedBits w) := by
  refine ⟨prescribed_marked w, prescribed_padded w, ?_⟩
  rw [capChoice_oriented]
  exact (prescribed_rigid w).1

theorem prescribed_no_free (w : BraidWord n) (r : Fin w.length) :
    free w (prescribedColor w) r = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact (prescribed_rigid w).2 r ((free_iff ..).mp h).2

/-- On a knot all marked, padded sectors without a free coordinate
coincide with the unique oriented state. -/
theorem frozen_unique (b : Braid) (knot : IsKnot b) {l : Color} {bits : Bits b.word}
    (legal : Legal b.word l bits) (empty : ∀ i, free b.word l i = false) :
    l = prescribedColor b.word ∧ bits = orientedBits b.word := by
  have rigid : Rigid b.word (capChoice b.word bits) l := by
    refine ⟨legal.2.2,fun r alt => ?_⟩
    have regular := (admissible_iff ..).mp legal.2.2 |>.2 r
    have both : (corners l r.val (crossingIndex b.word r).val).allowed false ∧
        (corners l r.val (crossingIndex b.word r).val).allowed true := by
      cases h : capChoice b.word bits r
      · exact ⟨h ▸ regular, by simpa only [h, Bool.not_false] using alt⟩
      · exact ⟨by simpa only [h, Bool.not_true] using alt, h ▸ regular⟩
    have freeNow := (free_iff b.word l r).mpr both
    rw [empty r] at freeNow
    cases freeNow
  obtain ⟨hBits,hColor⟩ := (rigid_marked_knot b knot _ _ legal.1 legal.2.1).mp rigid
  exact ⟨hColor, capChoice_injective b.word _ _ (hBits.trans (capChoice_oriented b.word).symm)⟩

def Supported (w : BraidWord n) (u : Cochain w) : Prop :=
  ∀ l, BooleanCube.Supported (Legal w l) (u l)

def differential (w : BraidWord n) (u : Cochain w) : Cochain w :=
  fun l => BooleanCube.differential (free w l) (u l)

theorem differential_supported (w : BraidWord n) {u : Cochain w} (support : Supported w u) :
    Supported w (differential w u) :=
  fun l => BooleanCube.differential_supported _ (legal_stable w l) (support l)

theorem differential_squared (w : BraidWord n) (u : Cochain w) :
    differential w (differential w u) = fun _ _ => false := by
  funext l
  exact BooleanCube.differential_squared (free w l) (u l)

noncomputable def reverseEdge (w : BraidWord n) (u : Cochain w) : Cochain w := by
  classical
  exact fun l =>
    if h : ∃ i, free w l i = true then BooleanCube.contraction h.choose (u l)
    else fun _ => false

theorem reverseEdge_supported (w : BraidWord n) {u : Cochain w} (support : Supported w u) :
    Supported w (reverseEdge w u) := by
  classical
  intro l
  by_cases h : ∃ i, free w l i = true
  · simpa only [reverseEdge, dite_eq_left h] using
      BooleanCube.contraction_supported (free w l) (legal_stable w l) h.choose h.choose_spec (support l)
  · simp [reverseEdge, h, BooleanCube.Supported]

noncomputable def representative (w : BraidWord n) (value : Bool) : Cochain w := by
  classical
  exact fun l bits => if l = prescribedColor w ∧ bits = orientedBits w then value else false

theorem representative_supported (w : BraidWord n) (value : Bool) :
    Supported w (representative w value) := by
  classical
  intro l bits off
  have h : ¬ (l = prescribedColor w ∧ bits = orientedBits w) := by
    rintro ⟨rfl,rfl⟩
    exact off (legal_prescribed w)
  simp [representative,h]

theorem representative_cycle (w : BraidWord n) (value : Bool) :
    differential w (representative w value) = fun _ _ => false := by
  classical
  funext l
  by_cases h : l = prescribedColor w
  · subst l
    exact BooleanCube.differential_of_no_free _ (prescribed_no_free w) _
  · have zero : representative w value l = fun _ => false := by
      funext bits
      simp [representative,h]
    change BooleanCube.differential (free w l) (representative w value l) = _
    rw [zero, BooleanCube.differential_zero]

/-- A cycle differs from the representative of its rigid coefficient
by an explicit boundary. -/
theorem reduce_cycle (b : Braid) (knot : IsKnot b) {u : Cochain b.word}
    (support : Supported b.word u) (cycle : differential b.word u = fun _ _ => false) :
    differential b.word (reverseEdge b.word u) =
      fun l bits => u l bits ^^ representative b.word (u (prescribedColor b.word) (orientedBits b.word)) l bits := by
  classical
  funext l bits
  by_cases h : ∃ i, free b.word l i = true
  · have lAway : l ≠ prescribedColor b.word := by
      rintro rfl
      have impossible := h.choose_spec
      simp only [prescribed_no_free, Bool.false_eq_true] at impossible
    have sectorCycle : BooleanCube.differential (free b.word l) (u l) = fun _ => false :=
      congrFun cycle l
    have exactSector := BooleanCube.cycle_is_boundary (free b.word l) h.choose h.choose_spec sectorCycle
    simp [differential, reverseEdge, h, exactSector, representative, lAway]
  · have empty (i : Fin b.word.length) : free b.word l i = false :=
      Bool.eq_false_iff.mpr (fun bad => h ⟨i,bad⟩)
    have zero := congrFun (BooleanCube.differential_of_no_free (free b.word l) empty
      (reverseEdge b.word u l)) bits
    change _ = _ at zero
    rw [differential, zero]
    by_cases legit : Legal b.word l bits
    · obtain ⟨rfl,rfl⟩ := frozen_unique b knot legit empty
      simp [representative]
    · have off : ¬ (l = prescribedColor b.word ∧ bits = orientedBits b.word) := by
        rintro ⟨rfl,rfl⟩
        exact legit (legal_prescribed b.word)
      simp [representative, off, support l bits legit]

/-- Every boundary has zero coefficient at the rigid state. -/
theorem boundary_value (w : BraidWord n) (u : Cochain w) :
    differential w u (prescribedColor w) (orientedBits w) = false :=
  congrFun (BooleanCube.differential_of_no_free _ (prescribed_no_free w) _) _


structure Cycle (w : BraidWord n) where
  value : Cochain w
  supported : Supported w value
  closed : differential w value = fun _ _ => false

def Cycle.rigidValue {w : BraidWord n} (u : Cycle w) : Bool :=
  u.value (prescribedColor w) (orientedBits w)

def SameClass {w : BraidWord n} (u v : Cycle w) : Prop :=
  ∃ h : Cochain w, Supported w h ∧ differential w h = fun l bits => u.value l bits ^^ v.value l bits

theorem sameClass_iff (b : Braid) (knot : IsKnot b) (u v : Cycle b.word) :
    SameClass u v ↔ u.rigidValue = v.rigidValue := by
  constructor
  · rintro ⟨h,_,eq⟩
    have e := congrFun (congrFun eq (prescribedColor b.word)) (orientedBits b.word)
    rw [boundary_value] at e
    change false = (u.rigidValue ^^ v.rigidValue) at e
    cases hu : u.rigidValue <;> cases hv : v.rigidValue <;> simp_all
  · intro same
    let h : Cochain b.word := fun l bits =>
      reverseEdge b.word u.value l bits ^^ reverseEdge b.word v.value l bits
    refine ⟨h,?_,?_⟩
    · intro l bits off
      simp only [h, reverseEdge_supported b.word u.supported l bits off,
        reverseEdge_supported b.word v.supported l bits off, Bool.false_xor]
    · funext l bits
      have add := congrFun (BooleanCube.differential_xor (free b.word l)
        (reverseEdge b.word u.value l) (reverseEdge b.word v.value l)) bits
      change differential b.word h l bits =
        (differential b.word (reverseEdge b.word u.value) l bits ^^
          differential b.word (reverseEdge b.word v.value) l bits) at add
      rw [add, reduce_cycle b knot u.supported u.closed, reduce_cycle b knot v.supported v.closed]
      change
        ((u.value l bits ^^ representative b.word u.rigidValue l bits) ^^
          (v.value l bits ^^ representative b.word v.rigidValue l bits)) =
          (u.value l bits ^^ v.value l bits)
      rw [← same]
      cases u.value l bits <;> cases v.value l bits <;>
        cases representative b.word u.rigidValue l bits <;> decide

/-- Homology of the supported diagonalized sector complex. -/
def homologySetoid (b : Braid) (knot : IsKnot b) : Setoid (Cycle b.word) where
  r := SameClass
  iseqv :=
    ⟨fun u => (sameClass_iff b knot u u).mpr rfl,
      fun h => (sameClass_iff b knot _ _).mpr ((sameClass_iff b knot _ _).mp h).symm,
      fun h g => (sameClass_iff b knot _ _).mpr
        (((sameClass_iff b knot _ _).mp h).trans ((sameClass_iff b knot _ _).mp g))⟩

abbrev Homology (b : Braid) (knot : IsKnot b) := Quotient (homologySetoid b knot)

/-- Evaluate a homology class on the unique rigid generator. -/
def rigidCoefficient (b : Braid) (knot : IsKnot b) : Homology b knot → Bool :=
  Quotient.lift Cycle.rigidValue (fun u v h => (sameClass_iff b knot u v).mp h)

/-- The class of a vector on the single rigid generator. -/
noncomputable def rigidClass (b : Braid) (knot : IsKnot b) (value : Bool) : Homology b knot :=
  Quotient.mk _ ⟨representative b.word value, representative_supported b.word value,
    representative_cycle b.word value⟩

theorem rigidCoefficient_rigidClass (b : Braid) (knot : IsKnot b) (value : Bool) :
    rigidCoefficient b knot (rigidClass b knot value) = value := by
  change representative b.word value (prescribedColor b.word) (orientedBits b.word) = value
  simp [representative]

theorem rigidClass_rigidCoefficient (b : Braid) (knot : IsKnot b) (homologyClass : Homology b knot) :
    rigidClass b knot (rigidCoefficient b knot homologyClass) = homologyClass := by
  induction homologyClass using Quotient.inductionOn with
  | _ u =>
    apply Quotient.sound
    apply (sameClass_iff b knot _ _).mpr
    change representative b.word u.rigidValue (prescribedColor b.word) (orientedBits b.word) = u.rigidValue
    simp [representative]


def Cycle.add {w : BraidWord n} (u v : Cycle w) : Cycle w where
  value := fun l bits => u.value l bits ^^ v.value l bits
  supported := by
    intro l bits off
    change (u.value l bits ^^ v.value l bits) = false
    rw [u.supported l bits off,v.supported l bits off]
    rfl
  closed := by
    funext l
    change BooleanCube.differential (free w l) (fun bits => u.value l bits ^^ v.value l bits) =
      fun _ => false
    rw [BooleanCube.differential_xor]
    have hu : BooleanCube.differential (free w l) (u.value l) = fun _ => false := congrFun u.closed l
    have hv : BooleanCube.differential (free w l) (v.value l) = fun _ => false := congrFun v.closed l
    rw [hu,hv]
    rfl

theorem Cycle.rigidValue_add {w : BraidWord n} (u v : Cycle w) :
    (u.add v).rigidValue = (u.rigidValue ^^ v.rigidValue) := rfl

def addClasses (b : Braid) (knot : IsKnot b) (x y : Homology b knot) : Homology b knot :=
  Quotient.liftOn₂ x y (fun u v => Quotient.mk _ (u.add v)) (by
    intro u v u' v' h g
    apply Quotient.sound
    apply (sameClass_iff b knot _ _).mpr
    rw [Cycle.rigidValue_add, Cycle.rigidValue_add,
      (sameClass_iff b knot _ _).mp h, (sameClass_iff b knot _ _).mp g])

theorem rigidCoefficient_add (b : Braid) (knot : IsKnot b) (x y : Homology b knot) :
    rigidCoefficient b knot (addClasses b knot x y) =
      (rigidCoefficient b knot x ^^ rigidCoefficient b knot y) := by
  induction x using Quotient.inductionOn with
  | _ u =>
    induction y using Quotient.inductionOn with
    | _ v => rfl

end Jones.Khovanov.DeformationSector
