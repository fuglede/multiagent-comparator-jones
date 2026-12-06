import Proofs.KhovanovFilteredPage

/-! The quotient at cutoff r+1 is the homology of the cutoff r
quotient with respect to its filtration-rise-r differential. -/

namespace Jones.Khovanov.Pivot.FilteredPage

variable {α : Type} {d : Complex α} {grade : α → Int} {r q : Int}

private def incoming (x : FilteredPage d grade r (q-r)) : FilteredPage d grade r q :=
  (Int.sub_add_cancel q r) ▸ differential x

private def differentialCycleTo {p t : Int} (z : PageCycle d grade r p) (index : p+r = t) :
    PageCycle d grade r t :=
  ⟨d.d z.val, index ▸ z.property.2, by rw [d.square_zero]; exact above_zero _ _⟩

private theorem differentialTo_ofCycle {p t : Int} (z : PageCycle d grade r p) (index : p+r = t) :
    (index ▸ differential (ofCycle z)) = ofCycle (differentialCycleTo z index) := by
  cases index
  rfl

private theorem incoming_ofCycle (z : PageCycle d grade r (q-r)) :
    incoming (ofCycle z) = ofCycle (differentialCycleTo z (Int.sub_add_cancel q r)) :=
  differentialTo_ofCycle z (Int.sub_add_cancel q r)

private theorem transport_add {p t : Int} (index : p = t) (x y : FilteredPage d grade r p) :
    (index ▸ x.add y) = (index ▸ x).add (index ▸ y) := by
  cases index
  rfl

private theorem transport_zero {p t : Int} (index : p = t) :
    (index ▸ zero d grade r p) = zero d grade r t := by
  cases index
  rfl

private theorem incoming_add (x y : FilteredPage d grade r (q-r)) :
    incoming (x.add y) = (incoming x).add (incoming y) := by
  unfold incoming
  rw [differential_add]
  exact transport_add _ _ _

private theorem incoming_zero : incoming (zero d grade r (q-r)) = zero d grade r q := by
  unfold incoming
  rw [differential_zero]
  exact transport_zero _

/-- Kernel of the page differential at quantum degree q. -/
def DifferentialCycle (d : Complex α) (grade : α → Int) (r q : Int) :=
  {x : FilteredPage d grade r q // differential x = zero d grade r (q+r)}

namespace DifferentialCycle

def add (x y : DifferentialCycle d grade r q) : DifferentialCycle d grade r q :=
  ⟨x.val.add y.val, by rw [differential_add, x.property, y.property, FilteredPage.add_zero]⟩

end DifferentialCycle

/-- Two cycles on the r page differ by the differential from q-r. -/
def DifferentialRelated (x y : DifferentialCycle d grade r q) : Prop :=
  ∃ w : FilteredPage d grade r (q-r), incoming w = x.val.add y.val

def differentialSetoid (d : Complex α) (grade : α → Int) (r q : Int) : Setoid (DifferentialCycle d grade r q) where
  r := DifferentialRelated
  iseqv := by
    constructor
    · intro x
      exact ⟨zero d grade r (q-r), incoming_zero.trans (add_self x.val).symm⟩
    · rintro x y ⟨w, hw⟩
      exact ⟨w, hw.trans (add_comm x.val y.val)⟩
    · rintro x y z ⟨w, hw⟩ ⟨v, hv⟩
      refine ⟨w.add v, ?_⟩
      rw [incoming_add, hw, hv, add_assoc x.val y.val (y.val.add z.val),
        ← add_assoc y.val y.val z.val, add_self, zero_add]

/-- Homology of one page in quantum degree q. -/
def DifferentialHomology (d : Complex α) (grade : α → Int) (r q : Int) :=
  Quotient (differentialSetoid d grade r q)

namespace DifferentialHomology

def ofCycle (x : DifferentialCycle d grade r q) : DifferentialHomology d grade r q := Quotient.mk _ x

def add (x y : DifferentialHomology d grade r q) : DifferentialHomology d grade r q :=
  Quotient.liftOn₂ x y (fun u v => ofCycle (u.add v)) (by
    rintro u v u' v' ⟨w, hw⟩ ⟨w', hw'⟩
    apply Quotient.sound
    refine ⟨w.add w', ?_⟩
    change incoming (w.add w') = (u.val.add v.val).add (u'.val.add v'.val)
    rw [incoming_add, hw, hw']
    simp only [FilteredPage.add_comm, show ∀ a b c : FilteredPage d grade r q,
      a.add (b.add c) = b.add (a.add c) from fun a b c => by
        rw [← FilteredPage.add_assoc, FilteredPage.add_comm a b, FilteredPage.add_assoc]])

end DifferentialHomology

private def forgetCycle (z : PageCycle d grade (r+1) q) : PageCycle d grade r q :=
  ⟨z.val, z.property.1, z.property.2.lower (by omega)⟩

private theorem forgetCycle_closed (z : PageCycle d grade (r+1) q) :
    differential (ofCycle (forgetCycle z)) = zero d grade r (q+r) := by
  apply Quotient.sound
  refine ⟨Pivot.zero, above_zero _ _, ?_⟩
  change Above grade (q+r+1) (Pivot.add (Pivot.add (d.d z.val) Pivot.zero) (d.d Pivot.zero))
  rw [d.map_zero, Pivot.add_zero, Pivot.add_zero]
  exact z.property.2.lower (by omega)

private def toDifferentialCycle (z : PageCycle d grade (r+1) q) : DifferentialCycle d grade r q :=
  ⟨ofCycle (forgetCycle z), forgetCycle_closed z⟩

private theorem pageRelated_succ_iff (z w : PageCycle d grade (r+1) q) :
    PageRelated z w ↔ DifferentialRelated (toDifferentialCycle z) (toDifferentialCycle w) := by
  constructor
  · rintro ⟨a, aAbove, close⟩
    have aSource : Above grade (q-r) a := aAbove.lower (by omega)
    have aImage : Above grade (q-r+r) (d.d a) := by
      rw [Int.sub_add_cancel]
      have sumAbove := (z.property.1.add w.property.1).add (close.lower (by omega : q ≤ q+1))
      rwa [← Pivot.add_assoc, Pivot.add_self, Pivot.zero_add] at sumAbove
    let preimage : PageCycle d grade r (q-r) := ⟨a, aSource, aImage⟩
    refine ⟨ofCycle preimage, ?_⟩
    rw [incoming_ofCycle]
    apply Quotient.sound
    refine ⟨Pivot.zero, above_zero _ _, ?_⟩
    change Above grade (q+1) (Pivot.add (Pivot.add (d.d a) (Pivot.add z.val w.val)) (d.d Pivot.zero))
    rw [d.map_zero, Pivot.add_zero, Pivot.add_comm (d.d a)]
    exact close
  · rintro ⟨a, boundary⟩
    obtain ⟨v,rfl⟩ := Quotient.exists_rep a
    change incoming (ofCycle v) = _ at boundary
    rw [incoming_ofCycle] at boundary
    obtain ⟨c, cAbove, close⟩ := Quotient.exact boundary
    have support := v.property.1.add (cAbove.lower (show q-r ≤ q-r+1 by omega))
    refine ⟨Pivot.add v.val c, support.lower (by omega), ?_⟩
    change Above grade (q+1) (Pivot.add (Pivot.add (d.d v.val) (Pivot.add z.val w.val)) (d.d c)) at close
    rw [d.map_add, ← Pivot.add_assoc, Pivot.add_comm (Pivot.add z.val w.val) (d.d v.val)]
    exact close

/-- The natural map from the next page to homology of the current
one, using the same filtered cochain representative. -/
def successorToHomology (x : FilteredPage d grade (r+1) q) : DifferentialHomology d grade r q :=
  Quotient.liftOn x (fun z => DifferentialHomology.ofCycle (toDifferentialCycle z))
    (fun z w close => Quotient.sound ((pageRelated_succ_iff z w).mp close))

theorem successorToHomology_injective :
    Function.Injective (successorToHomology : FilteredPage d grade (r+1) q → DifferentialHomology d grade r q) := by
  intro x y
  refine Quotient.inductionOn₂ x y (fun z w same => ?_)
  exact Quotient.sound ((pageRelated_succ_iff z w).mpr (Quotient.exact same))

theorem successorToHomology_surjective :
    Function.Surjective (successorToHomology : FilteredPage d grade (r+1) q → DifferentialHomology d grade r q) := by
  intro h
  refine Quotient.inductionOn h (fun x => ?_)
  obtain ⟨z, represents⟩ := Quotient.exists_rep x.val
  have closed := (congrArg differential represents).trans x.property
  obtain ⟨w, wAbove, close⟩ := Quotient.exact closed
  have wHigh : Above grade (q+1) w := wAbove.lower (by omega)
  let repaired : PageCycle d grade (r+1) q := ⟨Pivot.add z.val w, z.property.1.add (wHigh.lower (by omega)), by
    change Above grade (q+r+1) (Pivot.add (Pivot.add (d.d z.val) Pivot.zero) (d.d w)) at close
    rw [Pivot.add_zero] at close
    rw [d.map_add]
    exact close.lower (by omega)⟩
  refine ⟨ofCycle repaired, ?_⟩
  apply congrArg DifferentialHomology.ofCycle
  apply Subtype.ext
  change ofCycle (forgetCycle repaired) = x.val
  rw [← represents]
  apply Quotient.sound
  refine ⟨Pivot.zero, above_zero _ _, ?_⟩
  change Above grade (q+1) (Pivot.add (Pivot.add (Pivot.add z.val w) z.val) (d.d Pivot.zero))
  rw [d.map_zero, Pivot.add_zero, Pivot.add_comm z.val w, Pivot.add_assoc, Pivot.add_self, Pivot.add_zero]
  exact wHigh

theorem successorToHomology_add (x y : FilteredPage d grade (r+1) q) :
    successorToHomology (x.add y) = (successorToHomology x).add (successorToHomology y) := by
  exact Quotient.inductionOn₂ x y (fun _ _ => rfl)

private theorem incoming_zero_of_zero
    (vanishes : ∀ x : FilteredPage d grade r (q-r), differential x = zero d grade r (q-r+r))
    (x : FilteredPage d grade r (q-r)) : incoming x = zero d grade r q := by
  unfold incoming
  rw [vanishes]
  exact transport_zero _

private theorem eq_of_add_eq_zero {x y : FilteredPage d grade r q} (same : x.add y = zero d grade r q) : x = y := by
  have cancel := congrArg (fun z => z.add y) same
  rwa [add_assoc, add_self, add_zero, zero_add] at cancel

private def DifferentialHomology.toPage
    (noIncoming : ∀ x : FilteredPage d grade r (q-r), incoming x = zero d grade r q) :
    DifferentialHomology d grade r q → FilteredPage d grade r q :=
  Quotient.lift (fun x => x.val) (by
    rintro u v ⟨w, hw⟩
    exact eq_of_add_eq_zero (hw.symm.trans (noIncoming w)))

private theorem DifferentialHomology.toPage_injective
    (noIncoming : ∀ x : FilteredPage d grade r (q-r), incoming x = zero d grade r q) :
    Function.Injective (DifferentialHomology.toPage noIncoming) := by
  intro x y
  refine Quotient.inductionOn₂ x y (fun u v same => ?_)
  exact congrArg DifferentialHomology.ofCycle (Subtype.ext same)

private theorem DifferentialHomology.toPage_surjective
    (noIncoming : ∀ x : FilteredPage d grade r (q-r), incoming x = zero d grade r q)
    (noOutgoing : ∀ x : FilteredPage d grade r q, differential x = zero d grade r (q+r)) :
    Function.Surjective (DifferentialHomology.toPage noIncoming) :=
  fun x => ⟨DifferentialHomology.ofCycle ⟨x, noOutgoing x⟩, rfl⟩

private theorem DifferentialHomology.toPage_add
    (noIncoming : ∀ x : FilteredPage d grade r (q-r), incoming x = zero d grade r q)
    (x y : DifferentialHomology d grade r q) :
    DifferentialHomology.toPage noIncoming (x.add y) =
      (DifferentialHomology.toPage noIncoming x).add (DifferentialHomology.toPage noIncoming y) :=
  Quotient.inductionOn₂ x y (fun _ _ => rfl)

/-- When the outgoing and incoming differentials vanish, the next page
has the same rank at this quantum degree. -/
theorem hasPageRank_succ_of_zero
    (noIncoming : ∀ x : FilteredPage d grade r (q-r), differential x = zero d grade r (q-r+r))
    (noOutgoing : ∀ x : FilteredPage d grade r q, differential x = zero d grade r (q+r))
    {n : Nat} (rank : HasPageRank d grade r q n) : HasPageRank d grade (r+1) q n := by
  let flatten := DifferentialHomology.toPage (incoming_zero_of_zero noIncoming)
  let transition (x : FilteredPage d grade (r+1) q) := flatten (successorToHomology x)
  have transitionAdd (x y : FilteredPage d grade (r+1) q) :
      transition (x.add y) = (transition x).add (transition y) := by
    change flatten (successorToHomology (x.add y)) = (flatten (successorToHomology x)).add (flatten (successorToHomology y))
    rw [successorToHomology_add]
    exact DifferentialHomology.toPage_add (incoming_zero_of_zero noIncoming) _ _
  obtain ⟨read, ⟨injective, onto⟩, linear⟩ := rank
  refine ⟨fun x => read (transition x), ⟨?_, ?_⟩, ?_⟩
  · intro x y eq
    exact successorToHomology_injective
      (DifferentialHomology.toPage_injective (incoming_zero_of_zero noIncoming) (injective eq))
  · intro v
    obtain ⟨x, rfl⟩ := onto v
    obtain ⟨h, rfl⟩ := DifferentialHomology.toPage_surjective (incoming_zero_of_zero noIncoming) noOutgoing x
    obtain ⟨y, rfl⟩ := successorToHomology_surjective h
    exact ⟨y,rfl⟩
  · intro x y
    change read (transition (x.add y)) = Pivot.add (read (transition x)) (read (transition y))
    rw [transitionAdd, linear]

end Jones.Khovanov.Pivot.FilteredPage
