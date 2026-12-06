import Proofs.KhovanovBocksteinReduced

/-! The two marked summands split over F₂ as cochain complexes. -/

namespace Jones.Khovanov.UnreducedCube

open Pivot

variable {n : Nat} {word : BraidWord n}

private abbrev ReducedVector (word : BraidWord n) := Pivot.Vector (ConcreteCube.State word)

private theorem quotient_add (u v : Vector (State word)) :
    quotientVector (add u v) = add (quotientVector u) (quotientVector v) := rfl

private theorem inclusion_add (u v : ReducedVector word) :
    includeVector (add u v) = add (includeVector u) (includeVector v) := by
  funext t
  exact Bool.and_xor_distrib_left t.2 (u t.1) (v t.1)

/-- Raising followed by the marked-1 projection is the chain
retraction of the marked-X inclusion. -/
def markedRetraction (v : Vector (State word)) : ReducedVector word :=
  quotientVector (raiseLabels v)

theorem markedRetraction_chain (v : Vector (State word)) :
    markedRetraction ((complex word).d v) = (LinearizedCube.complex word).d (markedRetraction v) := by
  rw [markedRetraction, ← raiseLabels_chain, quotient_chain]
  rfl

theorem markedRetraction_include (v : ReducedVector word) : markedRetraction (includeVector v) = v :=
  quotient_raise_include v

theorem markedRetraction_add (u v : Vector (State word)) :
    markedRetraction (add u v) = add (markedRetraction u) (markedRetraction v) := by
  rw [markedRetraction, raiseLabels_add, quotient_add]
  rfl

private theorem coordinates_injective {u v : Vector (State word)}
    (sameQuotient : quotientVector u = quotientVector v)
    (sameRetraction : markedRetraction u = markedRetraction v) : u = v := by
  have zeroQuotient : quotientVector (add u v) = zero := by rw [quotient_add, sameQuotient, add_self]
  obtain ⟨w, hw⟩ := (quotient_zero_iff (add u v)).mp zeroQuotient
  have zeroRetraction := congrArg markedRetraction hw
  rw [markedRetraction_include, markedRetraction_add, sameRetraction, add_self] at zeroRetraction
  have z : add u v = zero := by
    rw [← hw, zeroRetraction]
    funext t
    exact Bool.and_false t.2
  have cancel := congrArg (fun x => add x v) z
  simpa only [add_assoc, add_self, add_zero, zero_add] using cancel

/-- Lift to marked 1 and correct by the marked-X part detected by the
retraction. The result belongs to the kernel of that retraction. -/
def markedSection (v : ReducedVector word) : Vector (State word) :=
  add (liftVector v) (includeVector (markedRetraction (liftVector v)))

theorem quotient_markedSection (v : ReducedVector word) : quotientVector (markedSection v) = v := by
  rw [markedSection, quotient_add, quotient_lift, quotient_include, add_zero]

theorem markedRetraction_section (v : ReducedVector word) : markedRetraction (markedSection v) = zero := by
  rw [markedSection, markedRetraction_add, markedRetraction_include, add_self]

theorem markedSection_chain (v : ReducedVector word) :
    (complex word).d (markedSection v) = markedSection ((LinearizedCube.complex word).d v) := by
  apply coordinates_injective
  · rw [quotient_chain, quotient_markedSection, quotient_markedSection]
  · rw [markedRetraction_chain, markedRetraction_section, markedRetraction_section,
      (LinearizedCube.complex word).map_zero]

theorem markedSection_add (u v : ReducedVector word) :
    markedSection (add u v) = add (markedSection u) (markedSection v) := by
  apply coordinates_injective
  · rw [quotient_markedSection, quotient_add, quotient_markedSection, quotient_markedSection]
  · rw [markedRetraction_section, markedRetraction_add, markedRetraction_section, markedRetraction_section, add_zero]

/-- Recover the unreduced vector from its quotient and retraction
coordinates. -/
theorem restore_marked_coordinates (v : Vector (State word)) :
    add (markedSection (quotientVector v)) (includeVector (markedRetraction v)) = v := by
  apply coordinates_injective
  · rw [quotient_add, quotient_markedSection, quotient_include, add_zero]
  · rw [markedRetraction_add, markedRetraction_section, markedRetraction_include, zero_add]

private abbrev ReducedHomology (word : BraidWord n) := (LinearizedCube.complex word).Homology

/-- The two chain projections give a pair of reduced homology classes. -/
def splitHomology (word : BraidWord n) : (complex word).Homology → ReducedHomology word × ReducedHomology word :=
  Quotient.lift (fun z =>
    (Quotient.mk _ ⟨quotientVector z.val, by rw [← quotient_chain, z.property]; rfl⟩,
      Quotient.mk _ ⟨markedRetraction z.val, by
        rw [← markedRetraction_chain, z.property]
        have zeroMap := markedRetraction_add (zero : Vector (State word)) zero
        rwa [add_self, add_self] at zeroMap⟩)) (by
    rintro u v ⟨w, hw⟩
    apply Prod.ext
    · apply Quotient.sound
      refine ⟨quotientVector w, ?_⟩
      change (LinearizedCube.complex word).d (quotientVector w) = add (quotientVector u.val) (quotientVector v.val)
      rw [← quotient_chain, hw, quotient_add]
    · apply Quotient.sound
      refine ⟨markedRetraction w, ?_⟩
      change (LinearizedCube.complex word).d (markedRetraction w) = add (markedRetraction u.val) (markedRetraction v.val)
      rw [← markedRetraction_chain, hw, markedRetraction_add])

/-- Join the classes represented in the two marked summands. -/
def joinHomology (word : BraidWord n) (p : ReducedHomology word × ReducedHomology word) :
    (complex word).Homology :=
  Quotient.liftOn₂ p.1 p.2 (fun u v => Quotient.mk _ ⟨add (markedSection u.val) (includeVector v.val), by
    rw [(complex word).map_add, markedSection_chain, include_chain, u.property, v.property]
    have sectionZero := markedSection_add (zero : ReducedVector word) zero
    rw [add_self, add_self] at sectionZero
    rw [sectionZero, zero_add]
    funext t
    exact Bool.and_false t.2⟩) (by
    rintro u v u' v' ⟨x, hx⟩ ⟨y, hy⟩
    apply Quotient.sound
    refine ⟨add (markedSection x) (includeVector y), ?_⟩
    change (complex word).d (add (markedSection x) (includeVector y)) =
      add (add (markedSection u.val) (includeVector v.val)) (add (markedSection u'.val) (includeVector v'.val))
    rw [(complex word).map_add, markedSection_chain, include_chain, hx, hy, markedSection_add, inclusion_add]
    funext t
    simp only [add, Bool.xor_assoc]
    rw [Bool.xor_left_comm (markedSection u'.val t) (includeVector v.val t)])

theorem join_splitHomology (h : (complex word).Homology) :
    joinHomology word (splitHomology word h) = h := by
  refine Quotient.inductionOn h ?_
  intro z
  exact congrArg (Quotient.mk _) (Subtype.ext (restore_marked_coordinates z.val))

theorem split_joinHomology (p : ReducedHomology word × ReducedHomology word) :
    splitHomology word (joinHomology word p) = p := by
  obtain ⟨u, v⟩ := p
  refine Quotient.inductionOn₂ u v ?_
  intro u v
  apply Prod.ext
  · apply congrArg (Quotient.mk _)
    apply Subtype.ext
    change quotientVector (add (markedSection u.val) (includeVector v.val)) = u.val
    rw [quotient_add, quotient_markedSection, quotient_include, add_zero]
  · apply congrArg (Quotient.mk _)
    apply Subtype.ext
    change markedRetraction (add (markedSection u.val) (includeVector v.val)) = v.val
    rw [markedRetraction_add, markedRetraction_section, markedRetraction_include, zero_add]

end Jones.Khovanov.UnreducedCube
