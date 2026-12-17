import ArborescentTopology.SphereSides

/-!
# Exchanging the sides of two branched covers with matching sphere charts
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball SumBall Direct Graph
open ProductSphere (Surface first second on_edge pack equal invol project)
attribute [local irreducible] Ball.pt hem

variable {A B : Set Ball} {K L : Set RoundThree}

variable {d : I} {W : Type} [TopologicalSpace W] {r : W → RoundThree} {τ : W → W}

variable {W' : Type} [TopologicalSpace W'] {r' : W' → RoundThree} {τ' : W' → W'}

variable (a : Bridge r τ d) (b : Bridge r' τ' d) (k : BranchMap r τ K) (l : BranchMap r' τ' L)

def crossingSphere : Ports Boundary (sideOf r false) (sideOf r' true) :=
  ⟨a.edge false,b.edge true,a.edge_embed _,b.edge_embed _⟩

def crossedMap : (crossingSphere a b).Space → RoundThree :=
  (crossingSphere a b).combine (f := r ∘ Subtype.val) (g := r' ∘ Subtype.val)
    (fun p => (a.middle_over p).trans (b.middle_over p).symm)

theorem crossed_left (x) : crossedMap a b ((crossingSphere a b).left x) = r x.val := rfl
theorem crossed_right (y) : crossedMap a b ((crossingSphere a b).right y) = r' y.val := rfl

theorem swap_median (p : Boundary) : ∃ q, median q = invol (median p) := by
  apply (median_iff _).mp
  rw [surface_cover.over]
  exact (median_iff _).mpr ⟨_,rfl⟩

theorem Bridge.change_edge (i : Bool) {p q : Boundary} (u : median q = invol (median p)) :
    sideDeck k i (a.edge i p) = a.edge i q := by
  apply Subtype.ext
  change τ (a.put (medianPoint d p)) = a.put (medianPoint d q)
  rw [← a.swap,show onThick (medianPoint d p) = medianPoint d q from Subtype.ext u.symm]

def crossedDeck : (crossingSphere a b).Space → (crossingSphere a b).Space :=
  (crossingSphere a b).combine (f := (crossingSphere a b).left ∘ sideDeck k false)
    (g := (crossingSphere a b).right ∘ sideDeck l true) (fun p => by
      obtain ⟨q,u⟩ := swap_median p
      change (crossingSphere a b).left (sideDeck k false (a.edge false p)) =
        (crossingSphere a b).right (sideDeck l true (b.edge true p))
      rw [a.change_edge k _ u,b.change_edge l _ u]
      exact (crossingSphere a b).seam q)

theorem deck_l (x) : crossedDeck a b k l ((crossingSphere a b).left x) =
    (crossingSphere a b).left (sideDeck k false x) := rfl
theorem deck_r (y) : crossedDeck a b k l ((crossingSphere a b).right y) =
    (crossingSphere a b).right (sideDeck l true y) := rfl

include k l in
theorem crossed_continuous : Continuous (crossedMap a b) :=
  (crossingSphere a b).continuous_combine _
    (k.quotient.continuous.comp continuous_subtype_val)
    (l.quotient.continuous.comp continuous_subtype_val)

include k l in
theorem crossed_onto : Function.Surjective (crossedMap a b) := by
  intro z
  rcases hemisphere_span (Homeomorph.refl _) z with h|h
  · obtain ⟨x,rfl⟩ := k.quotient.surjective z
    exact ⟨(crossingSphere a b).left ⟨x,h⟩,rfl⟩
  obtain ⟨y,rfl⟩ := l.quotient.surjective z
  exact ⟨(crossingSphere a b).right ⟨y,h⟩,rfl⟩

include k in
theorem toward_right (x : sideOf r false) (h : r x.val ∈ Set.range (hemi true)) :
    (crossingSphere a b).left x ∈ Set.range (crossingSphere a b).right := by
  obtain ⟨p,e⟩ := (a.middle_iff k x.val).mp ⟨x.prop,h⟩
  rw [show x = a.edge false p from Subtype.ext e.symm]
  exact ⟨_,((crossingSphere a b).seam p).symm⟩

include l in
theorem toward_left (x : sideOf r' true) (h : r' x.val ∈ Set.range (hemi false)) :
    (crossingSphere a b).right x ∈ Set.range (crossingSphere a b).left := by
  obtain ⟨p,e⟩ := (b.middle_iff l x.val).mp ⟨h,x.prop⟩
  rw [show x = b.edge true p from Subtype.ext e.symm]
  exact ⟨_,(crossingSphere a b).seam p⟩

include k l in
theorem crossed_sides (z : (crossingSphere a b).Space) :
    (crossedMap a b z ∈ Set.range (hemi false) ↔ z ∈ Set.range (crossingSphere a b).left) ∧
    (crossedMap a b z ∈ Set.range (hemi true) ↔ z ∈ Set.range (crossingSphere a b).right) := by
  refine ⟨⟨?_,by rintro ⟨x,rfl⟩;exact x.prop⟩,⟨?_,by rintro ⟨x,rfl⟩;exact x.prop⟩⟩
  · rcases (crossingSphere a b).sides z with h|⟨x,rfl⟩
    · exact fun _ => h
    exact toward_left a b l x
  rcases (crossingSphere a b).sides z with ⟨x,rfl⟩|h
  · exact toward_right a b k x
  exact fun _ => h

theorem crossed_orbit (x y : (crossingSphere a b).Space) :
    crossedMap a b x = crossedMap a b y ↔ x = y ∨ x = crossedDeck a b k l y := by
  constructor
  · intro h
    rcases (crossingSphere a b).sides y with ⟨v,rfl⟩|⟨w,rfl⟩
    · obtain ⟨u,rfl⟩ := (crossed_sides a b k l x).1.mp (by rw [h];exact v.prop)
      rw [crossed_left,crossed_left,k.orbit] at h
      rw [deck_l,(crossingSphere a b).left_inj.eq_iff,(crossingSphere a b).left_inj.eq_iff]
      exact h.imp Subtype.ext Subtype.ext
    obtain ⟨u,rfl⟩ := (crossed_sides a b k l x).2.mp (by rw [h];exact w.prop)
    rw [crossed_right,crossed_right,l.orbit] at h
    rw [deck_r,(crossingSphere a b).right_inj.eq_iff,(crossingSphere a b).right_inj.eq_iff]
    exact h.imp Subtype.ext Subtype.ext
  rintro (rfl|rfl)
  · rfl
  rcases (crossingSphere a b).sides y with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact k.over x.val
  exact l.over x.val

theorem crossed_branch [CompactSpace W] [CompactSpace W'] {J : Set RoundThree}
    (f : ∀ z ∈ Set.range (hemi false), z ∈ J ↔ z ∈ K)
    (g : ∀ z ∈ Set.range (hemi true), z ∈ J ↔ z ∈ L) :
    BranchMap (crossedMap a b) (crossedDeck a b k l) J := by
  have := side_compact k false
  have := side_compact l true
  let P := crossingSphere a b
  refine ⟨.of_surjective_continuous (crossed_onto a b k l) (crossed_continuous a b k l),
    P.continuous_combine _ (P.left_continuous.comp (sideDeck_continuous k false))
      (P.right_continuous.comp (sideDeck_continuous l true)),?_,crossed_orbit a b k l,?_⟩
  · intro z
    rcases P.sides z with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact congrArg P.left (show sideDeck k false (sideDeck k false x) = x
        from Subtype.ext (k.invol _))
    exact congrArg P.right (show sideDeck l true (sideDeck l true x) = x
      from Subtype.ext (l.invol _))
  intro z
  rcases (crossingSphere a b).sides z with ⟨x,rfl⟩|⟨y,rfl⟩
  · rw [crossed_left,deck_l,(crossingSphere a b).left_inj.eq_iff,f _ x.prop,k.fixed,Subtype.ext_iff]
    rfl
  rw [crossed_right,deck_r,(crossingSphere a b).right_inj.eq_iff,g _ y.prop,l.fixed,Subtype.ext_iff]
  rfl

end Jones.Arborescent.Pillow.Geometry.Comparison
