import ArborescentTopology.CoverComparison

/-!
# Finite lists of actual three-manifold covers of presented knots
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Raw.Laurent Listing

/-- A representative retains the knot and the diagram used to build
its covering three-manifold. -/
structure Sample where
  knot : Set RoundThree
  showKnot : Diagram.Presentation knot

def Sample.Total (m : Sample) := (Branched.closure m.showKnot).Space
instance (m : Sample) : TopologicalSpace m.Total :=
  inferInstanceAs (TopologicalSpace (Branched.closure m.showKnot).Space)

theorem Sample.manifold (m : Sample) : ClosedThree m.Total := Charts.manifold m.showKnot

def Sample.covers (m : Sample) (K : Set RoundThree) :=
  Ambient K m.knot ∧
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {r : X → RoundThree} {τ : X → X},
    BranchMap r τ K → Standard τ → Nonempty (X ≃ₜ m.Total)

def FiniteList (p : Sample → Prop) :=
  ∃ T : Set Sample, T.Finite ∧ (∀ m ∈ T, p m) ∧
    ∀ v, p v → ∃ m ∈ T, m.covers v.knot

theorem finite_of_ambient {S : Set (Set RoundThree)} (f : S.Finite)
    {p : Sample → Prop} (j : ∀ v, p v → ∃ L ∈ S, Ambient v.knot L) : FiniteList p := by
  let R := {L | L ∈ S ∧ ∃ v, p v ∧ Ambient v.knot L}
  have t : R.Finite := f.sep _
  have := t.to_subtype
  choose F a b using fun z : R => z.prop.2
  refine ⟨_,Set.finite_range F,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact a z
  intro v e
  obtain ⟨L,u,d⟩ := j v e
  let z : R := ⟨L,u,v,e,d⟩
  have c := d.trans (b z).symm
  refine ⟨F z,⟨z,rfl⟩,c,?_⟩
  intro X _ _ _ r τ h q
  exact presented (F z).showKnot h q c

theorem finite_curvature (k : ℤ) :
    FiniteList fun m => IsConnected m.knot ∧ V.UnitVal (value m.showKnot.coefficients) ∧
      curvature m.showKnot.coefficients ≤ k := by
  obtain ⟨_,f,g⟩ := Listing.finite_curvature k
  apply finite_of_ambient f
  rintro m ⟨a,b,c⟩
  exact g m.showKnot a b c

theorem finite_jets (a b c : ℤ) (u : V.UnitVal a) :
    FiniteList fun m => IsConnected m.knot ∧ value m.showKnot.coefficients = a ∧
      linearTerm m.showKnot.coefficients = b ∧ quadraticTerm m.showKnot.coefficients = c := by
  obtain ⟨_,f,g⟩ := Listing.finite_jets a b c u
  apply finite_of_ambient f
  rintro m ⟨e,i,j,k⟩
  exact g m.showKnot e i j k

/-- The sublevel condition uses the tensor evaluation of a traced forest.
Neither a drawing budget nor a bound on the number of vertices is assumed. -/
theorem finite_connected (l : ℤ) :
    FiniteList fun m => IsConnected m.knot ∧
      ∃ (ρ : Raw.Marks) (z : Tree.Presentation) (p : Assembly.Picture z),
        Raw.Trace ρ m.showKnot.left.raw m.showKnot.right.raw p ∧ LMO.connected z ≤ (l:Rat) := by
  obtain ⟨_,f,g⟩ := Listing.finite_level l
  apply finite_of_ambient f
  rintro m ⟨h,_,_,p,r,b⟩
  obtain ⟨_,_,_,_,_,_,u,v,_⟩ := Assembly.main ⟨0,0⟩ ⟨0,0⟩ p
  rw [LMO.connected_eq (p.draw ⟨0,0⟩ ⟨0,0⟩).1.valid] at b
  exact g m.showKnot h r u v (Rat.intCast_le_intCast.mp b)

end Jones.Arborescent.Pillow.Geometry.Comparison
