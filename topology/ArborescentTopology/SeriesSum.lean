import ArborescentTopology.SphereSum
import ArborescentTopology.SeriesCover

/-!
# Iterating the sphere cut for every choice of hands
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Graph Patch Examples

variable {K L M : Set RoundThree}

theorem KnotSum.sphere (h : KnotSum K L M) :
    ∃ p : Round → RoundThree, IsEmbedding p ∧ (Set.range p ∩ K).ncard = 2 := by
  obtain ⟨W,U,_,_,P,Q,f,g,_,_,j,_,rfl⟩ := h
  let p := f ∘ P.edge ∘ shellRound
  have t : IsEmbedding p := j.left.comp (P.sphere.comp shellRound.isEmbedding)
  let a := f ∘ P.strand
  have e : Set.range p ∩ (Set.range a ∪ Set.range (g ∘ Q.strand)) = {a 0,a 1} := by
    ext x
    constructor
    · rintro ⟨⟨z,rfl⟩,h⟩
      have u : ∃ s, (shellRound z).val = axis s := by
        rcases h with ⟨s,v⟩|⟨s,v⟩
        · exact ⟨s,(P.proper _ _).mp (j.left.injective v.symm)⟩
        exact ⟨s,(Q.proper _ _).mp (j.right.injective
          ((j.touch (shellRound z)).symm.trans v.symm))⟩
      obtain ⟨s,v⟩ := u
      have r : p z = a s := congrArg f ((P.proper _ _).mpr v)
      have k := (axis_skin s).mp (v ▸ (shellRound z).prop)
      rcases k with rfl|rfl
      · exact .inl r
      exact .inr r
    have d (s : I) (l : EndPoint s) : a s ∈ Set.range p ∩
        (Set.range a ∪ Set.range (g ∘ Q.strand)) := by
      let z : Shell := ⟨_,(axis_skin s).mpr l⟩
      obtain ⟨x,rfl'⟩ := shellRound.surjective z
      exact ⟨⟨x,congrArg f ((P.proper _ _).mpr (congrArg Subtype.val rfl'))⟩,.inl ⟨s,rfl⟩⟩
    rintro (rfl|rfl)
    · exact d _ (.inl rfl)
    exact d _ (.inr rfl)
  refine ⟨_,t,e ▸ ?_⟩
  exact Set.ncard_pair (fun u => zero_ne_one (P.arc.injective (j.left.injective u)))

/-- The order of the actual summands is the order of the input list.
The final hand is recorded separately as in `Examples.series`. -/
def Chain (b : Bool) : List Bool → Set RoundThree → Prop
  | [], K => ∃ E : Realization (piece (hand b)).cover.port verticalChart, E.knot = K
  | c::cs, K => ∃ (E : Realization (piece (hand c)).cover.port verticalChart), ∃ L,
      Chain b cs L ∧ KnotSum K E.knot L

theorem series_sum (b : Bool) (cs : List Bool)
    (G : Realization (piece (series b cs)).cover.port verticalChart) :
    Chain b cs G.knot := by
  induction cs with
  | nil => exact ⟨G,rfl⟩
  | cons c cs h =>
    obtain ⟨E⟩ := vertical_exterior (Examples.single c)
    obtain ⟨F⟩ := vertical_exterior (good b cs)
    exact ⟨E,_,h F,connected_sum (C := (piece (hand c)).cover)
      (D := (piece (series b cs)).cover) G E F⟩

theorem family_sum {n p : ℕ} (a : 0 < n) (b : p ≤ n) :
    ∃ E : Realization (piece (FamilyPoly.input n p)).cover.port verticalChart,
      Chain (FamilyPoly.lastHand p) (FamilyPoly.hands n p) E.knot ∧
      (FamilyPoly.hands n p).length + 1 = n ∧
      Alexander.HasCoefficient (piece (FamilyPoly.input n p)).X n := by
  obtain ⟨_,_,u,⟨E⟩⟩ := left_data (inputs a b)
  rw [Int.cast_natCast] at u
  exact ⟨E,series_sum _ _ E,FamilyPoly.count a b,u⟩

end Jones.Arborescent.Pillow.Geometry.Direct
