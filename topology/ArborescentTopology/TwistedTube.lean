import ArborescentTopology.PortDescent

/-!
# A circle bundle on a Möbius band with reversal of the fibre
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

namespace Twisted

/-- An interval bundle over the Klein bottle. The two sign changes
are the base reversal on the Möbius strip and the fibre reversal. -/
def glide (x : Band) : Band := (σ x.1,x.2.1 + phase 1,-x.2.2)

theorem twice : phase 1 + phase 1 = 0 := by
  rw [← show phase (1+1) = phase 1 + phase 1 from rfl,one_add_one_eq_two]
  exact AddCircle.coe_period _

theorem invol : Function.Involutive glide := by
  rintro ⟨s,t,v⟩
  simp [glide,add_assoc,twice]

theorem continuous_glide : Continuous glide :=
  (unitInterval.continuous_symm.comp continuous_fst).prodMk
    ((continuous_snd.fst.add continuous_const).prodMk continuous_snd.snd.neg)

def orbit (x y : Band) := x = y ∨ x = glide y

theorem equivalence : Equivalence orbit := by
  refine ⟨fun _ => .inl rfl,?_,?_⟩
  · rintro x y (rfl|rfl)
    · exact .inl rfl
    exact .inr (invol _).symm
  rintro x y z (rfl|rfl) h
  · exact h
  rcases h with rfl|rfl
  · exact .inr rfl
  exact .inl (invol _)

abbrev Total := Quot orbit
def project : Band → Total := Quot.mk _

theorem project_eq {x y} : project x = project y ↔ x = y ∨ x = glide y :=
  ⟨Quotient.exact (s := ⟨orbit,equivalence⟩),fun h => Quot.sound (r:=orbit) h⟩

instance : T2Space Total := by
  apply hausdorff (isQuotientMap_quot_mk (r := orbit))
  change IsClosed {z : Band × Band | project z.1 = project z.2}
  simp only [project_eq]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst (continuous_glide.comp continuous_snd))

theorem project_continuous : Continuous project := continuous_quot_mk

def port : Torus → Total := project ∘ base

theorem port_embedding : IsEmbedding port := by
  apply IsClosedEmbedding.isEmbedding
  apply (project_continuous.comp base_embedding.continuous).isClosedEmbedding
  intro x y h
  rcases project_eq.mp h with e|e
  · exact base_embedding.injective e
  have t := congrArg Prod.fst e
  simp [base,glide] at t

def twiceAround (a : Angle) := a + a

def axis (x : Band) := twiceAround x.2.1

theorem axis_glide (x) : axis (glide x) = axis x := by
  change x.2.1 + phase 1 + (x.2.1 + phase 1) = x.2.1 + x.2.1
  rw [add_add_add_comm,twice,add_zero]

def around : Total → Angle :=
  Quot.lift axis (by
    rintro a b (rfl|rfl)
    · rfl
    exact axis_glide _)

theorem around_continuous : Continuous around :=
  continuous_quot_lift _ (continuous_snd.fst.add continuous_snd.fst)

end Twisted

end Jones.Arborescent.Pillow.Geometry.Graph
