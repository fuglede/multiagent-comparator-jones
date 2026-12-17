import ArborescentTopology.BasePeriods

/-!
# Mod-two periods from a connected double cover and the real projective plane
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Periods

theorem double_obstruction {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] [T2Space B]
    {q : X → B} {τ : X → X} (h : BranchMap q τ ∅) : ¬Vanishing B := by
  let C := Comparison.colors h
  have t : Closed C.c := fun _ => C.local_potential (by simp)
  have k : Potential (pull C.c q) C.label := fun x => C.records x (by simp)
  intro j
  obtain ⟨u,b⟩ := j t
  obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
  have z := k.unique (b.pullback h.quotient.continuous) x (τ x)
  rw [Function.comp_apply,Function.comp_apply,h.over,sub_self] at z
  exact (show q x ∉ (∅ : Set B) by simp)
    ((h.fixed x).mpr (C.separate (h.over x) (sub_eq_zero.mp z)))

namespace Projective

def antipode (x : Round) : Round :=
  ⟨-x.val,by simpa [squares] using x.prop⟩

theorem continuous_antipode : Continuous antipode :=
  continuous_subtype_val.neg.subtype_mk _

theorem invol : Function.Involutive antipode :=
  fun x => Subtype.ext (neg_neg x.val)

theorem free (x) : antipode x ≠ x := by
  intro t
  have k : -x.val = x.val := congrArg Subtype.val t
  simp only [Prod.ext_iff,Prod.fst_neg,Prod.snd_neg] at k
  have h := x.prop
  rw [squares,show x.val.1.1 = 0 by linarith [k.1.1],
    show x.val.1.2 = 0 by linarith [k.1.2],show x.val.2 = 0 by linarith [k.2]] at h
  norm_num at h

def orbit (x y : Round) := x = y ∨ x = antipode y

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

abbrev Surface := Quot orbit
def project : Round → Surface := Quot.mk _

theorem project_eq {x y} : project x = project y ↔ x = y ∨ x = antipode y :=
  ⟨Quotient.exact (s := ⟨orbit,equivalence⟩),fun h => Quot.sound (r:=orbit) h⟩

local instance : CompactSpace Round := sphere.compactSpace

instance : T2Space Surface := by
  apply hausdorff (isQuotientMap_quot_mk (r := orbit))
  change IsClosed {z : Round × Round | project z.1 = project z.2}
  simp only [project_eq]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst (continuous_antipode.comp continuous_snd))

theorem double : BranchMap project antipode ∅ :=
  ⟨isQuotientMap_quot_mk,continuous_antipode,invol,fun _ _ => project_eq,fun x =>
    ⟨fun h => h.elim,fun h => (free x h).elim⟩⟩

theorem nonzero : ¬Vanishing Surface := by
  have : ConnectedSpace Boundary := forget_onto.connectedSpace forget_continuous
  have : ConnectedSpace Round := sphere.surjective.connectedSpace sphere.continuous
  exact double_obstruction double

end Projective

end Jones.Arborescent.Pillow.Geometry.Graph
