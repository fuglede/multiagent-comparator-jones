import ArborescentTopology.AllCharacters
import ArborescentTopology.AbelianImports

/-!
# Natural change of coefficients and the abelianization of the fundamental group
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

variable {X G H : Type} [TopologicalSpace X] [AddCommGroup G] [AddCommGroup H]
variable {c : Cochain X G} {x y : X}

def change (f : G →+ H) (c : Cochain X G) : Cochain X H := fun u v => f (c u v)

theorem PotentialAt.map {F : X → G} (h : PotentialAt c F x) (f : G →+ H) :
    PotentialAt (change f c) (f ∘ F) x := by
  filter_upwards [h] with y e
  rw [change,e,map_sub]
  rfl

theorem Closed.map (h : Closed c) (f : G →+ H) : Closed (change f c) := by
  intro u
  obtain ⟨F,u⟩ := h u
  exact ⟨_,u.mono fun _ k => k.map f⟩

theorem integral_map (h : Closed c) (f : G →+ H) (p : Route x y) :
    integral (h.map f) p = f (integral h p) := by
  induction p using _root_.Path.Homotopic.Quotient.ind with
  | mk p =>
    obtain ⟨F,t⟩ := h.path p
    have u : Potential (pull (change f c) p) (f ∘ F) := fun v => (t v).map f
    rw [integrate (h.map f) p u,integrate h p t,map_sub];rfl

omit [TopologicalSpace X] in
theorem Traces.map {i : Torus → X} {v : V} {a : G} (h : Traces i v c a) (f : G →+ H) :
    Traces i v (change f c) (f a) := by
  obtain ⟨F,t,m⟩ := h
  refine ⟨f ∘ F,fun z => (t z).map f,?_⟩
  intro z k
  simp only [Function.comp_apply,m,map_add,map_zsmul,map_neg]

abbrev First (X : Type) [TopologicalSpace X] (x : X) :=
  Additive (Group.Abelianization (FundamentalGroup X x))

def evaluate (h : Closed c) (x : X) : First X x →+ G :=
  MonoidHom.toAdditiveLeft (Group.Abelianization.lift (character h x))

def classOf (p : FundamentalGroup X x) : First X x := .ofMul (Group.Abelianization.of p)

theorem class_onto (x : X) : Function.Surjective (classOf (x := x)) := by
  intro a
  obtain ⟨p,h⟩ := Group.Abelianization.surjective_of _ a.toMul
  exact ⟨p,congrArg Additive.ofMul h⟩

theorem evaluate_class (h : Closed c) (p : FundamentalGroup X x) :
    evaluate h x (classOf p) = integral h p.toPath :=
  congrArg Multiplicative.toAdd (Group.Abelianization.lift_apply_of (character h x) p)

theorem evaluate_map (h : Closed c) (f : G →+ H) (x : X) :
    evaluate (h.map f) x = f.comp (evaluate h x) := by
  apply AddMonoidHom.ext
  intro a
  obtain ⟨p,rfl⟩ := class_onto x a
  rw [AddMonoidHom.comp_apply,evaluate_class,evaluate_class,integral_map]

variable [LocallyPathConnectedSpace X] [PathConnectedSpace X]

theorem same_evaluation {d : Cochain X G} (h : Closed c) (k : Closed d) (x : X) :
    Exact (c-d) ↔ evaluate h x = evaluate k x := by
  rw [same_character h k x]
  exact MonoidHom.toAdditiveLeft.injective.comp Group.Abelianization.lift.injective |>.eq_iff.symm

theorem Small.all_evaluations (s : Small X) (x : X) (f : First X x →+ G) :
    ∃ c : Cochain X G, ∃ h : Closed c, evaluate h x = f := by
  let φ := (AddMonoidHom.toMultiplicativeRight f).comp Group.Abelianization.of
  obtain ⟨c,h,t⟩ := s.all_characters φ
  refine ⟨c,h,AddMonoidHom.ext fun a => ?_⟩
  obtain ⟨p,rfl⟩ := class_onto x a
  rw [evaluate_class]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun t p)

end Jones.Arborescent.Pillow.Geometry.Periods
