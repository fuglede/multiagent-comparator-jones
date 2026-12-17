import ArborescentTopology.OffUnion

/-!
# Pulling back and comparing transports on complements
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Holonomy Graph
open Periods (pull Cochain nearby)

namespace Coloring

variable {X Y Z W G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [Group G]

variable {A B : Set X} {c d e : Cochain X G} {f : X → G}

def Trivial (A : Set X) (c : Cochain X G) (f : X → G) :=
  ∀ x ∉ A, PrimitiveAt c f x

omit [Group G] in
theorem Match.refl (A : Set X) (c : Cochain X G) : Match A c c :=
  fun _ _ => Eventually.of_forall fun _ => rfl

omit [Group G] in
theorem Match.symm (a : Match A c d) : Match A d c :=
  fun x k => (a x k).mono fun _ t => t.symm

omit [Group G] in
theorem Match.trans (a : Match A c d) (b : Match A d e) : Match A c e := by
  intro x k
  filter_upwards [a x k,b x k] with y j l
  exact j.trans l

omit [Group G] in
theorem Match.restrict (a : Match A c d) {i : Y → X} (b : Continuous i)
    {U : Set Y} (p : ∀ y, y ∉ U → i y ∉ A) : Match U (pull c i) (pull d i) :=
  fun y k => b.continuousAt.eventually (a _ (p y k))

theorem Trivial.restrict (a : Trivial A c f) {i : Y → X} (b : Continuous i)
    {U : Set Y} (p : ∀ y, y ∉ U → i y ∉ A) : Trivial U (pull c i) (f ∘ i) :=
  fun y k => (a _ (p y k)).pullback b.continuousAt rfl

theorem Away.restrict (a : Away A c) {i : Y → X} (b : Continuous i)
    {U : Set Y} (p : ∀ y, y ∉ U → i y ∉ A) : Away U (pull c i) := by
  intro y k
  obtain ⟨g,t⟩ := a _ (p y k)
  exact ⟨g ∘ i,(b.continuousAt.eventually t).mono
    (fun _ q => q.pullback b.continuousAt rfl)⟩

theorem Trivial.of_match (a : Trivial A c f) (b : Match A c d) :
    Trivial A d f := by
  intro x k
  filter_upwards [a x k,b x k] with y j l
  rw [← l,j]

theorem Trivial.unique {g : X → G} (a : Trivial A c f) (b : Trivial A d g)
    (r : ∀ x ∉ A, ∃ t, ∀ᶠ y in 𝓝 x, f y = g y * t) : Match A c d := by
  intro x k
  obtain ⟨t,h⟩ := r x k
  filter_upwards [a x k,b x k,h] with y j l p
  apply mul_right_cancel (b := f x)
  rw [j,p,← l,mul_assoc,← h.self_of_nhds]

def coboundary (f : X → G) : Cochain X G := fun x y => f y * (f x)⁻¹

theorem exact_at (f : X → G) (x : X) : PrimitiveAt (coboundary f) f x :=
  Eventually.of_forall fun _ => inv_mul_cancel_right _ _

theorem exact_away (f : X → G) (A : Set X) : Away A (coboundary f) :=
  fun _ _ => ⟨f,Eventually.of_forall (exact_at f)⟩

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
