import ArborescentTopology.UnionSew

/-!
# Rational degree zero and degree one cohomology and induced operators
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def constants (X : Type) [TopologicalSpace X] : Submodule ℚ (X → ℚ) where
  carrier := {u | ∀ x, ∀ᶠ y in 𝓝 x, u y = u x}
  add_mem' a b x := ((a x).and (b x)).mono fun _ e => congrArg₂ (·+·) e.1 e.2
  zero_mem' _ := Eventually.of_forall fun _ => rfl
  smul_mem' r _ a x := (a x).mono fun _ e => congrArg (r • ·) e

abbrev H0 (X : Type) [TopologicalSpace X] := ↥(constants X)

theorem local_value (u : H0 X) (x : X) : ∀ᶠ y in 𝓝 x, u.val y = u.val x := u.prop x

def onZero {f : X → Y} (k : Continuous f) : H0 Y →ₗ[ℚ] H0 X where
  toFun u := ⟨u.val ∘ f,fun x => k.continuousAt.eventually (local_value u (f x))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem scalar_potential {c : Cochain X ℚ} {u : X → ℚ} (h : Potential c u) (k : ℚ) :
    Potential (k • c) (k • u) := fun x => (h x).map (LinearMap.lsmul ℚ ℚ k).toAddMonoidHom

theorem zero_exact : Exact (0 : Cochain X ℚ) :=
  ⟨0,fun _ => Eventually.of_forall fun _ => by simp⟩

def cycles (X : Type) [TopologicalSpace X] : Submodule ℚ (Cochain X ℚ) where
  carrier := {c | Closed c}
  add_mem' a b := Closed.add a b
  zero_mem' := zero_exact.closed
  smul_mem' k _ a := Closed.map a (LinearMap.lsmul ℚ ℚ k).toAddMonoidHom

abbrev Cycles (X : Type) [TopologicalSpace X] := ↥(cycles X)

theorem is_cycle (a : Cycles X) : Closed a.val := a.prop

def boundaries (X : Type) [TopologicalSpace X] : Submodule ℚ (Cycles X) where
  carrier := {c | Exact c.val}
  add_mem' a b := Exact.add a b
  zero_mem' := zero_exact
  smul_mem' k _ a := by
    obtain ⟨_,u⟩ := a
    exact ⟨_,scalar_potential u k⟩

abbrev H1 (X : Type) [TopologicalSpace X] := Cycles X ⧸ boundaries X
abbrev cls (a : Cycles X) : H1 X := Submodule.Quotient.mk a

theorem cls_zero (a : Cycles X) : cls a = 0 ↔ Exact a.val :=
  Submodule.Quotient.mk_eq_zero (boundaries X)

theorem cls_eq (a b : Cycles X) : cls a = cls b ↔ Exact (a.val-b.val) :=
  Submodule.Quotient.eq (boundaries X)

theorem represent (a : H1 X) : ∃ c : Cycles X, cls c = a :=
  Submodule.Quotient.induction_on _ a fun c => ⟨c,rfl⟩

def restrictCycles {f : X → Y} (t : Continuous f) : Cycles Y →ₗ[ℚ] Cycles X where
  toFun a := ⟨pull a.val f,(is_cycle a).pullback t⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def onOne {f : X → Y} (t : Continuous f) : H1 Y →ₗ[ℚ] H1 X :=
  (boundaries Y).mapQ (boundaries X) (restrictCycles t) fun _ p => Exact.pullback p t

theorem on_class {f : X → Y} (t : Continuous f) (a : Cycles Y) :
    onOne t (cls a) = cls (restrictCycles t a) := rfl

theorem pull_class {f : X → Y} (t : Continuous f) (a : Cycles Y) (b : Cycles X) :
    onOne t (cls a) = cls b ↔ Exact (pull a.val f - b.val) :=
  cls_eq _ _

theorem on_comp {f : X → Y} {g : Y → Z} (t : Continuous f) (u : Continuous g) (a : H1 Z) :
    onOne t (onOne u a) = onOne (u.comp t) a := by
  obtain ⟨b,rfl⟩ := represent a
  rfl

theorem one_trivial (h : ∀ c : Cochain X ℚ, Closed c → Exact c) : Subsingleton (H1 X) := by
  constructor
  intro u v
  obtain ⟨a,rfl⟩ := represent u
  obtain ⟨b,rfl⟩ := represent v
  exact (cls_eq a b).mpr (h _ ((is_cycle a).sub (is_cycle b)))

end Jones.Arborescent.Pillow.Geometry.Alexander
