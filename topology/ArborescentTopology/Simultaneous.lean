import ArborescentTopology.Gluing
import ArborescentTopology.Sphere

/-!
# Simultaneous changes on all marked collars

An index labels a boundary component. It stays fixed even if the
drawing permutes the four points of that component. No compatibility
between maps on different components is needed.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open Topology unitInterval Gluing

structure Box where
  target : M.Marking
  replacement : M.Drawing
  realizes : replacement.realizes Path.S Path.T target

namespace Box

variable {J : Type} [TopologicalSpace J] [DiscreteTopology J] (D : J → Box)

private theorem component_continuous (f : J → I → Boundary → Boundary)
    (h : ∀ i, Continuous (fun z : I × Boundary => f i z.1 z.2)) :
    Continuous (fun z : I × J × Boundary => (z.2.1, f z.2.1 z.1 z.2.2)) := by
  have c : Continuous (fun z : J × I × Boundary => f z.1 z.2.1 z.2.2) :=
    continuous_prod_of_discrete_left.mpr h
  exact continuous_snd.fst.prodMk
    (c.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)))

def family : Isotopy (J × Boundary) where
  atTime t := {
    toFun := fun z => (z.1, (drawing (D z.1).replacement).atTime t z.2)
    invFun := fun z => (z.1, ((drawing (D z.1).replacement).atTime t).symm z.2)
    left_inv := fun z => by simp
    right_inv := fun z => by simp
    continuous_toFun := (component_continuous
      (fun i s => (drawing (D i).replacement).atTime s)
      (fun i => (drawing (D i).replacement).forward)).comp
        (continuous_const.prodMk continuous_id)
    continuous_invFun := (component_continuous
      (fun i s => ((drawing (D i).replacement).atTime s).symm)
      (fun i => (drawing (D i).replacement).backward)).comp
        (continuous_const.prodMk continuous_id) }
  forward := component_continuous (fun i s => (drawing (D i).replacement).atTime s)
    (fun i => (drawing (D i).replacement).forward)
  backward := component_continuous (fun i s => ((drawing (D i).replacement).atTime s).symm)
    (fun i => (drawing (D i).replacement).backward)

def before (z : J × Boundary) := (z.1, onSphere (D z.1).target z.2)

def after (z : J × Boundary) :=
  (z.1, Path.drawing periods 1 (D z.1).replacement z.2)

theorem family_start : initial (family D) = before D := by
  funext z
  exact Prod.ext rfl (starts_at (D z.1).realizes z.2)

theorem family_end : finalMap (family D) = after D := rfl

theorem family_marks (j : J) (c : Bool × Bool) (t : I) :
    (family D).atTime t (j, mark c) = (family D).atTime 0 (j, mark c) :=
  Prod.ext rfl (drawing_marked (D j).replacement
    ((marked_iff _).mpr ⟨c, rfl⟩) t)

/-- Interpolate in every collar at once. The endpoint homeomorphism
preserves the parametrization of the four connecting strands and is
literally the identity on the outer pieces, including any tangles there. -/
theorem simultaneous {L R : Type} [TopologicalSpace L] [TopologicalSpace R]
    (a : J × Boundary → L) (b : J × Boundary → R) :
    ∃ e : Joined a b (before D) ≃ₜ Joined a b (after D),
      (∀ x, e (left a b (before D) x) = left a b (after D) x) ∧
      (∀ y, e (right a b (before D) y) = right a b (after D) y) ∧
      ∀ j c t, e (middle a b (before D) (t, j, mark c)) =
        middle a b (after D) (t, j, mark c) := by
  rw [← family_start D, ← family_end D]
  obtain ⟨l, r, _⟩ := reglue_on_parts a b (family D)
  exact ⟨reglue a b (family D), l, r,
    fun j c t => reglue_on_strand a b (family D) (family_marks D j c) t⟩

end Box

end Jones.Arborescent.Pillow.Geometry
