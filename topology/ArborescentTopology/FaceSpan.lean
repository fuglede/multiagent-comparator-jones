import ArborescentTopology.FaceIndex

/-!
# Winding vectors of complementary regions generate all angular data
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

variable {ι : Type}

variable {α : Type}

variable (T : Ties A α) {f g : Boundary → Angle}

theorem Ties.span (a : q ∉ A) (b : ContinuousOn f A) :
    T.index f ∈ Submodule.span ℤ (Set.range (T.onComplement q)) := by
  let D := coords q '' A
  have d : IsCompact D := T.closed.isCompact.image_of_continuousOn (coords_on a)
  have e (x) (k : x ∈ A) : point q (coords q x) = x :=
    point_coords (fun v => a (v ▸ k))
  have v : ContinuousOn (f ∘ point q) D := by
    refine b.comp (point_open q).continuous.continuousOn ?_
    rintro _ ⟨x,k,rfl⟩
    rwa [e _ k]
  let M := Submodule.span ℤ (Set.range (T.onComplement q))
  let Z (h : Plane → Angle) := ContinuousOn h D ∧ T.index (h ∘ coords q) ∈ M
  have j {h : Plane → Angle} (w : ContinuousOn h D) : ContinuousOn (h ∘ coords q) A :=
    w.comp (coords_on a) (Set.mapsTo_image _ _)
  have t : Z (f ∘ point q) := by
    apply by_poles d v Z
    · intro u c
      refine ⟨(phase_quotient.continuous.comp c).continuousOn,?_⟩
      change T.index (phase ∘ (u ∘ coords q)) ∈ M
      rw [T.lifted (c.comp_continuousOn (coords_on a))]
      exact M.zero_mem
    · rintro h w s ⟨c,m⟩
      refine ⟨c.congr s.symm,?_⟩
      rw [← T.congr (j c) (g := w ∘ coords q) (fun x k => s (Set.mem_image_of_mem _ k))]
      exact m
    rintro h x n c o ⟨_,m⟩
    have r : ContinuousOn (fun y => arg (y-x)) D := by
      intro y u
      have l : y ≠ x := fun z => o (z ▸ u)
      exact ((arg_cont (sub_ne_zero.mpr l)).comp (f := fun z => z-x)
        (continuousAt_id.sub continuousAt_const)).continuousWithinAt
    refine ⟨c.add (r.zsmul n),?_⟩
    let p := point q x
    have nQ : p ≠ q := (plane q x).prop
    have nA : p ∉ A := fun u => o ⟨p,u,coords_point _ _⟩
    have l : T.index (wind q p) ∈ M := by
      rw [← T.finite_point nQ]
      exact Submodule.subset_span (Set.mem_range_self (f := T.onComplement q) ⟨p,nA⟩)
    have k : (fun y => arg (y-x)) ∘ coords q = wind q p := by
      funext y
      simp only [Function.comp_apply,wind,p,coords_point]
    change T.index ((h ∘ coords q) + n • ((fun y => arg (y-x)) ∘ coords q)) ∈ M
    rw [k,T.add (j c) ((wind_on a nA nQ).zsmul n),T.smul (wind_on a nA nQ)]
    exact M.add_mem m (M.smul_mem n l)
  have w : Set.EqOn f ((f ∘ point q) ∘ coords q) A := fun x k => (congrArg f (e x k)).symm
  rw [T.congr b w]
  exact t.2

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
