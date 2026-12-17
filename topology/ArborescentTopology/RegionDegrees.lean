import ArborescentTopology.SphereLog

/-!
# Independent winding classes from separate complementary regions
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

variable {ι : Type}

/-- Witnesses for distinct complementary regions. The point at
infinity lies in one additional region. -/
structure Regions (A : Set Boundary) (ι : Type) where
  infinity : Boundary
  outside : infinity ∉ A
  pt : ι → Boundary
  area : ι → Set Boundary
  inside : ∀ i, pt i ∈ area i
  off : ∀ i, pt i ∉ A
  open_area : ∀ i, IsOpen (area i)
  border : ∀ i, frontier (area i) ⊆ A
  far : ∀ i, infinity ∉ area i
  separate : ∀ i j, pt j ∈ area i → i = j

variable (R : Regions A ι)

def Regions.angle (i : ι) := wind R.infinity (R.pt i)

theorem Regions.on_set (i : ι) : ContinuousOn (R.angle i) A := by
  intro x a
  exact (wind_cont (p := R.pt i) (q := R.infinity) (x := x) (fun v => R.far i (v ▸ R.inside i))
    (fun v => R.outside (v ▸ a)) (fun v => R.off i (v ▸ a))).continuousWithinAt

theorem Regions.regular (i j : ι) (h : i ≠ j) : ContinuousOn (R.angle j) (R.area i) := by
  intro x a
  exact (wind_cont (p := R.pt j) (q := R.infinity) (x := x) (fun v => R.far j (v ▸ R.inside j))
    (fun v => R.far i (v ▸ a)) (fun v => h (R.separate _ _ (v ▸ a)))).continuousWithinAt

theorem Regions.punctured (i j : ι) :
    ContinuousOn (R.angle j) ({R.pt i}ᶜ ∩ _root_.closure (R.area i)) := by
  rintro x ⟨k,b⟩
  have v : x ∈ R.area i ∨ x ∈ A := or_iff_not_imp_left.mpr fun m =>
    R.border i (by rw [(R.open_area i).frontier_eq];exact ⟨b,m⟩)
  have off : x ≠ R.infinity := by
    rintro rfl
    exact v.elim (R.far i) R.outside
  have d : x ≠ R.pt j := by
    rintro rfl
    exact k (R.separate _ _ (v.resolve_right (R.off j)) ▸ rfl)
  exact (wind_cont (p := R.pt j) (q := R.infinity) (x := x) (fun v => R.far j (v ▸ R.inside j)) off d).continuousWithinAt

/-- Any integer combination that admits a real lift on the dividing
set has all coefficients zero. -/
theorem Regions.independent [Fintype ι] (k : ι → ℤ)
    (b : ∃ g : Boundary → ℝ, Continuous g ∧
      ∀ x ∈ A, phase (g x) = ∑ i, k i • R.angle i x) (i : ι) : k i = 0 := by
  classical
  obtain ⟨u,c,e⟩ := b
  let f (z : Boundary) := ∑ j, k j • R.angle j z
  let g := (R.area i).piecewise f (phase ∘ u)
  have a : ContinuousOn g {R.pt i}ᶜ := by
    refine ContinuousOn.piecewise (fun z m => (e z (R.border i m.2)).symm) ?_
      (phase_quotient.continuous.comp c).continuousOn
    exact continuousOn_finsetSum _ (fun j _ => (R.punctured i j).zsmul (k j))
  obtain ⟨w,d,l⟩ := puncture_log a
  let s := Finset.univ.erase i
  let r (z : Boundary) := ∑ j ∈ s, k j • R.angle j z
  have t : ContinuousOn r (R.area i) :=
    continuousOn_finsetSum _ (fun j h => (R.regular i j (Finset.mem_erase.mp h).1.symm).zsmul _)
  have v : R.pt i ≠ R.infinity := fun m => R.far i (m ▸ R.inside i)
  refine local_degree (f := r) v ?_ d ?_
  · filter_upwards [(R.open_area i).mem_nhds (R.inside i)] with z m
    exact t.continuousAt ((R.open_area i).mem_nhds m)
  filter_upwards [(R.open_area i).mem_nhds (R.inside i)] with z m h
  rw [l z h,show g z = f z from Set.piecewise_eq_of_mem _ _ _ m]
  exact (Finset.add_sum_erase _ (fun j => k j • R.angle j z) (Finset.mem_univ i)).symm

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
