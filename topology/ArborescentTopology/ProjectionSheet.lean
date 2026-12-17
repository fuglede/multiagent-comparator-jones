import ArborescentTopology.LocalInverse

/-!
# The two open face charts on the projection sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch

variable {K : Set RoundThree} {n : ℕ}

namespace LocalCrossing

def side (t : ℝ) : Set Boundary := {x | 0 ≤ (direction x).val.2 * t}

def read (x : Boundary) := (direction x).val.1

theorem read_cont : Continuous read := direction_continuous.subtype_val.fst

theorem side_compact (t : ℝ) : IsCompact (side t) :=
  (isClosed_le continuous_const (direction_continuous.subtype_val.snd.mul continuous_const)).isCompact

theorem side_inj {t : ℝ} (h : t ≠ 0) : Set.InjOn read (side t) := by
  intro x a y b e
  have l := (direction x).prop
  have r := (direction y).prop
  unfold gauge at l r
  change (direction x).val.1 = (direction y).val.1 at e
  rw [e] at l
  have u := add_left_cancel (l.trans r.symm)
  have m : (direction x).val.2 = (direction y).val.2 := by
    apply mul_right_cancel₀ h
    rw [← abs_of_nonneg (show 0 ≤ (direction x).val.2 * t from a),
      ← abs_of_nonneg (show 0 ≤ (direction y).val.2 * t from b),abs_mul,abs_mul,u]
  exact double_square.choose.injective (Subtype.ext (Prod.ext e m))

def weight (x : Plane) := max |x.1| |x.2|

theorem chart_image {t} (x : Plane) (h : weight x < 1) :
    x ∈ read '' side t := by
  let s := 1 - weight x
  have v : 0 ≤ s := (sub_pos.mpr h).le
  let y := if 0 ≤ t then s else -s
  have b : |y| = s := by unfold y;split <;> simp [abs_of_nonneg v]
  have d : 0 ≤ y*t := by
    unfold y
    split
    · exact mul_nonneg v ‹_›
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr v) (not_le.mp ‹_›).le
  let p : Pyramid := ⟨(x,y),by change weight x + |y| = 1;rw [b];unfold s;ring⟩
  obtain ⟨q,e⟩ := double_square.choose.surjective p
  have m : direction q = p := e
  exact ⟨q,show 0 ≤ (direction q).val.2 * t by rw [m];exact d,by rw [read,m]⟩

theorem chart (z : Boundary) (h : (direction z).val.2 ≠ 0) :
    ∃ g : Plane → Boundary, (∀ x ∈ side (direction z).val.2, g (read x) = x) ∧
      ∀ᶠ u in 𝓝 (read z), read (g u) = u ∧ map g (𝓝 u) = 𝓝 (g u) := by
  apply invert read_cont (side_compact _) (side_inj h)
  · have o : IsOpen {w | 0 < (direction w).val.2 * (direction z).val.2} := isOpen_lt
      continuous_const (direction_continuous.subtype_val.snd.mul continuous_const)
    exact mem_of_superset (o.mem_nhds (x := z) (mul_self_pos.mpr h))
      (fun w b => le_of_lt (show 0 < (direction w).val.2 * (direction z).val.2 from b))
  have c : Continuous weight := by unfold weight;fun_prop
  have b : weight (read z) < 1 := by
    have v : weight (read z) + |(direction z).val.2| = 1 := (direction z).prop
    linarith [abs_pos.mpr h]
  exact mem_of_superset ((isOpen_lt c continuous_const).mem_nhds b) (fun x a => chart_image x a)

end LocalCrossing

end Jones.Arborescent.Pillow.Geometry.Screen
