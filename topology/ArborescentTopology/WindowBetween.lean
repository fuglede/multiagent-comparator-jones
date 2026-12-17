import ArborescentTopology.WindowLegs

/-!
# Every visit between two lifted interior visits belongs to the same block
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

variable {N : ℕ} {P Q : Index N → Space} {i j : Index N} {t u : I} {d : ℝ}

open Screen.Bracket Screen.Bracket.Model

variable {S : Set Bool} {b : Bool}

variable {s : Axis} {C : Index N → Space} {ρ : ℝ} {n : ℕ} {k l : Index N}

variable {W V : Set (Index N)} {a : Cell N} {c f : Cell N → Bool} {L : List (Cell N)}

variable {x y z : Cross P S × Bool} {r : ℝ} {a₁ a₂ a₃ : ℤ}

variable [NeZero N] {D : ℝ}

theorem Gathered.between (g : Gathered (window i r) P) (p : Generic P)
    (b : BothIn (window i r) x) (c : BothIn (window i r) z)
    (u : a₁ ∈ Icc (-(radius N r)) (radius N r)) (h : add i a₁ = atIndex x)
    (v : a₃ ∈ Icc (-(radius N r)) (radius N r)) (w : add i a₃ = atIndex z)
    (e : add i a₂ = atIndex y)
    (l : (a₁:ℝ) + offset x ≤ (a₂:ℝ) + offset y)
    (m : (a₂:ℝ) + offset y ≤ (a₃:ℝ) + offset z) : BothIn (window i r) y := by
  obtain ⟨le,t⟩ := offset_order l
  obtain ⟨ge,d⟩ := offset_order m
  rw [mem_Icc] at u v
  have a : atIndex y ∈ window i r :=
    mem_window.mpr ⟨a₂,by rw [mem_Icc];omega,e⟩
  have near (k) (j : a₁ ≤ k) (s : k ≤ a₃) : add i k ∈ window i r :=
    mem_window.mpr ⟨k,by rw [mem_Icc];omega,rfl⟩
  cases q : y.2
  · rcases ge.eq_or_lt with o|o
    · exact g.1.horizontal p c q (by rw [← e,← w,o]) (d o)
    have f : succ (atIndex y) ∈ window i r := by
      rw [← e,succ,index_add]
      exact near _ (by omega) (by omega)
    rw [atIndex,q] at a f
    exact ⟨a,g.1.middle a f y.1.prop.2.2.1⟩
  rcases le.eq_or_lt with o|o
  · exact g.2.vertical p b q (by rw [← e,← h,o]) (t o)
  have f : pred (atIndex y) ∈ window i r := by
    rw [← e,pred,index_add]
    exact near _ (by omega) (by omega)
  rw [atIndex,q] at a f
  exact ⟨g.2.middle f a y.1.prop.2.2.2,a⟩

def PositionIn (i : Index N) (r : ℝ) (x : Cross P S × Bool) (D : ℝ) :=
  ∃ a : ℤ, a ∈ Icc (-(radius N r)) (radius N r) ∧ add i a = atIndex x ∧
    D = ((a:ℝ) + offset x) * width N

theorem BothIn.position (h : BothIn (window i r) x) : ∃ D, PositionIn i r x D := by
  obtain ⟨a,t,e⟩ := mem_window.mp h.index
  exact ⟨_,a,t,e,rfl⟩

theorem PositionIn.value (h : PositionIn i r x D) : visit x = shift (loc i) D := by
  obtain ⟨_,_,e,rfl⟩ := h
  exact offset_value e

theorem PositionIn.bound (h : PositionIn i r x D) (s : r + width N < 1) :
    D ∈ Ioo (-1:ℝ) 1 := by
  obtain ⟨a,t,_,rfl⟩ := h
  have e := mem_radius.mpr t
  rw [add_mul]
  have b := mul_lt_mul_of_pos_right (offset_size x).1 (width_pos N)
  have d := mul_lt_mul_of_pos_right (offset_size x).2 (width_pos N)
  constructor <;> linarith [width_pos N,e.1,e.2]

theorem Gathered.interval (g : Gathered (window i r) P) (p : Generic P)
    (b : BothIn (window i r) x) (c : BothIn (window i r) z) {u v : ℝ}
    (j : PositionIn i r x u) (k : PositionIn i r z v) (a : D ∈ Ioc u v)
    (e : visit y = shift (loc i) D) : BothIn (window i r) y := by
  obtain ⟨_,l,h,rfl⟩ := j
  obtain ⟨_,m,w,rfl⟩ := k
  obtain ⟨_,d,rfl⟩ := offset_lift e
  exact g.between p b c l h m w d
    ((mul_le_mul_iff_left₀ (width_pos N)).mp a.1.le)
    ((mul_le_mul_iff_left₀ (width_pos N)).mp a.2)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
