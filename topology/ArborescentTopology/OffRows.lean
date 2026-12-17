import ArborescentTopology.OffEdges

/-!
# Numbering the strips cut out by rational arcs on a square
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

open scoped Classical

variable {x : Tile} {i j : Bool}

variable {q p : ℤ}


def rise (q p : ℤ) (i : Bool) (x : Tile) : ℝ :=
  q * x.2.val - p * (if i then -x.1.val else x.1.val)

def row (q p : ℤ) (i : Bool) (x : Tile) : ℤ := ⌊rise q p i x⌋

theorem on_line (u : V.UnitVal p) {k : ℤ} (e : rise q p i x = k) :
    panel i x ∈ lines ⟨q,p⟩ := by
  refine ⟨⟨-p*k,0⟩,p*x.2.val,?_⟩
  have t : (p:ℝ)*(p:ℝ) = 1 := by rcases u with h|h <;> simp [h]
  have z : (p:ℝ) * x.2.val * q + ↑(-p*k) =
      (if i then -x.1.val else x.1.val) := by
    push_cast
    rw [← e,rise]
    linear_combination (if i then -x.1.val else x.1.val) * t
  have y : (p:ℝ) * x.2.val * p + ↑(0:ℤ) = x.2.val := by
    push_cast
    linear_combination x.2.val * t
  simp only [along,z,y]
  cases i <;> rfl

theorem row_near (u : V.UnitVal p) (e : panel i x ∉ lines ⟨q,p⟩) :
    ∀ᶠ y in 𝓝 x, row q p i y = row q p i x := by
  let k := row q p i x
  have l : (k:ℝ) < rise q p i x := lt_of_le_of_ne (Int.floor_le _) fun h =>
    e (on_line u h.symm)
  have c : Continuous (rise q p i) := by unfold rise;cases i <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> fun_prop
  filter_upwards [c.continuousAt.eventually (Ioo_mem_nhds l (Int.lt_floor_add_one _))]
    with y a
  exact Int.floor_eq_iff.mpr ⟨a.1.le,a.2⟩

theorem edge_tip (v : V) {z : Boundary} (h : z ∈ corners) : z ∈ lines v := by
  rw [← show lines ⟨0,0⟩ = corners from corners_lines] at h
  obtain ⟨k,t,rfl⟩ := h
  exact ⟨k,0,by simp [along]⟩

theorem row_ends (u : V.UnitVal p) (h : x ∉ tips)
    (k : x.2 = 0 ∨ x.2 = 1) :
    row q p false x = ⌊(q:ℝ)*x.2.val⌋ + (if p = 1 then -1 else 0) ∧
    row q p true x = ⌊(q:ℝ)*x.2.val⌋ + (if p = 1 then 0 else -1) := by
  have o : 0 < x.1.val := lt_of_le_of_ne x.1.prop.1 fun t =>
    h ⟨.inl (Subtype.ext t.symm),k⟩
  have m : x.1.val < 1 := lt_of_le_of_ne x.1.prop.2 fun t =>
    h ⟨.inr (Subtype.ext t),k⟩
  have v : ∃ t : ℤ, (q:ℝ)*x.2.val = t := by
    rcases k with l|l
    · exact ⟨0,by simp [l]⟩
    exact ⟨q,by simp [l]⟩
  obtain ⟨t,a⟩ := v
  have o' : (0 : ℝ) ≤ x.1.val := o.le
  have m' : x.1 < 1 := m
  rcases u with w|w <;> simp [row,rise,w,a,o',m'] <;>
    apply Int.floor_eq_iff.mpr <;> push_cast <;> constructor <;> linarith

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
