import ArborescentTopology.ShrinkTree

/-!
# Closed square grids at an arbitrary positive scale
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set

abbrev Index := ℤ × ℤ

def strip (r : ℝ) (i : ℤ) := Icc (i*r) ((i+1:ℝ)*r)
def middle (r : ℝ) (i : ℤ) := Ioo (i*r) ((i+1:ℝ)*r)
def tile (r : ℝ) (i : Index) := strip r i.1 ×ˢ strip r i.2
def core (r : ℝ) (i : Index) := middle r i.1 ×ˢ middle r i.2
def Tiled (r : ℝ) (H : Set Plane) := ∀ x ∈ H, ∃ i, x ∈ tile r i ∧ tile r i ⊆ H

variable {r x : ℝ} {a b : ℤ} {i j : Index} {H : Set Plane}

theorem strip_lt (d : 0 < r) (i : ℤ) : (i:ℝ)*r < (i+1:ℝ)*r :=
  mul_lt_mul_of_pos_right (lt_add_one _) d

theorem on_grid (d : 0 < r) (x : ℝ) : ∃ a : ℤ, x ∈ strip r a :=
  ⟨⌊x/r⌋,(le_div_iff₀ d).mp (Int.floor_le _),(div_le_iff₀ d).mp (Int.lt_floor_add_one _).le⟩

theorem tile_at (d : 0 < r) (x : Plane) : ∃ i, x ∈ tile r i := by
  obtain ⟨a,p⟩ := on_grid d x.1
  obtain ⟨b,q⟩ := on_grid d x.2
  exact ⟨(a,b),p,q⟩

theorem strip_lt_le (d : 0 < r) (h : a < b) : ((a:ℝ)+1)*r ≤ b*r :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_of_lt h) d.le

theorem strip_unique (d : 0 < r) (v : x ∈ middle r a) (w : x ∈ strip r b) : a = b := by
  rcases lt_trichotomy a b with l|l|l
  · exact (v.2.not_ge ((strip_lt_le d l).trans w.1)).elim
  · exact l
  exact (v.1.not_ge (w.2.trans (strip_lt_le d l))).elim

theorem strip_three (d : 0 < r) {c : ℤ}
    (l : x ∈ strip r a) (m : x ∈ strip r b) (n : x ∈ strip r c) :
    a = b ∨ a = c ∨ b = c := by
  have t {p q : ℤ} (u : x ∈ strip r p) (v : x ∈ strip r q) : p ≤ q+1 := by
    have := (mul_le_mul_iff_left₀ d).mp (u.1.trans v.2)
    exact_mod_cast this
  have := t l m
  have := t m l
  have := t l n
  have := t n l
  have := t n m
  have := t m n
  omega

theorem tile_unique (d : 0 < r) {x} (u : x ∈ core r i) (v : x ∈ tile r j) : i = j :=
  Prod.ext (strip_unique d u.1 v.1) (strip_unique d u.2 v.2)

theorem core_open (r i) : IsOpen (core r i) := isOpen_Ioo.prod isOpen_Ioo

theorem core_connected (d : 0 < r) (i : Index) : IsConnected (core r i) :=
  (isConnected_Ioo (strip_lt d _)).prod (isConnected_Ioo (strip_lt d _))

theorem closure_core (d : 0 < r) (i : Index) : closure (core r i) = tile r i := by
  unfold core middle tile strip
  rw [closure_prod_eq,closure_Ioo (strip_lt d _).ne,closure_Ioo (strip_lt d _).ne]

theorem tile_rect (r i) : Rect (tile r i) := ⟨_,_,_,_,rfl⟩

theorem tile_inside (d : 0 < r) (i : Index) : (interior (tile r i)).Nonempty :=
  (core_connected d i).nonempty.mono ((core_open r i).subset_interior_iff.mpr
    (by rw [← closure_core d];exact subset_closure))

theorem tile_dist {x y : Plane} (u : x ∈ tile r i) (w : y ∈ tile r i) : dist x y ≤ r := by
  have k {a x y} (s : x ∈ strip r a) (t : y ∈ strip r a) : dist x y ≤ r := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [s.1,s.2,t.1,t.2]
  rw [Prod.dist_eq]
  exact max_le (k u.1 w.1) (k u.2 w.2)

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
