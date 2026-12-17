import ArborescentTopology.TrailBypass

/-!
# Realize a crossing-free subarc as a single interval for cap replacement
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

open Bend Flatten

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {o : Fin n → Bool}

def mid (a b : ℝ) := (a+b)/2
def width (a b : ℝ) := (b-a)/2
def site (a b : ℝ) (_ : Unit) := phase (mid a b)

theorem shift (a b t) : (mid a b + t ∈ Icc a b ↔ |t| ≤ width a b) ∧
    (mid a b + t ∈ Ioo a b ↔ |t| < width a b) := by
  simp only [mem_Icc,mem_Ioo,mid,width,abs_le,abs_lt]
  constructor <;> constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith

theorem unshift (a b t) : (t ∈ Icc a b ↔ |t - mid a b| ≤ width a b) ∧
    (t ∈ Ioo a b ↔ |t - mid a b| < width a b) := by
  simpa only [add_sub_cancel] using shift a b (t-mid a b)

theorem surroundings (a b) : outside (site a b) (width a b) = (sector a b)ᶜ := by
  ext z
  constructor
  · rintro h ⟨t,k,rfl⟩
    exact h () _ ((unshift a b t).2.mp k) (show phase (mid a b+(t-mid a b)) = phase t
      by rw [add_sub_cancel])
  intro h i u l e
  exact h ⟨_,(shift a b u).2.mpr l,e⟩

theorem Edge.window (p : Edge F m o a b v w) : Windows (site a b) m (width a b) := by
  refine ⟨by unfold width;linarith [p.length],by unfold width;linarith [p.short],
    fun _ _ _ _ _ _ _ => Subsingleton.elim _ _,fun i k t h j => ?_⟩
  exact (p.free _ ((shift a b t).1.mpr h) ⟨k,j.symm⟩).elim

theorem Edge.mid_free (p : Edge F m o a b v w) (i) : site a b i ∉ range m :=
  p.free (mid a b) (by unfold mid;constructor <;> linarith [p.length])

theorem branch_shift (a b k u) : branch (site a b) k u =
    phase (mid a b + sign k.2 * u) := rfl

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
