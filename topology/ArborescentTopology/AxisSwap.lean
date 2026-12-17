import ArborescentTopology.AxisCharts

/-!
# Reading a directed chart from upper and lower diagonal strands
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Periods
open scoped Classical

namespace Sense

variable {F G : Plane ≃ₜ Plane} {m n : ℤ} {X : Type} [TopologicalSpace X]

open LocalCrossing

variable {K : Set RoundThree} {k : ℕ} {u : Angle ≃ₜ K} {D : Crossings K k} {i : Fin k}

def axes (d : Bool → Bool) := (flipCoord (d false)).prodCongr (flipCoord (d true))

def exchange (s : Bool) :=
  if s then Homeomorph.prodComm ℝ ℝ else Homeomorph.refl Plane

def reframe (F : Plane ≃ₜ Plane) (d : Bool → Bool) (s : Bool) :=
  (((axes d).trans (exchange s)).trans slant).trans F

theorem reframe_axis (F : Plane ≃ₜ Plane) (d : Bool → Bool) (s b t) :
    reframe F d s (LocalCrossing.axis b t) =
      F (diagonal (b ^^ s) (LocalCrossing.orient (d b) t)) := by
  have h : axes d (LocalCrossing.axis b t) =
      LocalCrossing.axis b (LocalCrossing.orient (d b) t) := by
    cases b <;> simp [axes,LocalCrossing.axis,flip_axis,flip_zero]
  have swap (y) : exchange s (LocalCrossing.axis b y) =
      LocalCrossing.axis (b ^^ s) y := by cases b <;> cases s <;> rfl
  rw [reframe,Homeomorph.trans_apply,Homeomorph.trans_apply,Homeomorph.trans_apply,h,swap,slant_axis]

theorem axes_parity (d) : reverses (axes d) = (d false ^^ d true) := by
  have h : axes d = flipPlane (!(d false)) (!(d true)) := by
    ext z <;> simp [axes,flipPlane,flipCoord,reflectAxis] <;> split_ifs <;> simp_all
  rw [h,flip]
  cases d false <;> cases d true <;> rfl

theorem exchange_parity (s) : reverses (exchange s) = s := by
  cases s
  · exact (preserved _).mpr identity
  have h : exchange true = Screen.turn.trans (flipPlane false true) := by
    ext z <;> simp [exchange,Screen.turn,flipPlane,reflectAxis]
  rw [h,product,flip,quarter]
  rfl

theorem slant_parity : reverses slant = true := by
  have j : reverses (slant.trans (flipPlane false true)) = false := by
    apply test
    rintro ⟨x,y⟩ h r k e
    have a : x+y = -r*x := by simpa [slant,flipPlane,reflectAxis] using congrArg Prod.fst e
    have b : -(x-y) = -r*y := by
      simpa [slant,flipPlane,reflectAxis] using congrArg Prod.snd e
    have l : x*x+y*y = -r*(x*x+y*y) := by linear_combination x*a+y*b
    have z := (mul_eq_zero.mp (show (1+r)*(x*x+y*y)=0 by linarith)).resolve_left (by linarith)
    exact h (Prod.ext (show x=0 by nlinarith [sq_nonneg y]) (show y=0 by nlinarith [sq_nonneg x]))
  rw [product,flip] at j
  cases k : reverses slant <;> simp [k] at j ⊢

theorem reframe_parity (F d s) :
    reverses (reframe F d s) = ((((d false ^^ d true) ^^ s) ^^ true) ^^ reverses F) := by
  rw [reframe,product,product,product,axes_parity,exchange_parity,slant_parity]

theorem make_chart {s : Bool} {d : Bool → Bool} {f : Bool → I → K}
    (c : ∀ b, Ordered u (f b ∘ LocalCrossing.orient (d b)))
    (h : ∀ b, f b Patch.half = D.atVisit (i,b))
    (p : ∀ b t, (view (f b t).val).1 = F (diagonal (b ^^ s) t)) :
    Chart u D i (reframe F d s) := by
  refine fun b => ⟨_,c b,?_,?_⟩
  · rw [Function.comp_apply,orient_half,h]
  intro t
  rw [Function.comp_apply,p,reframe_axis]

end Sense

end Jones.Arborescent.Pillow.Geometry.Screen
