import ArborescentTopology.TwistSupport

/-!
# Putting the twist strip into a tubular chart
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {r s : ℝ}

open Winding

variable {F : Angle → Angle} {n : ℤ}

namespace Twists

variable {x y u : ℝ} {m : ℕ} {t : Fin m → Bool}

variable {c : Fin m → ℝ} {a d : ℝ} {i j : Fin m}

variable {G : Source → Space} {w : Space} {b : Bool}

variable {A : Frame} {z : Angle}

def rail (A : Frame) (r : ℝ) (F : Angle → Angle) := A.place ∘ centered r F

def drawing (A : Frame) (r : ℝ) (c : Fin m → ℝ) (t) :=
  rail A r (rotation r c t)

def origin (z : Source) := turnBack z.1 z.2

theorem origin_cont : Continuous origin :=
  continuous_prod_of_discrete_left.mpr fun b => (turnBack b).continuous

theorem source_of (z : Source) : (z.1,turnBack z.1 (origin z)) = z := by
  rcases z with ⟨_|_,z⟩ <;> simp [origin,turnBack]

theorem rail_at (A r F) (z : Source) :
    rail A r F z = A.place (origin z,normalAt r F z.1 (origin z)) := by
  rw [rail,Function.comp_apply,← centered_at,source_of]

theorem rail_cont (A : Frame) (r : ℝ) (p : Continuous F) : Continuous (rail A r F) :=
  A.embedding.continuous.comp (linkMap_cont ((shell_at _).comp (continuous_id.prodMk p))
    ((shell_at _).comp (continuous_id.prodMk p)))

theorem normal_small (h : 0 < r) (F b z) : dist (normalAt r F b z) 0 ≤ r := by
  let v := vector (F z + east)
  have w : |v.1| + 2 * |v.2| ≤ 2 := (Branched.rim _).prop
  simp only [normalAt,Winding.ray,Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,
    sub_zero,max_le_iff,abs_mul,abs_div,abs_of_pos h,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [show |sign b| = 1 by cases b <;> simp [sign],one_mul]
  change r / 2 * |v.1| ≤ r ∧ r / 2 * |v.2| ≤ r
  constructor <;> nlinarith [abs_nonneg v.1,abs_nonneg v.2]

def DiagonalOn (A : Frame) (w : Space) (r a d : ℝ) :=
  ∀ x ∈ Ioo a d, ∀ v, dist v 0 ≤ r → A.place (phase x,v) = diagonal w x v

theorem Fits.strip (h : Fits r c a d) (p : DiagonalOn A w r a d) (t) :
    Strip (drawing A r c t) r c t w a d := by
  refine ⟨h.toSpaced,h.lower,h.upper,h.start_in,h.finish,fun x k b => ?_⟩
  rw [drawing,rail,Function.comp_apply,strandAt,centered_at]
  exact p x k _ (normal_small h.pos _ _ _)

end Twists

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
