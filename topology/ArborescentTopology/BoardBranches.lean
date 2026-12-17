import ArborescentTopology.BoardMargins

/-!
# Linear branches for the four crossings near an original crossing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set
open scoped Classical

namespace Bracket
namespace Model
namespace Ribbon

variable {x : ℝ} {α ι κ : Type}

open Sum Sampling

variable {n m : ℕ}

open Patch CircuitOrder

open Cabling Cabling.Twists

variable {R : Route n} {u : Visit n → ℝ} {a d r : ℝ} {c : Fin (m+1) → ℝ}

variable {i j : Visit n} {b e : Bool}

variable {s : Fin n → Bool} {t : Fin (m+1) → Bool} {A : Frame} {w : Space}

variable {x y : ℝ} {z z' : Angle} {p q : Normal} {P : Plane} {h l : ℝ}

variable {j₀ : Fin n} {o : Bool}

theorem Timing.branch (g : Timing R u r c a d) (i : Visit n) (b e : Bool)
    {f : ℝ × Plane → Space} (k : OnBranch A (u i) r f) (t) :
    ∀ᶠ l in 𝓝 (0:ℝ),
      Twists.drawing A r c t (Sampling.shift (strandAt b (meetAt u r i e)) l) =
        f (meetAt u r i e+sign (!b)*l,(sign b*r,0)) := by
  let v (l : ℝ) := meetAt u r i e + sign (!b)*l
  have y : Tendsto v (𝓝 0) (𝓝 (meetAt u r i e)) := by
    have j : Continuous v := by unfold v;fun_prop
    simpa [v] using j.tendsto 0
  filter_upwards [y.eventually (isOpen_Ioo.eventually_mem (g.meet i e)),
    y.eventually (isOpen_Ioo.eventually_mem (meets g.fits.pos u i e))] with l h m
  rw [strand_shift,Twists.drawing,rail,Function.comp_apply,strandAt,centered_at]
  rw [k _ m _ (normal_small g.fits.pos _ _ _),flat_normal _ _ _ _ (g.fits.initial h t)]

theorem Timing.horizontal (g : Timing R u r c a d)
    (k : OnBranch A (u (j₀,false)) r (horizontalAt P (u (j₀,false)) h)) (t) (b e) :
    ∀ᶠ l in 𝓝 (0:ℝ),
      Twists.drawing A r c t (Sampling.shift (Ribbon.squareRow u r j₀ b e) l) =
        ((P.1-sign e*r+sign (!b)*l,P.2+sign b*r),h) := by
  filter_upwards [g.branch _ b (!e) k t] with l z
  rw [Ribbon.squareRow,z,horizontalAt,meetAt]
  cases e <;> simp [sign] <;> ring

theorem Timing.vertical (g : Timing R u r c a d)
    (k : OnBranch A (u (j₀,true)) r (verticalAt P (u (j₀,true)) h)) (t) (b e) :
    ∀ᶠ l in 𝓝 (0:ℝ),
      Twists.drawing A r c t (Sampling.shift (Ribbon.squareCol u r j₀ b e) l) =
        ((P.1-sign e*r,P.2+sign b*r+sign (!e)*l),h) := by
  filter_upwards [g.branch _ e b k t] with l z
  rw [Ribbon.squareCol,z,verticalAt,meetAt]
  simp
  ring

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
