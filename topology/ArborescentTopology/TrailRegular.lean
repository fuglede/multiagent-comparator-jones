import ArborescentTopology.TrailRephase

/-!
# Planar regularization by ambient isotopy for every charted projection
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

variable {q : Angle}

open Sampling Sampling.Cabling Sampling.Cabling.Collar

open Bracket.Model.Ribbon CircuitOrder

variable {z : Angle} {u : Visit n → ℝ}

theorem shift_rise {j : Angle → ℝ} (p : Rise j (z+q)) :
    Rise (fun y => j (z+y)) q := by
  obtain ⟨e,k,h⟩ := p
  refine ⟨e,k,?_⟩
  have c : Continuous (fun w : Angle × ℝ => (z + w.1,w.2)) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  filter_upwards [(c.tendsto (q,0)).eventually h] with w t l
  simpa only [add_assoc] using t l

theorem shift_fast {j : Angle → ℝ} (p : Fast j (z+q)) :
    Fast (fun y => j (z+y)) q :=
  p.imp shift_rise (fun t => shift_rise (j:= -j) t)

theorem Cut.regular (h : Cut q m z u a) (p : Levelled F m o q) :
    RegularCurve (board F z) (depths F z) u o := by
  obtain ⟨b,t⟩ := h.run p
  have c : Continuous (fun y => z+y) := continuous_const.add continuous_id
  exact ⟨(front_cont p.cont).comp c,p.cont.snd.comp c,
    fun y => (p.speed (z+y)).imp shift_fast shift_fast,
    h.fiber p.toMarked,h.crossing p,⟨b,a,t,h.bound,h.interval⟩⟩

theorem rotate_range (F : Angle → Space) (z : Angle) :
    range (Brown.embedPt ∘ arc (board F z) (depths F z)) = knot F :=
  (Homeomorph.addLeft z).surjective.range_comp (Brown.embedPt ∘ F)

theorem regularization : Regularization := by
  intro n F m o p
  obtain ⟨G,q,g,e⟩ := levelled p
  obtain ⟨z,u,a,h⟩ := cut g.free
  exact ⟨_,_,u,by rw [rotate_range];exact e,h.regular g,h.injective g.distinct,h.next⟩

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
