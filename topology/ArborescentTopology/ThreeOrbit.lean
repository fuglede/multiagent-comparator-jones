import ArborescentTopology.BookSphere

/-!
# The orbit of three equally spaced points in the page
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

open Pin

def point (a : Angle) : Plane := ((rim a).val.1 / 2,(rim a).val.2)

theorem point_cont : Continuous point :=
  (rim_continuous.subtype_val.fst.div_const 2).prodMk rim_continuous.subtype_val.snd

theorem point_inj : Function.Injective point := by
  intro a b h
  obtain ⟨u,v⟩ := Prod.mk.inj h
  exact rim_injective (Subtype.ext (Prod.ext (by linarith : (rim a).val.1 = (rim b).val.1) v))

theorem point_disk (a : Angle) : diskPoint (point a) = Comparison.radialDisk (half,a) := by
  have v := (rim_boundary (rim a)).mpr ⟨_,rfl⟩
  have h : weight (point a) = 2 := by
    rw [weight,point]
    simp only [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    unfold SumBall.norm at v
    linarith
  apply Subtype.ext
  change inside (point a) = _
  rw [inside,h]
  simp only [point,Comparison.radialDisk,contract,half]
  exact Prod.ext (by dsimp only;ring) (by dsimp only;ring)

def ray (x : ℝ) (i : Pin) := phase (2 * (x + place i) / 3)
def orbit (x : ℝ) (i : Pin) := point (ray x i)

theorem orbit_cont (i : Pin) : Continuous fun x => orbit x i :=
  point_cont.comp (phase_quotient.continuous.comp (by fun_prop))

theorem orbit_inj (x : ℝ) : Function.Injective (orbit x) := by
  intro i j h
  obtain ⟨k,e⟩ := phase_iff.mp (point_inj h)
  have m (p : Pin) : -1 ≤ place p ∧ place p ≤ 1 := by cases p <;> norm_num [place]
  have a : -1 < k := by exact_mod_cast (show (-1:ℝ) < k by linarith [m i,m j])
  have b : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith [m i,m j])
  rw [show k = 0 by omega,Int.cast_zero] at e
  exact place_inj (by linarith)

theorem orbit_step (x : ℝ) : orbit (1+x) = orbit x ∘ shift true := by
  funext i
  apply congrArg point
  apply phase_iff.mpr
  cases i
  · exact ⟨0,by norm_num [shift,swap,Equiv.swap_apply_of_ne_of_ne,place]⟩
  · exact ⟨0,by norm_num [shift,swap,Equiv.swap_apply_of_ne_of_ne,place];ring⟩
  exact ⟨1,by norm_num [shift,swap,Equiv.swap_apply_of_ne_of_ne,place];ring⟩

def spin (t : I) := orbit t

theorem spin_moving : Moving spin := fun i => (orbit_cont i).comp continuous_subtype_val

theorem spin_step : spin 1 = spin 0 ∘ shift true := by
  change orbit 1 = orbit 0 ∘ shift true
  simpa only [add_zero] using orbit_step 0

def five (t : I) := orbit (5 * (t:ℝ))

end Jones.Arborescent.Pillow.Geometry.Weave
