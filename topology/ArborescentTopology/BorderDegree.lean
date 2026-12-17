import ArborescentTopology.FinitePoles

/-!
# Splitting off the local winding at a puncture
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {S T : Set ℝ} {D E : Set Plane}

open Periods
variable {p x : Plane} {r : ℝ} {f : Plane → Angle}

theorem peel {f : Angle → Angle} (a : Continuous f) :
    ∃ (n : ℤ) (g : Angle → ℝ), Continuous g ∧ ∀ z, phase (g z) = f z - n • z := by
  obtain ⟨F,n,c,p,t⟩ := Graph.unroll_map a
  let u (x : ℝ) := F x - n • x
  have b : Continuous u := c.sub (continuous_id.zsmul n)
  have k (x) : u (x+2) = u x := by simp only [u,t,zsmul_eq_mul];ring
  have v (x y) (e : phase x = phase y) : u x = u y := by
    obtain ⟨m,rfl⟩ := phase_iff.mp e
    have d := integer_period (fun n => u (y+2*n)) 0 (fun i => by
      rw [show y+2*((i+1:ℤ):ℝ) = y+2*i+2 by push_cast;ring,k,add_zero]) m
    simpa using d
  obtain ⟨g,h,w⟩ := Graph.factor phase_quotient.isQuotientMap b v
  refine ⟨n,g,h,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := phase_quotient.surjective z
  rw [w]
  change phaseMap (F x - n • x) = _
  rw [map_sub,map_zsmul]
  exact congrArg (fun y => y - n • phase x) (p x)

def size (p x : Plane) := SumBall.norm (x - p)

theorem size_cont (p) : Continuous (size p) := by
  unfold size SumBall.norm
  fun_prop

theorem size_self (p) : size p p = 0 := by simp [size,SumBall.norm]

theorem disk_inside (d : IsClosed D) (a : p ∉ D) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ D, r < size p x := by
  obtain ⟨u,v,b⟩ := Metric.isOpen_iff.mp d.isOpen_compl p a
  refine ⟨u/3,by linarith,?_⟩
  intro x m
  have e : u ≤ dist x p := le_of_not_gt fun t => b (Metric.mem_ball.mpr t) m
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at e
  simp only [size,SumBall.norm,Prod.fst_sub,Prod.snd_sub]
  rcases le_max_iff.mp e with w|w <;> linarith [abs_nonneg (x.1-p.1),abs_nonneg (x.2-p.2)]

def orbit (p : Plane) (r : ℝ) (z : Angle) := p + ray r z

theorem orbit_cont (p r) : Continuous (orbit p r) :=
  continuous_const.add (ray_cont.comp (continuous_const.prodMk continuous_id))

theorem orbit_size (a : 0 < r) (p) (z) : size p (orbit p r z) = r := by
  rw [size,orbit,add_sub_cancel_left,ray_norm a]

theorem orbit_arg (a : 0 < r) (p) (z) : arg (orbit p r z - p) = z := by
  rw [orbit,add_sub_cancel_left,arg_ray a]

theorem on_orbit (a : 0 < r) (b : size p x = r) : orbit p r (arg (x-p)) = x := by
  have e : x - p ≠ 0 := by
    intro t
    rw [sub_eq_zero.mp t,size_self] at b
    exact a.ne b
  have w : ray r (arg (x-p)) = x-p := by
    rw [ray,arg_eq e,unitVec,show SumBall.norm (x-p) = r from b]
    apply Prod.ext <;> simp only <;> field_simp
  rw [orbit,w,add_sub_cancel]

theorem peel_border (a : 0 < r) (c : Continuous (f ∘ orbit p r)) :
    ∃ (n : ℤ) (g : Plane → ℝ), Continuous g ∧
      ∀ x, size p x = r → phase (g x) = f x - n • arg (x-p) := by
  obtain ⟨n,u,b,e⟩ := peel c
  have i : Function.Injective (orbit p r) := fun x y h =>
    (orbit_arg a p x).symm.trans ((congrArg (fun z => arg (z-p)) h).trans (orbit_arg a p y))
  obtain ⟨g,w⟩ := ContinuousMap.exists_extension ((orbit_cont p r).isClosedEmbedding i)
    (⟨u,b⟩ : C(Angle,ℝ))
  have v (z) : g (orbit p r z) = u z := DFunLike.congr_fun w z
  refine ⟨n,g,g.continuous,?_⟩
  intro x h
  have d := (congrArg phase (v (arg (x-p)))).trans (e (arg (x-p)))
  rwa [Function.comp_apply,on_orbit a h] at d

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
