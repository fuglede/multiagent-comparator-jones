import ArborescentTopology.DrawingSpan

/-!
# The angular degree of a planar homeomorphism on ordered pairs of points
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Periods
open scoped Classical

namespace Sense

variable {F G : Plane ≃ₜ Plane} {m n : ℤ} {X : Type} [TopologicalSpace X]

def Log (f : X → Angle) := ∃ g : X → ℝ, Continuous g ∧ ∀ x, phase (g x) = f x

theorem shift {H : I × X → Angle} (k : Continuous H) (a : Log (fun x => H (0,x))) :
    Log (fun x => H (1,x)) := by
  obtain ⟨g,c,e⟩ := a
  let A : C(I × X,Angle) := ⟨_,k⟩
  let U : C(X,ℝ) := ⟨_,c⟩
  have p (x) : A (0,x) = phase (U x) := (e x).symm
  let V := circle_cover.liftHomotopy A U p
  exact ⟨_,V.continuous.comp (continuous_const.prodMk continuous_id),
    fun x => congrFun (circle_cover.liftHomotopy_lifts A U p) (1,x)⟩

theorem arg_of {f : X → Plane} (c : Continuous f) (p : ∀ x, f x ≠ 0) :
    Continuous (fun x => arg (f x)) :=
  continuous_iff_continuousAt.mpr fun x => (arg_cont (p x)).comp c.continuousAt

abbrev Pairs := {p : Plane × Plane // p.1 ≠ p.2}

def delta (z : Pairs) := z.val.1 - z.val.2

theorem delta_cont : Continuous delta := continuous_subtype_val.fst.sub continuous_subtype_val.snd

theorem delta_ne (z : Pairs) : delta z ≠ 0 := sub_ne_zero.mpr z.prop

def onPairs (F : Plane ≃ₜ Plane) (z : Pairs) : Pairs :=
  ⟨(F z.val.1,F z.val.2),F.injective.ne z.prop⟩

theorem onPairs_cont (F) : Continuous (onPairs F) := by unfold onPairs;fun_prop

def polar (z : Pairs) := arg (delta z)

theorem polar_cont : Continuous polar := arg_of delta_cont delta_ne

def Degree (F : Plane ≃ₜ Plane) (n : ℤ) := Log (fun z => polar (onPairs F z) - n • polar z)

theorem vector_ne (a) : vector a ≠ 0 := by
  intro v
  have q := vector_unit a
  rw [v] at q
  norm_num [SumBall.norm] at q

def base (z : Angle) : Pairs := ⟨(vector z,0),vector_ne z⟩

theorem base_cont : Continuous base := (vector_cont.prodMk continuous_const).subtype_mk _

theorem polar_base (z) : polar (base z) = z := by simp [polar,delta,base,arg_vector]

theorem outward (z : Pairs) (t : I) :
    ((1-(t:ℝ)) • vector (polar z) + (t:ℝ) • delta z) ≠ 0 := by
  let r := SumBall.norm (delta z)
  have p : 0 < r := Winding.norm_pos (delta_ne z)
  have q : vector (polar z) = r⁻¹ • delta z := by
    rw [polar,arg_eq (delta_ne z)]
    ext <;> simp [unitVec,r,div_eq_inv_mul]
  rw [q,smul_smul,← add_smul]
  apply smul_ne_zero _ (delta_ne z)
  suffices 0 < (1-(t:ℝ))*r⁻¹+t by exact this.ne'
  rcases t.prop.1.eq_or_lt with h|h
  · rw [← h,sub_zero,add_zero,one_mul];exact inv_pos.mpr p
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.prop.2) (inv_pos.mpr p).le) h

def expand (z : I × Pairs) : Pairs :=
  let t := z.1.val
  let y := t • z.2.val.2
  ⟨((1-t) • vector (polar z.2) + t • delta z.2 + y,y),fun h => outward z.2 z.1 (add_eq_right.mp h)⟩

theorem expand_cont : Continuous expand := by
  have a := vector_cont
  have b := polar_cont
  have c := delta_cont
  unfold expand
  dsimp only
  apply Continuous.subtype_mk
  fun_prop

theorem expand_zero (z) : expand (0,z) = base (polar z) := by
  apply Subtype.ext
  simp [expand,base]

theorem expand_one (z) : expand (1,z) = z := by
  apply Subtype.ext
  simp [expand,delta]

theorem degree_exists (F : Plane ≃ₜ Plane) : ∃ n, Degree F n := by
  obtain ⟨n,g,a,h⟩ := peel (polar_cont.comp ((onPairs_cont F).comp base_cont))
  let H (z : I × Pairs) := polar (onPairs F (expand z)) - n • polar z.2
  have k : Continuous H := (polar_cont.comp ((onPairs_cont F).comp expand_cont)).sub
    ((polar_cont.comp continuous_snd).zsmul n)
  have l : Log (fun x => H (0,x)) := by
    refine ⟨g ∘ polar,a.comp polar_cont,fun x => ?_⟩
    simp only [Function.comp_apply,H,expand_zero,h]
  refine ⟨n,?_⟩
  simpa only [H,expand_one,Degree] using shift k l

end Sense

end Jones.Arborescent.Pillow.Geometry.Screen
