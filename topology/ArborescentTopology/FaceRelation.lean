import ArborescentTopology.FaceDegree

/-!
# Killing the winding of an arbitrary attaching loop with one linear combination
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

def form (a b : ℤ) (x : Torus) := a • x.1 + b • x.2

theorem form_continuous (a b : ℤ) : Continuous (form a b) :=
  (continuous_fst.zsmul a).add (continuous_snd.zsmul b)

theorem form_phase (a b : ℤ) (s t : ℝ) :
    form a b (phase s,phase t) = phase (a*s+b*t) := by
  have k (a : ℤ) (x : ℝ) : a • phase x = phase (a*x) := by
    rw [← zsmul_eq_mul]
    exact (AddCircle.coe_zsmul _).symm
  exact congrArg₂ (· + ·) (k a s) (k b t)

theorem perpendicular (m n : ℤ) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a*m+b*n = 0 := by
  by_cases e : m = 0
  · exact ⟨1,0,.inl one_ne_zero,by simp [e]⟩
  exact ⟨-n,m,.inr e,by ring⟩

theorem kill_relation {w : Angle → Torus} (h : Continuous w) :
    ∃ (a b : ℤ) (g : Diamond → Angle),
      (a ≠ 0 ∨ b ≠ 0) ∧ Continuous g ∧ ∀ t, g (rim t) = form a b (w t) := by
  obtain ⟨u,m,c,p,j⟩ := unroll_map h.fst
  obtain ⟨v,n,d,q,k⟩ := unroll_map h.snd
  obtain ⟨a,b,t,z⟩ := perpendicular m n
  let f (x : ℝ) := a*u x + b*v x
  have e : Continuous f := (continuous_const.mul c).add (continuous_const.mul d)
  have l (s : ℝ) : phase (f s) = form a b (w (phase s)) := by
    rw [show f s = _ from rfl,← form_phase a b (u s) (v s),p,q]
  have r (s : ℝ) : f (s+2) = f s := by
    have y : (a:ℝ)*m + b*n = 0 := by exact_mod_cast z
    unfold f
    rw [j,k]
    linarith
  obtain ⟨g,i,t'⟩ := fill_disk (f:=form a b ∘ w) e l r
  exact ⟨a,b,g,t,i,t'⟩

/-- Two distinct edges in a bouquet can be parametrized independently. -/
structure TwoLoops (S : Type) [TopologicalSpace S] where
  read : S → Torus
  x : Angle → S
  y : Angle → S
  continuous : Continuous read
  left : Continuous x
  right : Continuous y
  first : ∀ t, read (x t) = (t,0)
  second : ∀ t, read (y t) = (0,t)

variable {S : Type} [TopologicalSpace S]

inductive Attach (f : Angle → S) : S ⊕ Diamond → S ⊕ Diamond → Prop
  | join (t) : Attach f (.inl (f t)) (.inr (rim t))

abbrev OneFace (f : Angle → S) := Quot (Attach f)

theorem face_nonzero (u : TwoLoops S) {f : Angle → S} (h : Continuous f) :
    ¬Vanishing (OneFace f) := by
  intro t
  obtain ⟨a,b,g,z,c,d⟩ := kill_relation (u.continuous.comp h)
  let F := Sum.elim (form a b ∘ u.read) g
  have k {x y} (e : Attach f x y) : F x = F y := by
    cases e with
    | join s => exact (d s).symm
  let L : OneFace f → Angle := Quot.lift F (fun _ _ => k)
  have l : Continuous L := continuous_quot_lift _ (((form_continuous ..).comp
    u.continuous).sumElim c)
  let i := Quot.mk (Attach f) ∘ Sum.inl
  have e : Continuous i := continuous_quot_mk.comp continuous_inl
  have p (s) : L (i s) = form a b (u.read s) := rfl
  rcases z with z|z
  · apply z
    apply loop_degree t l (e.comp u.left) a
    intro s
    rw [Function.comp_apply,p,u.first,show (0:Angle) = phase 0 from rfl,form_phase]
    simp
  apply z
  apply loop_degree t l (e.comp u.right) b
  intro s
  rw [Function.comp_apply,p,u.second,show (0:Angle) = phase 0 from rfl,form_phase]
  simp

end Jones.Arborescent.Pillow.Geometry.Graph
