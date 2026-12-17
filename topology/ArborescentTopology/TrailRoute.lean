import ArborescentTopology.TrailLink

/-!
# Simple paths with one-sided diagonal germs
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

def Before (f : ℝ → Plane) (t : ℝ) (v : Plane) :=
  ∀ᶠ h : ℝ in 𝓝[<] 0, f (t+h) = f t + h • v

def After (f : ℝ → Plane) (t : ℝ) (v : Plane) :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, f (t+h) = f t + h • v

structure Route (U : Set Plane) (f : ℝ → Plane) (l : ℝ) : Prop where
  length : 0 ≤ l
  cont : Continuous f
  simple : InjOn f (Icc 0 l)
  inside : MapsTo f (Ioo 0 l) U
  left : ∀ t ∈ Ioc 0 l, ∃ v, Slant v ∧ v ≠ 0 ∧ Before f t v
  right : ∀ t ∈ Ico 0 l, ∃ v, Slant v ∧ v ≠ 0 ∧ After f t v

def Reaches (U : Set Plane) (x y : Plane) :=
  ∃ f l, Route U f l ∧ f 0 = x ∧ f l = y

theorem stationary (U : Set Plane) (x : Plane) : Reaches U x x := by
  refine ⟨fun _ => x,0,⟨le_rfl,continuous_const,?_,?_,?_,?_⟩,rfl,rfl⟩ <;> simp [MapsTo]

theorem Route.prefix (p : Route U f l) (k : u ∈ Icc 0 l) : Route U f u where
  length := k.1
  cont := p.cont
  simple := p.simple.mono (Icc_subset_Icc_right k.2)
  inside := p.inside.mono_left (Ioo_subset_Ioo_right k.2)
  left t h := p.left t ⟨h.1,h.2.trans k.2⟩
  right t h := p.right t ⟨h.1,h.2.trans_le k.2⟩

def join (f : ℝ → Plane) (l : ℝ) (y : Plane) (s : ℝ) :=
  if s ≤ l then f s else line (f l) y (s-l)

theorem join_first (f y) (k : s ≤ l) : join f l y s = f s :=
  ite_eq_left k

theorem join_last (f y) (k : l ≤ s) : join f l y s = line (f l) y (s-l) := by
  rcases k.eq_or_lt with rfl|v
  · rw [join_first _ _ le_rfl,sub_self,line_zero]
  exact ite_eq_right v.not_ge

theorem join_cont (h : Continuous f) (l y) : Continuous (join f l y) :=
  h.if_le ((line_cont _ _).comp (continuous_id.sub continuous_const))
    continuous_id continuous_const (fun t e => by
      change t = l at e
      simp only [e,sub_self,line_zero])

theorem join_step (f y) (k : l ≤ s) (h : l ≤ s+t) :
    join f l y (s+t) = join f l y s + t • (y - f l) := by
  rw [join_last _ _ h,join_last _ _ k,line,line,show s+t-l = s-l+t by ring,
    add_smul,add_assoc]

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
