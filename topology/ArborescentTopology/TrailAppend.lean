import ArborescentTopology.TrailRoute

/-!
# Append a diagonal segment free of earlier intersections
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

def Clean (f : ℝ → Plane) (l : ℝ) (y : Plane) :=
  ∀ s ∈ Ioc (0:ℝ) 1, line (f l) y s ∉ f '' Icc 0 l

theorem Clean.away (h : Clean f l y) (k : 0 ≤ l) : f l ≠ y := by
  intro e
  exact h 1 ⟨zero_lt_one,le_rfl⟩ ⟨l,⟨k,le_rfl⟩,by rw [line_one,e]⟩

theorem Route.join_injective (p : Route U f l) (q : Clean f l y) :
    InjOn (join f l y) (Icc 0 (l+1)) := by
  have a {u v} (h : u ∈ Icc 0 l) (k : v ∈ Ioc l (l+1))
      (e : join f l y u = join f l y v) : False := by
    rw [join_first _ _ h.2,join_last _ _ k.1.le] at e
    exact q (v-l) ⟨sub_pos.mpr k.1,by linarith [k.2]⟩ ⟨_,h,e⟩
  intro u h v k e
  rcases le_or_gt u l with b|b <;> rcases le_or_gt v l with d|d
  · rw [join_first _ _ b,join_first _ _ d] at e
    exact p.simple ⟨h.1,b⟩ ⟨k.1,d⟩ e
  · exact (a ⟨h.1,b⟩ ⟨d,k.2⟩ e).elim
  · exact (a ⟨k.1,d⟩ ⟨b,h.2⟩ e.symm).elim
  rw [join_last _ _ b.le,join_last _ _ d.le] at e
  exact sub_left_inj.mp (line_inj (q.away p.length) e)

theorem Route.append (p : Route U f l) (h : f l ∈ U) (t : Link U (f l) y)
    (q : Clean f l y) : Route U (join f l y) (l+1) := by
  have n := sub_ne_zero.mpr (q.away p.length).symm
  refine ⟨by linarith [p.length],join_cont p.cont _ _,p.join_injective q,?_,?_,?_⟩
  · intro s k
    rcases lt_trichotomy s l with b|rfl|b
    · rw [join_first _ _ b.le];exact p.inside ⟨k.1,b⟩
    · rw [join_first _ _ le_rfl];exact h
    rw [join_last _ _ b.le]
    exact t.inside _ ⟨sub_pos.mpr b,by linarith [k.2]⟩
  · intro s k
    rcases le_or_gt s l with b|b
    · obtain ⟨v,a,r,g⟩ := p.left s ⟨k.1,b⟩
      refine ⟨v,a,r,?_⟩
      filter_upwards [g,self_mem_nhdsWithin] with u e (d : u < 0)
      rw [join_first _ _ (by linarith : s+u ≤ l),join_first _ _ b,e]
    refine ⟨_,t.slope,n,?_⟩
    filter_upwards [Ico_mem_nhdsLT (sub_neg.mpr b)] with u k
    exact join_step _ _ b.le (by linarith [k.1])
  intro s k
  rcases lt_or_ge s l with b|b
  · obtain ⟨v,a,r,g⟩ := p.right s ⟨k.1,b⟩
    refine ⟨v,a,r,?_⟩
    filter_upwards [g,Ioc_mem_nhdsGT (sub_pos.mpr b)] with u e d
    rw [join_first _ _ (by linarith [d.2] : s+u ≤ l),join_first _ _ b.le,e]
  refine ⟨_,t.slope,n,?_⟩
  filter_upwards [self_mem_nhdsWithin] with u (d : 0 < u)
  exact join_step _ _ b (by linarith)

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
