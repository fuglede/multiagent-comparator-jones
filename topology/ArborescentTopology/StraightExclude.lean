import ArborescentTopology.StraightOrder

/-!
# Excluding spurious crossings along a single arc or with the two roles interchanged
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

variable {N : ℕ} {P : Index N → Space} {i j : Index N}

variable {D : Plan α} {e : α ≃ Cross P univ}

variable {x y : Source} {u v w t : ℝ} {k : α}

def ForwardStep (x y : Source) (t : ℝ) := ∃ v ∈ Icc (0:ℝ) t, shift x v = y

theorem inner_times (a : u ∈ Ioo (-(r/2)) (r/2)) (c : t ∈ Ioo 0 (r/2)) :
    u ∈ Ioo (-r) r ∧ u+t ∈ Ioo (-r) r ∧ u+ -t ∈ Ioo (-r) r := by
  obtain ⟨l,m⟩ := a
  obtain ⟨p,q⟩ := c
  simp only [mem_Ioo]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem LocalOrder.excludes (g : LocalOrder G) (z : Source) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ inside z r, ∀ y ∈ inside z r, ∀ t ∈ Ioo (0:ℝ) r,
      WeakHit G x y t → ForwardStep x y t := by
  obtain ⟨r,o,b,h⟩ := g z
  refine ⟨r/2,by linarith,?_⟩
  rintro _ ⟨u,a,rfl⟩ _ ⟨v,d,rfl⟩ t c w
  have i := inner_times a c
  have j := inner_times d c
  obtain ⟨e,f⟩ := w
  rw [shift_twice] at e f
  refine ⟨v-u,?_,by rw [shift_twice,add_sub_cancel]⟩
  rcases h with l|l
  · have m := l.between i.1 i.2.1 j.1 (by linarith [c.1]) e
    exact ⟨by linarith [m.1],by linarith [m.2]⟩
  have m := l.between j.2.2 j.1 i.1 (by linarith [c.1]) f
  exact ⟨by linarith [m.2],by linarith [m.1]⟩

theorem Straight.reversed (g : Straight G D k r) (a : x ∈ inside (D.atMark (k,true)) (r/2))
    (d : y ∈ inside (D.atMark (k,false)) (r/2)) (c : t ∈ Ioo 0 (r/2))
    (w : WeakHit G x y t) : y = D.atMark (k,false) := by
  obtain ⟨u,h,rfl⟩ := a
  obtain ⟨v,l,rfl⟩ := d
  have i := inner_times h c
  have j := inner_times l c
  have f := w.1
  rw [shift_twice,g.column _ i.1,g.column _ i.2.1,uIcc_self,mem_singleton_iff] at f
  have m : v = 0 := g.east.inj j.1 (by rw [mem_Ioo];constructor <;> linarith [c.1,c.2])
    (by rw [alongAxis_zero];exact f)
  rw [m,shift_zero]

theorem Hit.no_step [NeZero N] (w : Hit P i j) (s) :
    ¬ ForwardStep (sampleAt s i) (sampleAt s j) (width N) := by
  rintro ⟨v,b,t⟩
  let r : I := ⟨_,div_mem b.1 (width_pos N).le b.2⟩
  have e : piece i r = piece j 0 := by
    apply_fun (fun z => shift z (-s)) at t
    rw [sampleAt,sampleAt,shift_twice,shift_twice,shift_twice,add_neg_cancel,shift_zero,
      ← add_assoc,add_comm s v,add_neg_cancel_right] at t
    rw [piece_zero,piece]
    simpa only [r,div_mul_cancel₀ _ (width_pos N).ne'] using t
  rcases piece_inj e with u|⟨_,_,u⟩|u
  · exact w.indices.1 u.1
  · exact zero_ne_one u
  exact w.indices.2.1 u.1.symm

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
