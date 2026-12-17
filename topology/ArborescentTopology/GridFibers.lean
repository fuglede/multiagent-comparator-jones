import ArborescentTopology.GridDoubles

/-!
# Exactly two points over each listed crossing with their actual depths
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

variable {N : ℕ} {P Q : Index N → Space} {i j : Index N} {t u : I} {d : ℝ}

variable {S : Set Bool}

theorem Hit.over_point (h : Hit P i j) (p : Generic P) (w : Spacing P d)
    {k : Index N} (y : (route P d k t).1 = point P i j) :
    (k = i ∧ firstHalf t ∧ (route P d k t).2 = (P i).2) ∨
    (k = pred j ∧ lastHalf t ∧ (route P d k t).2 = (P j).2) := by
  have a : row P k t = (P j).1.1 := congrArg Prod.fst y
  have b : column P k t = (P i).1.2 := congrArg Prod.snd y
  rcases split_halves t with q|q
  · rw [col_first q] at b
    have r : k = i := by by_contra v;exact (p v).2.1 b
    subst k
    exact .inl ⟨rfl,q,by simp only [route,a,depth_before w h.indices.2.1.symm]⟩
  have r : succ k = j := by
    rw [row_last q] at a
    by_contra v
    exact (p v).1 a
  exact .inr ⟨by rw [← r,pred_succ],q,by rw [route];simp only [row_last q,depth_last];rw [r]⟩

theorem Hit.fiber (h : Hit P i j) (p : Generic P) (w : Spacing P d)
    (a : i.1 ∈ S) (b : j.1 ∈ S) :
    sublink P d S ∩ Prod.fst ⁻¹' {point P i j} =
      {(point P i j,(P i).2),(point P i j,(P j).2)} := by
  ext x
  constructor
  · rintro ⟨⟨k,_,t,rfl⟩,q⟩
    rcases h.over_point p w q with y|y
    · exact .inl (Prod.ext q y.2.2)
    exact .inr (Prod.ext q y.2.2)
  obtain ⟨t,_,_,e⟩ := h.horizontal w
  obtain ⟨u,_,_,f⟩ := h.vertical d
  rintro (rfl|q)
  · exact ⟨⟨i,a,t,e⟩,rfl⟩
  rw [mem_singleton_iff] at q
  exact q.symm ▸ (show (point P i j,(P j).2) ∈ _ from ⟨⟨pred j,b,u,f⟩,rfl⟩)

theorem sublink_binary (v : 1 < N) (p : Generic P) (w : Spacing P d)
    {x y z : Space} (a : x ∈ sublink P d S) (b : y ∈ sublink P d S) (c : z ∈ sublink P d S)
    (r : x.1 = y.1) (s : x.1 = z.1) : x = y ∨ x = z ∨ y = z := by
  by_cases q : x = y
  · exact .inl q
  have g : x.1 ∈ doubles Prod.fst (sublink P d S) := ⟨x,a,y,b,q,rfl,r.symm⟩
  rw [grid_doubles v p w] at g
  obtain ⟨⟨i,j⟩,⟨l,m,h⟩,t⟩ := g
  have pair (u : Space) (e : u ∈ sublink P d S) (f : x.1 = u.1) :
      u = (point P i j,(P i).2) ∨ u = (point P i j,(P j).2) := by
    have k : u ∈ sublink P d S ∩ Prod.fst ⁻¹' {point P i j} := ⟨e,(t.trans f).symm⟩
    rw [Hit.fiber h p w l m] at k
    exact k
  rcases pair x a rfl with e|e <;> rcases pair y b r with f|f <;> rcases pair z c s with g|g <;>
    simp [e,f,g]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
