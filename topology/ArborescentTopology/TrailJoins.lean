import ArborescentTopology.TrailIsotope

/-!
# Compatible incoming and outgoing speeds at the two joins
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

theorem Edit.start (e : Edit F G a b f) (p : Edge F m o a b v w)
    (h : Bridge (room F a b) (trace F a) (trace F b) v w a b f) : Corner (trace G) a := by
  obtain ⟨u,i,t⟩ := h.first
  have g : trace G a = f a := e.inner ⟨le_rfl,p.length.le⟩
  refine ⟨_,_,?_,?_,t⟩
  · have j := left_test p.length p.short
    filter_upwards [self_mem_nhdsWithin,j.filter_mono nhdsWithin_le_nhds,
      p.start.filter_mono nhdsWithin_le_nhds] with s (r : s < 0) k q
    have d : phase (a+s) ∉ sector a b := k.not.mpr r.not_gt
    rw [g,h.start]
    exact (congrArg Prod.fst (e.outer d)).trans q
  filter_upwards [i,Ioo_mem_nhdsGT (sub_pos.mpr p.length)] with s k q
  rw [g,e.inner (show a+s ∈ Icc a b by constructor <;> linarith [q.1,q.2]),k]

theorem Edit.finish (e : Edit F G a b f) (p : Edge F m o a b v w)
    (h : Bridge (room F a b) (trace F a) (trace F b) v w a b f) : Corner (trace G) b := by
  obtain ⟨u,i,t⟩ := h.last
  have g : trace G b = f b := e.inner ⟨p.length.le,le_rfl⟩
  refine ⟨_,_,?_,?_,t.symm⟩
  · filter_upwards [i,Ioo_mem_nhdsLT (sub_neg.mpr p.length)] with s k q
    rw [g,e.inner (show b+s ∈ Icc a b by constructor <;> linarith [q.1,q.2]),k]
  have j := right_test p.length p.short
  filter_upwards [self_mem_nhdsWithin,j.filter_mono nhdsWithin_le_nhds,
    p.finish.filter_mono nhdsWithin_le_nhds] with s (r : 0 < s) k q
  have d : phase (b+s) ∉ sector a b := k.not.mpr r.not_gt
  rw [g,h.finish]
  exact (congrArg Prod.fst (e.outer d)).trans q

theorem Edit.corners (e : Edit F G a b f) (p : Edge F m o a b v w)
    (h : Bridge (room F a b) (trace F a) (trace F b) v w a b f)
    (k : t ∈ Icc a b) : Corner (trace G) t := by
  rcases k.1.eq_or_lt with rfl|u
  · exact e.start p h
  rcases k.2.eq_or_lt with rfl|j
  · exact e.finish p h
  obtain ⟨_,_,c,d,g⟩ := h.corners t ⟨u,j⟩
  have m : ∀ᶠ s in 𝓝 (0:ℝ), trace G (t+s) = f (t+s) := by
    filter_upwards [Ioo_mem_nhds (sub_neg.mpr u) (sub_pos.mpr j)] with s l
    exact e.inner (by constructor <;> linarith [l.1,l.2])
  refine ⟨_,_,?_,?_,g⟩
  · filter_upwards [c,m.filter_mono nhdsWithin_le_nhds] with s l q
    rw [q,e.inner k,l]
  filter_upwards [d,m.filter_mono nhdsWithin_le_nhds] with s l q
  rw [q,e.inner k,l]

theorem Edge.improve (p : Edge F m o a b v w) :
    ∃ G, Marked G m o ∧ Ambient (knot F) (knot G) ∧
      (∀ t ∈ Icc a b, Corner (trace G) t) ∧
      ∀ q ∉ phase '' Icc a b, Unchanged F G q := by
  obtain ⟨f,h⟩ := p.bypass
  obtain ⟨G,e⟩ := p.edit h
  exact ⟨G,e.marked p h,e.ambient p h,fun _ => e.corners p h,fun _ => e.retain⟩

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
