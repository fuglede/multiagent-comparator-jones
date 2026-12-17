import ArborescentTopology.TrailLevel

/-!
# Choose a circle origin strictly after the base and before every crossing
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

structure Cut (q : Angle) (m : Visit n → Angle) (z : Angle) (u : Visit n → ℝ)
    (a : ℝ) : Prop where
  bound : a ∈ Ioo (0:ℝ) 2
  interval : ∀ i, u i ∈ Ioo 0 a
  base : z + phase a = q
  marks : ∀ i, z + phase (u i) = m i

theorem cut (p : q ∉ range m) : ∃ z u a, Cut q m z u a := by
  have b : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, t < CircuitOrder.dist q (m i) :=
    eventually_all.mpr fun i => eventually_lt_nhds (CircuitOrder.positive _ _)
  obtain ⟨t,l,j⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 2 from
    Ioo_mem_nhdsGT zero_lt_two).and (b.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨q+phase t,fun i => CircuitOrder.dist q (m i)-t,2-t,
    ⟨sub_pos.mpr l.2,sub_lt_self _ l.1⟩,fun i => ⟨sub_pos.mpr (j i),?_⟩,?_,fun i => ?_⟩
  · exact sub_lt_sub_right (CircuitOrder.short (fun h => p ⟨i,h.symm⟩)) _
  · change q + phase t + (phase 2 - phase t) = q
    rw [add_assoc,add_sub_cancel,show phase 2 = 0 from phase_iff.mpr ⟨1,by norm_num⟩,add_zero]
  change q + phase t + (phase (CircuitOrder.dist q (m i)) - phase t) = m i
  rw [add_assoc,add_sub_cancel,CircuitOrder.value,add_sub_cancel]

theorem Cut.injective (h : Cut q m z u a) (j : Function.Injective m) :
    Function.Injective u := by
  intro i k l
  exact j (by rw [← h.marks i,← h.marks k,l])

theorem Cut.next (h : Cut q m z u a) (π : Equiv.Perm (Visit n)) (k : Next m π) :
    Next (phase ∘ u) π := by
  intro i j
  have b := k i j
  simp only [← h.marks,CircuitOrder.dist,add_sub_add_left_eq_sub] at b
  exact b

theorem Cut.fiber (h : Cut q m z u a) (p : Marked F m o) (x y)
    (k : front F (z+x) = front F (z+y)) :
    x = y ∨ Meeting u x y ∨ Meeting u y x := by
  rcases p.fibers _ _ k with l|⟨i,⟨l,r⟩|⟨l,r⟩⟩
  · exact .inl (add_left_cancel l)
  · exact .inr (.inl ⟨i,add_left_cancel (l.trans (h.marks _).symm),
      add_left_cancel (r.trans (h.marks _).symm)⟩)
  exact .inr (.inr ⟨i,add_left_cancel (r.trans (h.marks _).symm),
    add_left_cancel (l.trans (h.marks _).symm)⟩)

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
