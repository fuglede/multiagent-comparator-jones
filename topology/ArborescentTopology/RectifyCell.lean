import ArborescentTopology.RectifyDescent

/-!
# A lift fixing the two standard axes preserves each fundamental square
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Sampling.Cabling
open scoped Classical

namespace Rectify

variable {e h : Torus ≃ₜ Torus} {f g : Torus → Torus} {A B : M}

variable {H K : Plane ≃ₜ Plane} {x y : Plane} {t : I}

structure Framed (H : Plane ≃ₜ Plane) : Prop where
  toCommutes : Commutes H
  axes : ∀ x : Plane, x.1 = 0 ∨ x.2 = 0 → H x = x

def cell : Set Plane := Icc (0:ℝ) 2 ×ˢ Icc (0:ℝ) 2
def core : Set Plane := Ioo (0:ℝ) 2 ×ˢ Ioo (0:ℝ) 2

theorem Framed.inverse (p : Framed H) : Framed H.symm :=
  ⟨p.toCommutes.inverse,fun x k => H.symm_apply_eq.mpr (p.axes x k).symm⟩

theorem Framed.walls (p : Framed H) (x : Plane)
    (k : x.1 = 0 ∨ x.1 = 2 ∨ x.2 = 0 ∨ x.2 = 2) : H x = x := by
  rcases k with h|h|h|h
  · exact p.axes _ (.inl h)
  · have l : x = period (0,x.2) ⟨1,0⟩ := Prod.ext (by simp [period,h]) (by simp [period])
    have e := p.toCommutes (0,x.2) ⟨1,0⟩
    rw [p.axes (0,x.2) (.inl rfl),← l] at e
    exact e
  · exact p.axes _ (.inr h)
  have l : x = period (x.1,0) ⟨0,1⟩ := Prod.ext (by simp [period]) (by simp [period,h])
  have e := p.toCommutes (x.1,0) ⟨0,1⟩
  rw [p.axes (x.1,0) (.inr rfl),← l] at e
  exact e

theorem Framed.edge (p : Framed H) (q : x ∈ cell) (r : x ∉ core) : H x = x := by
  apply p.walls
  by_contra! h
  exact r ⟨⟨q.1.1.lt_of_ne h.1.symm,q.1.2.lt_of_ne h.2.1⟩,
    ⟨q.2.1.lt_of_ne h.2.2.1.symm,q.2.2.lt_of_ne h.2.2.2⟩⟩

theorem between {f : Plane → ℝ} (c : Continuous f)
    (h : ∀ z, f z = 0 ∨ f z = 2 → H z = z)
    (k : ∀ z ∈ core, f z ∈ Ioo (0:ℝ) 2)
    (v : ∃ z ∈ _root_.closure core, H z = z ∧ f z ∈ Ioo (0:ℝ) 2) (j : x ∈ core) :
    f (H x) ∈ Ioo (0:ℝ) 2 := by
  obtain ⟨z,l,e,g⟩ := v
  have t := c.comp H.continuous
  obtain ⟨u,b,r⟩ := mem_closure_iff.mp l _ (isOpen_Ioo.preimage t)
    (show f (H z) ∈ Ioo (0:ℝ) 2 by rwa [e])
  change f (H u) ∈ Ioo (0:ℝ) 2 at b
  have s : IsPreconnected core := isPreconnected_Ioo.prod isPreconnected_Ioo
  constructor
  · by_contra! w
    obtain ⟨a,y,i⟩ := s.intermediate_value j r t.continuousOn ⟨w,b.1.le⟩
    have d := H.injective (h _ (.inl i))
    exact (k a y).1.ne (by rw [← d];exact i.symm)
  by_contra! w
  obtain ⟨a,y,i⟩ := s.intermediate_value r j t.continuousOn ⟨b.2.le,w⟩
  have d := H.injective (h _ (.inr i))
  exact (k a y).2.ne (by rw [← d];exact i)

theorem Framed.cell_map (p : Framed H) : MapsTo H cell cell := by
  intro x k
  by_cases r : x ∈ core
  · have l : _root_.closure core = cell := by
      rw [core,closure_prod_eq,closure_Ioo zero_lt_two.ne];rfl
    have e : (1,0) ∈ _root_.closure core := by rw [l];norm_num [cell]
    have d : (0,1) ∈ _root_.closure core := by rw [l];norm_num [cell]
    exact ⟨Ioo_subset_Icc_self (between continuous_fst
      (fun z v => p.walls z (v.imp_right Or.inl)) (fun _ h => h.1)
      ⟨_,e,p.axes _ (.inr rfl),by norm_num⟩ r),
      Ioo_subset_Icc_self (between continuous_snd
        (fun z v => p.walls z (.inr (.inr v))) (fun _ h => h.2)
        ⟨_,d,p.axes _ (.inl rfl),by norm_num⟩ r)⟩
  rwa [p.edge k r]

end Rectify

end Jones.Arborescent.Pillow.Geometry.Screen
