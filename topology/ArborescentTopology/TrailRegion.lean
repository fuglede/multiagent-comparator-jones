import ArborescentTopology.TrailBridge

/-!
# Reserve an open region for a crossing-free subarc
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

def sector (a b : ℝ) := phase '' Ioo a b

def front (F : Angle → Space) (z : Angle) := (F z).1

def trace (F : Angle → Space) := front F ∘ phase

def room (F : Angle → Space) (a b : ℝ) :=
  (front F '' (sector a b)ᶜ)ᶜ

theorem front_cont (c : Continuous F) : Continuous (front F) := c.fst

theorem trace_cont (c : Continuous F) : Continuous (trace F) :=
  (front_cont c).comp phase_quotient.continuous

theorem sector_open (a b) : IsOpen (sector a b) :=
  phase_quotient.isOpenMap _ isOpen_Ioo

theorem room_open (c : Continuous F) (a b) : IsOpen (room F a b) :=
  ((front_cont c).isClosedMap _ (sector_open a b).isClosed_compl).isOpen_compl

structure Edge (F : Angle → Space) (m : Visit n → Angle) (o : Fin n → Bool)
    (a b : ℝ) (v w : Plane) : Prop where
  marked : Marked F m o
  length : a < b
  short : b < a+2
  free : ∀ t ∈ Icc a b, phase t ∉ range m
  start : LinearAt F (phase a) v
  finish : LinearAt F (phase b) w
  first : v.1 + v.2 ≠ 0
  last : w.1 + w.2 ≠ 0

theorem Edge.unique (p : Edge F m o a b v w) (h : t ∈ Icc a b) {z : Angle}
    (j : front F z = trace F t) : z = phase t := by
  rcases p.marked.fibers _ _ j with e|⟨i,⟨_,u⟩|⟨_,u⟩⟩
  · exact e
  · exact (p.free _ h ⟨_,u.symm⟩).elim
  exact (p.free _ h ⟨_,u.symm⟩).elim

theorem arc_injective (k : b < a+2) : InjOn phase (Icc a b) :=
  fun _ h _ g => (AddCircle.coe_eq_coe_iff_of_mem_Ico
    ⟨h.1,h.2.trans_lt k⟩ ⟨g.1,g.2.trans_lt k⟩).mp

theorem Edge.distinct (p : Edge F m o a b v w) : trace F a ≠ trace F b := by
  intro e
  have h : b ∈ Icc a b := ⟨p.length.le,le_rfl⟩
  exact p.length.ne (arc_injective p.short ⟨le_rfl,p.length.le⟩ h (p.unique h e))

theorem Edge.inside (p : Edge F m o a b v w) :
    trace F '' Ioo a b ⊆ room F a b := by
  rintro _ ⟨t,h,rfl⟩ ⟨z,k,e⟩
  exact k ⟨t,h,(p.unique (Ioo_subset_Icc_self h) e).symm⟩

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
