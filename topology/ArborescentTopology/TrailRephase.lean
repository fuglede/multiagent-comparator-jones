import ArborescentTopology.TrailCut

/-!
# Read the straight and level germs at their new real parameters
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

def board (F : Angle → Space) (z : Angle) (y : Angle) := front F (z+y)
def depths (F : Angle → Space) (z : Angle) (y : Angle) := (F (z+y)).2

theorem Levelled.local (p : Levelled F m o q) {y : Angle} (k : y ∈ anchors m q)
    (e : z + phase t = y) (l : LinearAt F y v) :
    ∀ᶠ s in 𝓝 t, arc (board F z) (depths F z) (phase s) =
      ((F y).1 + (s-t) • v,(F y).2) := by
  have b : Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) := by
    simpa using (show Continuous (fun s => s-t) by fun_prop).tendsto t
  have g : Tendsto (fun s => z+phase s) (𝓝 t) (𝓝 y) := by
    rw [← e]
    exact (continuous_const.add phase_quotient.continuous).tendsto t
  filter_upwards [g.eventually (p.flat _ k),b.eventually l] with s h u
  have j : y + phase (s-t) = z + phase s := by
    rw [← e,add_assoc,show phase (s-t) = phase s - phase t from rfl,add_sub_cancel]
  rw [j] at u
  exact Prod.ext u h

theorem Cut.crossing (h : Cut q m z u a) (p : Levelled F m o q) (i) :
    CrossAt (board F z) (depths F z) (u (i,false)) (u (i,true)) (o i) := by
  have g (b) := p.local (mem_insert_of_mem q (mem_range_self (i,b)))
    (h.marks (i,b)) (p.axes i b)
  refine ⟨(F (m (i,false))).1,_,_,?_,?_,p.depth i⟩
  · filter_upwards [g false] with t k
    rw [k]
    simp [unitAxis,Sense.line,Prod.ext_iff]
  filter_upwards [g true] with t k
  rw [k,← p.crosses i]
  simp [unitAxis,Sense.line,Prod.ext_iff]

theorem Cut.run (h : Cut q m z u a) (p : Levelled F m o q) :
    ∃ b, Run (board F z) (depths F z) b a := by
  refine ⟨(((F q).1.1-a,(F q).1.2-a),(F q).2),?_⟩
  filter_upwards [p.local (mem_insert _ _) h.base p.base] with t k
  rw [k]
  simp [Prod.ext_iff]
  constructor <;> ring

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
