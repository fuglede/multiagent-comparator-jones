import ArborescentTopology.CoverDeterminant
import ArborescentTopology.SubpathImports

/-!
# Reading a fundamental group character on routes with distinct endpoints
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

variable {X G : Type} [TopologicalSpace X] [AddCommGroup G] {o x y z : X}

/-- A homomorphism out of the fundamental groupoid into an additive group. -/
structure Weight (X G : Type) [TopologicalSpace X] [AddCommGroup G] where
  val : ∀ {x y : X}, Route x y → G
  trans : ∀ {x y z : X} (p : Route x y) (q : Route y z), val (p.trans q) = val p + val q

def onLoop (φ : FundamentalGroup X o →* Multiplicative G) (p : Route o o) :=
  (φ (.of p)).toAdd

theorem onLoop_trans (φ : FundamentalGroup X o →* Multiplicative G) (p q : Route o o) :
    onLoop φ (p.trans q) = onLoop φ p + onLoop φ q := by
  let a : FundamentalGroup X o := .of p
  let b : FundamentalGroup X o := .of q
  change (φ (b*a)).toAdd = (φ a).toAdd + (φ b).toAdd
  rw [map_mul,add_comm]; rfl

namespace Weight
open _root_.Path.Homotopic.Quotient

theorem refl (w : Weight X G) (x : X) : w.val (.refl x) = 0 := by
  have t := w.trans (.refl x) (.refl x)
  rw [refl_trans] at t
  exact add_left_cancel (t.symm.trans (add_zero _).symm)

theorem symm (w : Weight X G) (p : Route x y) : w.val p.symm = -w.val p := by
  have t := w.trans p p.symm
  rw [trans_symm,w.refl] at t
  exact eq_neg_of_add_eq_zero_right t.symm

def ofPaths (φ : FundamentalGroup X o →* Multiplicative G) (s : ∀ y, Route o y) :
    Weight X G where
  val {x y} p := onLoop φ (((s x).trans p).trans (s y).symm)
  trans {x y z} p q := by
    rw [← onLoop_trans]
    simp only [trans_assoc]
    rw [← trans_assoc (s y).symm (s y),symm_trans,refl_trans]

theorem ofPaths_loop (φ : FundamentalGroup X o →* Multiplicative G) (s : ∀ y, Route o y)
    (p : Route o o) : (ofPaths φ s).val p = onLoop φ p := by
  change onLoop φ (((s o).trans p).trans (s o).symm) = _
  rw [onLoop_trans,onLoop_trans,add_comm (onLoop φ (s o)),add_assoc,← onLoop_trans,trans_symm]
  have e : onLoop φ (.refl o) = 0 := by
    change (φ 1).toAdd = 0
    rw [map_one];rfl
  rw [e,add_zero]

theorem cast (w : Weight X G) (p : _root_.Path x y) {u v : X} (a : u = x) (b : v = y) :
    w.val (.mk (p.cast a b)) = w.val (.mk p) := by
  subst u v
  rfl

end Weight

end Jones.Arborescent.Pillow.Geometry.Periods
