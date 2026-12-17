import ArborescentTopology.StripSweep

/-!
# Row identities with inactive columns and arbitrary sublinks
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

open Sum

variable {ι κ μ ν : Type}

open Model.Part

namespace Strip

def step (s z i j a b : Bool) : Bridge :=
  if a && b then .exchange s z i j else .straight

def site (s x h i t : Bool) : Tile :=
  if t then .cross s x h i else .blank

def turn (r t a : Bool) : Tile := if a then .elbow r t else .blank

theorem transit (ι : Type) (s x y z h i j a b w : Bool) (p : w → a → b → Coherent x y z) :
    Slide ι (site s x h i (w && a)) (site s y h j (w && b))
      (site s y h j (w && b)) (site s x h i (w && a))
      (step s z i j a b) (step s z i j a b) := by
  cases w
  · exact slide_empty ι _
  cases a <;> cases b
  · exact slide_empty ι _
  · exact slide_blank' ι _
  · exact slide_blank ι _
  exact slide_three ι _ _ _ _ (p rfl rfl rfl)

theorem join_turns (ι : Type) (s z i j t u w : Bool) (p : t = u → j = !i) :
    Slide ι (turn true t w) (turn false u w) (turn true u w) (turn false t w)
      (step s z i j (w && !t) (w && !u)) (step s z i j (w && t) (w && u)) := by
  cases w
  · exact slide_empty ι .straight
  cases t <;> cases u
  · rw [p rfl]
    exact join_lower ι s z i
  · exact join_opposite ι false true
  · exact join_opposite ι true false
  rw [p rfl]
  exact join_upper ι s z i

def Facing (r t h i : Bool) := h = if r = t then !i else i

theorem attach (ι : Type) (s z h i j t r w b : Bool) (p : Facing r t h i) :
    Slide ι (turn r t w) (site s z h j (w && r && b))
      (site s z h j (w && !r && b)) (turn r t w)
      (step s z i j (w && !t) b) (step s z i j (w && t) b) := by
  cases w
  · exact slide_empty ι .straight
  cases b
  · simp only [Bool.and_false,step,site,Bool.false_eq_true,ite_false]
    exact slide_blank ι _
  rw [show h = _ from p]
  cases t <;> cases r
  · exact lower_left ι s z i j
  · exact lower_right ι s z i j
  · exact upper_left ι s z i j
  exact upper_right ι s z i j

theorem attach_second (ι : Type) (s z h i j t r w a : Bool) (p : Facing r t h j) :
    Slide ι (site s (!z) h i (w && !r && a)) (turn r t w)
      (turn r t w) (site s (!z) h i (w && r && a))
      (step s z i j a (w && !t)) (step s z i j a (w && t)) := by
  have g : Facing (!r) t (!h) j := by
    unfold Facing at *
    rw [p]
    cases r <;> cases t <;> simp
  have v := (attach ι (!s) (!z) (!h) j i t (!r) w a g).flip
  have k (t : Bool) : (step (!s) (!z) j i t a).flip = step s z i j a t := by
    cases t <;> cases a <;> simp [step,Bridge.flip]
  rw [k,k,Bool.not_not] at v
  have e (u : Bool) : (site (!s) (!z) (!h) i u).flip = site s (!z) h i u := by
    cases u <;> simp [site,Tile.flip]
  have f : (turn (!r) t w).flip = turn r t w := by cases w <;> simp [turn,Tile.flip]
  rwa [e,e,f] at v

end Strip

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
