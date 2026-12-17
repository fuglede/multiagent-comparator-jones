import ArborescentTopology.ThreeSwaps

/-!
# The semigroup of relative classes and its cyclic closure
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

def relativeSetoid : Setoid (Set Ball) :=
  ⟨Ball.Relative,Ball.Relative.refl,Ball.Relative.symm,Ball.Relative.trans⟩

def ambientSetoid : Setoid (Set Model) :=
  ⟨Ambient,Screen.ambient_refl,Ambient.symm,Ambient.trans⟩

def Tangle := Quotient relativeSetoid
def LinkClass := Quotient ambientSetoid

def openClass (a : Set Ball) : Tangle := Quotient.mk relativeSetoid a
def linkClass (a : Set Model) : LinkClass := Quotient.mk ambientSetoid a

instance : Mul Tangle := ⟨Quotient.map₂ (sa := relativeSetoid) (sb := relativeSetoid)
  (sc := relativeSetoid) SumBall.join (fun _ _ h _ _ k => join_relative h k)⟩

instance : Semigroup Tangle where
  mul_assoc x y z := by
    obtain ⟨a,rfl⟩ := Quotient.exists_rep (s := relativeSetoid) x
    obtain ⟨b,rfl⟩ := Quotient.exists_rep (s := relativeSetoid) y
    obtain ⟨c,rfl⟩ := Quotient.exists_rep (s := relativeSetoid) z
    exact Quotient.sound (s := relativeSetoid) (join_associate a b c)

def sew : Tangle → Tangle → LinkClass :=
  Quotient.map₂ (sa := relativeSetoid) (sb := relativeSetoid) (sc := ambientSetoid)
    numerator (fun _ _ h _ _ k => numerator_relative h k)

theorem open_iff {a b : Set Ball} : openClass a = openClass b ↔ Ball.Relative a b :=
  ⟨Quotient.exact (s := relativeSetoid),Quotient.sound (s := relativeSetoid)⟩

theorem link_iff {a b : Set Model} : linkClass a = linkClass b ↔ Ambient a b :=
  ⟨Quotient.exact (s := ambientSetoid),Quotient.sound (s := ambientSetoid)⟩

theorem class_join (a b : Set Ball) :
    openClass (SumBall.join a b) = openClass a * openClass b := rfl

theorem class_close (a b : Set Ball) :
    linkClass (numerator a b) = sew (openClass a) (openClass b) := rfl

theorem sew_assoc (x y z : Tangle) : sew (x*y) z = sew x (y*z) := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep (s := relativeSetoid) x
  obtain ⟨b,rfl⟩ := Quotient.exists_rep (s := relativeSetoid) y
  obtain ⟨c,rfl⟩ := Quotient.exists_rep (s := relativeSetoid) z
  exact link_iff.mpr (associate a b c)

theorem sew_comm (x y : Tangle) : sew x y = sew y x := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep (s := relativeSetoid) x
  obtain ⟨b,rfl⟩ := Quotient.exists_rep (s := relativeSetoid) y
  exact link_iff.mpr (numerator_swap a b)

theorem sew_rotate (x y z : Tangle) : sew x (y*z) = sew y (z*x) := by
  rw [sew_comm,sew_assoc]

def letter (b : Bool) := openClass (generator b)

theorem relation (b : Bool) :
    letter b * letter (!b) * letter b = letter (!b) * letter b * letter (!b) := by
  cases b
  · exact open_iff.mpr third_move
  exact open_iff.mpr third_move.symm

end Jones.Arborescent.Pillow.Geometry.Weave
