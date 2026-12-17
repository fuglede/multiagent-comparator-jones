import ArborescentTopology.AtOne

/-!
# Compatible complementary wirings and cyclic transfer of the derivative
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram.AtOne

open Raw Raw.Moves Raw.Laurent Resolution Flow

def signature : Wiring → Column
  | .h => (1,0)
  | .v => (0,1)
  | .x => (-1,-1)
  | .ring => (0,0)

def Companion (p q : Wiring) (f : Flow) :=
  p.single q ∧ p.fits f ∧ q.fits (mate f)

instance (p q : Wiring) (f : Flow) : Decidable (Companion p q f) := by
  unfold Companion Wiring.single
  infer_instance

theorem rotate_companion (p q : Wiring) :
    ∀ f, Companion p.rotate q f → Companion p q.rotate (pullTurn f) := by
  cases p <;> cases q <;> decide

theorem translate_companion (p q : Wiring) (a b : Bool) :
    ∀ f, Companion p q f → Companion p q (pull a b f) := by
  cases p <;> cases q <;> cases a <;> cases b <;> decide

theorem join_companion (p q r : Wiring) :
    ∀ f, Companion (p.join q) r f →
      Companion p (q.join r) (left p q f) ∧ Companion q (p.join r) (right p q f) := by
  cases p <;> cases q <;> cases r <;> decide

theorem reverse_companion (p q : Wiring) :
    ∀ f, Companion p q f → Companion q p (mate f) := by
  cases p <;> cases q <;> decide

theorem signature_rotate (p : Wiring) : signature p.rotate = (signature p).swap := by
  cases p <;> rfl

theorem signature_join (p q : Wiring) (f : Flow) (u : (p.join q).fits f) :
    signature (p.join q) = combine (signature p) (signature q) := by
  cases p <;> cases q <;> first | rfl | exact False.elim u

theorem signature_close (p q : Wiring) (u : p.single q) :
    closeValue (signature p) (signature q) = 1 := by
  unfold Wiring.single at u
  cases p <;> cases q <;> first | rfl | simp at u

theorem exchange (x y : Column) : closeValue x y = closeValue y x := by
  simp only [closeValue,combine]
  ring

theorem exchange_turn (x y : Column) : closeValue x.swap y = closeValue x y.swap := by
  simp only [closeValue,combine,Prod.fst_swap,Prod.snd_swap]
  ring

theorem distribute (x y z : Column) :
    closeValue (x+y) z = closeValue x z + closeValue y z := by
  simp only [closeValue,combine,Prod.fst_add,Prod.snd_add]
  ring

theorem transfer_left (x y z : Column) :
    closeValue (combine x y) z = closeValue x (combine y z) := by
  simp only [closeValue,combine]
  ring

theorem transfer_right (x y z : Column) :
    closeValue (combine x y) z = closeValue y (combine x z) := by
  simp only [closeValue,combine]
  ring

end Jones.Arborescent.Pillow.Geometry.Diagram.AtOne
