import Statement

/-!
# Artin equivalence in a fixed braid group

This quotient keeps Artin relations separate from Markov stabilization.
Its classes can be multiplied and inverted without changing the strand count.
-/

namespace Jones

/-- Symmetric and transitive closure of the Artin moves. -/
inductive ArtinEq {n : Nat} : BraidWord n → BraidWord n → Prop where
  | ofStep {u v} : BraidStep u v → ArtinEq u v
  | refl (u) : ArtinEq u u
  | symm {u v} : ArtinEq u v → ArtinEq v u
  | trans {u v w} : ArtinEq u v → ArtinEq v w → ArtinEq u w

theorem ArtinEq.context {u v : BraidWord n} (h : ArtinEq u v) (p q : BraidWord n) :
    ArtinEq (p ++ u ++ q) (p ++ v ++ q) := by
  induction h with
  | ofStep h => exact .ofStep (.context p q h)
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem ArtinEq.append {u u' v v' : BraidWord n} (h : ArtinEq u u') (k : ArtinEq v v') :
    ArtinEq (u ++ v) (u' ++ v') := by
  exact .trans (by simpa using h.context [] v) (by simpa using k.context u' [])

theorem ArtinEq.markov {u v : BraidWord n} (h : ArtinEq u v) :
    MarkovEquivalent ⟨n, u⟩ ⟨n, v⟩ := by
  induction h with
  | ofStep h => exact .step (.artin h)
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

def artinSetoid (n : Nat) : Setoid (BraidWord n) :=
  ⟨ArtinEq, ⟨.refl, .symm, .trans⟩⟩

/-- The Artin quotient of fixed-width braid words. -/
def ArtinWord (n : Nat) := Quotient (artinSetoid n)

namespace ArtinWord

def ofWord (w : BraidWord n) : ArtinWord n := Quotient.mk _ w

theorem ofWord_eq_iff {u v : BraidWord n} : ofWord u = ofWord v ↔ ArtinEq u v :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := artinSetoid n) h⟩

instance : One (ArtinWord n) := ⟨ofWord []⟩

instance : Mul (ArtinWord n) :=
  ⟨fun u v => Quotient.liftOn₂ u v (fun a b => ofWord (a ++ b)) fun _ _ _ _ h k =>
    Quotient.sound (ArtinEq.append h k)⟩

@[simp] theorem ofWord_nil : ofWord ([] : BraidWord n) = 1 := rfl
@[simp] theorem ofWord_append (u v : BraidWord n) : ofWord (u ++ v) = ofWord u * ofWord v := rfl

theorem mul_assoc (a b c : ArtinWord n) : (a * b) * c = a * (b * c) := by
  induction a, b, c using Quotient.inductionOn₃ with
  | h u v w => exact congrArg ofWord (List.append_assoc u v w)

@[simp] theorem one_mul (a : ArtinWord n) : 1 * a = a := by
  refine Quotient.inductionOn (motive := fun (x : ArtinWord n) => 1 * x = x) a ?_
  intro u
  rfl

@[simp] theorem mul_one (a : ArtinWord n) : a * 1 = a := by
  refine Quotient.inductionOn (motive := fun (x : ArtinWord n) => x * 1 = x) a ?_
  intro u
  exact congrArg ofWord (List.append_nil u)

def generator (i : Fin n) (s : Sign) : ArtinWord n := ofWord [⟨i, s⟩]

theorem ofWord_cons (c : Crossing n) (w : BraidWord n) :
    ofWord (c :: w) = generator c.index c.sign * ofWord w := rfl

@[simp] theorem generator_mul_flip (i : Fin n) (s : Sign) :
    generator i s * generator i s.flip = 1 :=
  Quotient.sound (ArtinEq.ofStep (.cancel i s))

@[simp] theorem generator_flip_mul (i : Fin n) (s : Sign) :
    generator i s.flip * generator i s = 1 := by
  cases s <;> exact generator_mul_flip i _

theorem generator_braid (i j : Fin n) (h : i.val + 1 = j.val) :
    generator i .positive * generator j .positive * generator i .positive =
      generator j .positive * generator i .positive * generator j .positive :=
  Quotient.sound (ArtinEq.ofStep (.braid i j h))

theorem generator_commute (i j : Fin n) (h : i.val + 1 < j.val) :
    generator i .positive * generator j .positive =
      generator j .positive * generator i .positive :=
  Quotient.sound (ArtinEq.ofStep (.commute i j h))

def inverseWord : BraidWord n → BraidWord n
  | [] => []
  | c :: w => inverseWord w ++ [⟨c.index, c.sign.flip⟩]

theorem inverseWord_left (w : BraidWord n) : ofWord (inverseWord w) * ofWord w = 1 := by
  induction w with
  | nil => simp [inverseWord]
  | cons c w ih =>
    simp only [inverseWord, ofWord_append, ofWord_cons]
    change (ofWord (inverseWord w) * generator c.index c.sign.flip) *
      (generator c.index c.sign * ofWord w) = 1
    rw [mul_assoc, ← mul_assoc (generator c.index c.sign.flip), generator_flip_mul, one_mul, ih]

theorem inverseWord_right (w : BraidWord n) : ofWord w * ofWord (inverseWord w) = 1 := by
  induction w with
  | nil => simp [inverseWord]
  | cons c w ih =>
    simp only [inverseWord, ofWord_append, ofWord_cons]
    change (generator c.index c.sign * ofWord w) *
      (ofWord (inverseWord w) * generator c.index c.sign.flip) = 1
    rw [mul_assoc, ← mul_assoc (ofWord w), ih, one_mul, generator_mul_flip]

private theorem leftInv_eq_rightInv {a l r : ArtinWord n} (hl : l * a = 1) (hr : a * r = 1) :
    l = r := by
  rw [← mul_one l, ← hr, ← mul_assoc, hl, one_mul]

instance : Inv (ArtinWord n) :=
  ⟨fun a => Quotient.liftOn a (fun u => ofWord (inverseWord u)) (by
    intro u v huv
    have hu : ofWord u = ofWord v := Quotient.sound huv
    exact leftInv_eq_rightInv (by rw [← hu, inverseWord_left]) (inverseWord_right v))⟩

@[simp] theorem ofWord_inv (w : BraidWord n) : (ofWord w)⁻¹ = ofWord (inverseWord w) := rfl

@[simp] theorem inv_mul (a : ArtinWord n) : a⁻¹ * a = 1 := by
  exact Quotient.inductionOn (motive := fun (x : ArtinWord n) => x⁻¹ * x = 1) a inverseWord_left

@[simp] theorem mul_inv (a : ArtinWord n) : a * a⁻¹ = 1 := by
  exact Quotient.inductionOn (motive := fun (x : ArtinWord n) => x * x⁻¹ = 1) a inverseWord_right

@[simp] theorem inv_one : (1 : ArtinWord n)⁻¹ = 1 := rfl

@[simp] theorem inv_inv (a : ArtinWord n) : (a⁻¹)⁻¹ = a :=
  leftInv_eq_rightInv (inv_mul _) (inv_mul _)

@[simp] theorem inv_mul_rev (a b : ArtinWord n) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  apply leftInv_eq_rightInv (inv_mul _)
  rw [mul_assoc, ← mul_assoc b, mul_inv, one_mul, mul_inv]

@[simp] theorem generator_inv (i : Fin n) (s : Sign) :
    (generator i s)⁻¹ = generator i s.flip := rfl

/-- Equivalence generated by cycling products in the fixed-width quotient. -/
inductive Cyclic {n : Nat} : ArtinWord n → ArtinWord n → Prop where
  | refl (u) : Cyclic u u
  | cycle (u v) : Cyclic (u * v) (v * u)
  | symm {u v} : Cyclic u v → Cyclic v u
  | trans {u v w} : Cyclic u v → Cyclic v w → Cyclic u w

/-- A cyclic equivalence in the Artin quotient gives a conjugating braid. -/
theorem Cyclic.exists_intertwiner {a b : ArtinWord n} (h : Cyclic a b) :
    ∃ q : ArtinWord n, a*q = q*b := by
  induction h with
  | refl a => exact ⟨1,by simp⟩
  | cycle a b => exact ⟨a,mul_assoc a b a⟩
  | @symm a b _ ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q⁻¹,?_⟩
    calc
      b*q⁻¹ = (q⁻¹*(q*b))*q⁻¹ := by rw [← mul_assoc q⁻¹ q b,inv_mul,one_mul]
      _ = q⁻¹*((a*q)*q⁻¹) := by rw [← hq,mul_assoc]
      _ = q⁻¹*a := by rw [mul_assoc a,mul_inv,mul_one]
  | @trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨q,hq⟩ := ih₁
    obtain ⟨r,hr⟩ := ih₂
    refine ⟨q*r,?_⟩
    rw [← mul_assoc a,hq,mul_assoc q,hr,← mul_assoc q]

/-- Conjugate Artin classes are cyclically equivalent. -/
theorem Cyclic.of_intertwiner {a b q : ArtinWord n} (h : a*q = q*b) : Cyclic a b := by
  have move := Cyclic.cycle q (b*q⁻¹)
  rw [← mul_assoc q,← h,mul_assoc a,mul_inv,mul_one,mul_assoc b,inv_mul,mul_one] at move
  exact move

/-- Conjugation by an Artin braid. -/
def conjugate (q a : ArtinWord n) : ArtinWord n := (q*a)*q⁻¹

theorem conjugate_eq_iff {q a b : ArtinWord n} : conjugate q a = b ↔ q*a = b*q := by
  constructor
  · intro h
    rw [← h,conjugate,mul_assoc (q*a),inv_mul,mul_one]
  · intro h
    rw [conjugate,h,mul_assoc b,mul_inv,mul_one]

theorem conjugate_one (q : ArtinWord n) : conjugate q 1 = 1 := by
  rw [conjugate,mul_one,mul_inv]

theorem conjugate_mul_self (q a : ArtinWord n) : conjugate q a*q = q*a := by
  rw [conjugate,mul_assoc (q*a),inv_mul,mul_one]

theorem conjugate_mul (q a b : ArtinWord n) : conjugate q (a*b) = conjugate q a*conjugate q b := by
  apply conjugate_eq_iff.mpr
  rw [mul_assoc (conjugate q a),conjugate_mul_self,← mul_assoc (conjugate q a),
    conjugate_mul_self,mul_assoc]

theorem conjugate_inv (q a : ArtinWord n) : conjugate q a⁻¹ = (conjugate q a)⁻¹ := by
  apply conjugate_eq_iff.mpr
  simp only [conjugate,inv_mul_rev,inv_inv,mul_assoc,inv_mul,mul_one]

theorem conjugate_comp (p q a : ArtinWord n) : conjugate (p*q) a = conjugate p (conjugate q a) := by
  simp only [conjugate,inv_mul_rev,mul_assoc]

theorem conjugate_inv_cancel (q a : ArtinWord n) : conjugate q⁻¹ (conjugate q a) = a := by
  rw [← conjugate_comp,inv_mul,conjugate,one_mul,inv_one,mul_one]

theorem Cyclic.markov {a b : ArtinWord n} (h : Cyclic a b) {u v : BraidWord n}
    (hu : ofWord u = a) (hv : ofWord v = b) : MarkovEquivalent ⟨n, u⟩ ⟨n, v⟩ := by
  induction h generalizing u v with
  | refl _ => exact ((ofWord_eq_iff.mp (hu.trans hv.symm))).markov
  | cycle a b =>
    obtain ⟨a', ha⟩ := Quotient.exists_rep a
    obtain ⟨b', hb⟩ := Quotient.exists_rep b
    change ofWord a' = a at ha
    change ofWord b' = b at hb
    subst a
    subst b
    have h₁ : ArtinEq u (a' ++ b') := ofWord_eq_iff.mp hu
    have h₂ : ArtinEq (b' ++ a') v := ofWord_eq_iff.mp hv.symm
    exact .trans h₁.markov (.trans (.step (.cycle a' b')) h₂.markov)
  | symm _ ih => exact .symm (ih hv hu)
  | @trans _ b _ _ _ ih₁ ih₂ =>
    obtain ⟨w, hw⟩ := Quotient.exists_rep b
    exact .trans (ih₁ hu hw) (ih₂ hw hv)

end ArtinWord
end Jones
