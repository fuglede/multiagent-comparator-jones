import ArborescentTopology.ClaspTests

/-!
# Two alternating colorings of any single cyclic traversal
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

def spin (b : Bool) : ℝ := if b then -1 else 1

theorem flip_spin (b) : spin (!b) = -spin b := by cases b <;> simp [spin]

theorem xor_spin (b c) : spin (b ^^ c) = spin b * spin c := by cases b <;> cases c <;> norm_num [spin]

theorem spin_inj : Function.Injective spin := by
  rintro (_|_) (_|_) <;> norm_num [spin]

theorem even_changes (π : Equiv.Perm (Visit n)) (f : Visit n → Bool) :
    ∏ v, spin (changeAt π f v) = 1 := by
  simp only [changeAt,xor_spin,Finset.prod_mul_distrib]
  rw [Equiv.prod_comp π.symm (fun i => spin (f i)),← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ => by cases f v <;> norm_num [spin]

def encode (π : Equiv.Perm (Visit n)) (o : Visit n) (f : Visit n → Bool) (v : Visit n) :=
  if v = o then f v else changeAt π f v

theorem encode_inj (p : Cyclic π) (o : Visit n) : Function.Injective (encode π o) := by
  intro f g t
  have a : f o = g o := by simpa [encode] using congrFun t o
  have q : {v | f v = g v} = Set.univ := by
    refine p _ ⟨o,a⟩ ?_
    intro v (b : f v = g v)
    by_cases h : π v = o
    · rw [h];exact a
    have j := congrFun t (π v)
    simpa [encode,h,changeAt,b] using j
  exact funext fun v => show v ∈ {w | f w = g w} by rw [q];trivial

def Alternating (π : Equiv.Perm (Visit n)) (f : Visit n → Bool) :=
  ∀ v, changeAt π f v = true

theorem fill (p : Cyclic π) (o : Visit n) (b : Bool) :
    ∃ f, Alternating π f ∧ f o = b := by
  obtain ⟨f,w⟩ := Finite.injective_iff_surjective.mp (encode_inj p o)
    (fun v => if v = o then b else true)
  have h (v) (l : v ≠ o) : changeAt π f v = true := by simpa [encode,l] using congrFun w v
  refine ⟨f,?_,by simpa [encode] using congrFun w o⟩
  intro v
  by_cases t : v = o
  · subst v
    have a : (∏ i : Visit n, spin (changeAt π f i)) = ∏ _i : Visit n, spin true := by
      rw [even_changes,Finset.prod_const,Finset.card_univ,Fintype.card_prod,
        Fintype.card_bool,mul_comm,pow_mul]
      simp [spin]
    have c := Finset.mem_univ o
    rw [← Finset.mul_prod_erase _ _ c,← Finset.mul_prod_erase _ (fun _ => spin true) c] at a
    have u : (∏ i ∈ Finset.univ.erase o, spin (changeAt π f i)) =
        ∏ _i ∈ Finset.univ.erase o, spin true :=
      Finset.prod_congr rfl fun _ m => congrArg spin (h _ (Finset.mem_erase.mp m).1)
    rw [u] at a
    exact spin_inj (mul_right_cancel₀ (by simp [spin]) a)
  exact h v t

theorem alternating_count (p : Cyclic π) (o : Visit n) :
    Fintype.card {f // Alternating π f} = 2 := by
  let k (f : {f // Alternating π f}) := f.val o
  have h : Function.Bijective k := by
    constructor
    · intro a b d
      exact Subtype.ext (from_changes p o d (fun v => (a.prop v).trans (b.prop v).symm))
    intro b
    obtain ⟨f,u,v⟩ := fill p o b
    exact ⟨⟨f,u⟩,v⟩
  exact (Fintype.card_congr (Equiv.ofBijective k h)).trans Fintype.card_bool

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
