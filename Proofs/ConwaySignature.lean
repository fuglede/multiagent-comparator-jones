import Proofs.ConwayTwoFillings

/-!
Signatures by maximal ranks of definite restrictions of an integral
form. The two forms come from symmetrizing the original Seifert
pairings. Congruence invariance and both dual witnesses are derived.
-/
namespace Jones.Arborescent.Band
open Lean.Grind

variable {ι κ : Type}

def Linear (f : Lattice ι → Lattice κ) :=
  ∀ x n y, f (axpy x n y) = axpy (f x) n (f y)

def Restricts (A : Form ι) (s : Int) (n : Nat) :=
  ∃ f : Lattice (Fin n) → Lattice ι, Linear f ∧
    ∀ x, (∃ i, x i ≠ 0) → 0 < s * A (f x) (f x)

theorem restrict_iff {A B : Form ι} (h : Congruent A B) (s : Int) (n : Nat) :
    Restricts A s n ↔ Restricts B s n := by
  obtain ⟨f,g,u,v,m,k⟩ := h
  have inv : Linear g := by
    intro x n y
    rw [← u (axpy (g x) n (g y)),m,v,v]
  constructor
  · rintro ⟨a,t,l⟩
    refine ⟨fun x => g (a x),fun x n y => ?_,fun x z => ?_⟩
    · dsimp only; rw [t,inv]
    · rw [← k,v]; exact l x z
  · rintro ⟨a,t,l⟩
    refine ⟨fun x => f (a x),fun x n y => ?_,fun x z => ?_⟩
    · dsimp only; rw [t,m]
    · rw [k]; exact l x z

open Classical in
noncomputable def rank (A : Form ι) (s : Int) : Nat → Nat
  | 0 => 0
  | n+1 => if Restricts A s (n+1) then n+1 else rank A s n

theorem maximal (A : Form ι) (s : Int) (n : Nat) :
    rank A s n ≤ n ∧ Restricts A s (rank A s n) ∧
      ∀ k, k ≤ n → Restricts A s k → k ≤ rank A s n := by
  induction n with
  | zero =>
    rw [rank]
    refine ⟨by omega,⟨fun _ _ => 0,?_,?_⟩,by intros; omega⟩
    · intro x n y; funext j; simp [axpy]
    · rintro x ⟨i,_⟩; exact Fin.elim0 i
  | succ n i =>
    rw [rank]
    split
    · exact ⟨by omega,by assumption,fun _ e _ => e⟩
    · refine ⟨by have := i.1; omega,i.2.1,fun k h l => ?_⟩
      by_cases e : k = n+1
      · subst k; contradiction
      exact i.2.2 _ (by omega) l

theorem rank_eq {A B : Form ι} (h : Congruent A B) (s : Int) (n : Nat) :
    rank A s n = rank B s n := by
  obtain ⟨a,b,c⟩ := maximal A s n
  obtain ⟨d,e,f⟩ := maximal B s n
  exact Nat.le_antisymm (f _ a ((restrict_iff h s _).mp b))
    (c _ d ((restrict_iff h s _).mpr e))

noncomputable def signature {n : Nat} (A : Form (Fin n)) : Rat :=
  (rank A 1 n:Rat) - (rank A (-1) n:Rat)

theorem invariant {n : Nat} {A B : Form (Fin n)} (h : Congruent A B) :
    signature A = signature B := by
  unfold signature; rw [rank_eq h,rank_eq h]

def symmetrize (a : Form ι) : Form ι := fun x y => a x y + a y x

structure Bilinear (a : Form ι) : Prop where
  left : ∀ x n y z, a (axpy x n y) z = a x z + n*a y z
  right : ∀ x n y z, a z (axpy x n y) = a z x + n*a z y

theorem sym_even {a : Form ι} (u : Bilinear a) : Even (symmetrize a) := by
  constructor
  · intro x y; simp only [symmetrize]; omega
  · intro x n y z; simp only [symmetrize,u.left,u.right]; grind
  · intro x; exact ⟨a x x,by unfold symmetrize; omega⟩

def Functional (p : Lattice ι → Int) :=
  ∀ x n y, p (axpy x n y) = p x + n*p y

def Perfect (a : Form ι) :=
  ∀ p : Lattice ι → Int, Functional p → ∃ w, Dual a p w

theorem changed {a b : Form ι} {p : Lattice ι → Int} {s : Int}
    (h : ∀ x y, b x y = a x y + s*p x*p y) :
    Change (symmetrize a) (symmetrize b) p s := by
  intro x y
  simp only [symmetrize,h]; grind

end Jones.Arborescent.Band
