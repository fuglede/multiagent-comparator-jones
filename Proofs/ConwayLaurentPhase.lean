import Proofs.ConwayLaurent

/-!
For a column with common exponential exp(dh/4) and constant phase
ζ^r, where ζ = exp(iπ/4), normalize each term A^n to
(-1)^((n-r)/4) exp((n-d)h/4). All exponents really are r modulo 4.
Nothing is assumed about either the diagram or the chosen framing.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace Laurent

def sign (k : Int) : Int := if k%8 < 4 then 1 else -1

theorem signs (k : Int) : sign k = 1 ∨ sign k = -1 := by unfold sign; split <;> simp
theorem sign_mul (k m : Int) (a : k%4 = 0) (b : m%4 = 0) :
    sign (k+m) = sign k * sign m := by
  unfold sign; split <;> split <;> split <;> omega
theorem sign_neg (k : Int) : sign (k-4) = -sign k := by
  unfold sign; split <;> split <;> omega

def norm (r d : Int) : Poly → Poly
  | [] => []
  | (a,n)::t => (a * sign (n-r),n-d) :: norm r d t

def Support (p : Poly) (r : Int) := ∀ v ∈ p, (v.2-r)%4 = 0

structure Good (p : Poly) (r d : Int) (x : J) : Prop where
  ok : Support p r
  value : jet (norm r d p) = x

variable {p q : Poly} {r s d e : Int} {x y : J}

theorem norm_add (p q : Poly) (r d : Int) :
    norm r d (p++q) = norm r d p ++ norm r d q := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    obtain ⟨a,n⟩ := v; simp [norm,ih]

theorem norm_neg (p : Poly) (r d : Int) :
    norm (r+4) d p = times (-1) 0 (norm r d p) := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    obtain ⟨a,n⟩ := v
    rw [norm,ih,norm,times,show n-(r+4)=n-r-4 by omega,sign_neg]
    simp; grind

theorem norm_times (a n : Int) (h : (n-r)%4 = 0) (m : Support q s) (d e : Int) :
    Support (times a n q) (r+s) ∧ norm (r+s) (d+e) (times a n q) =
      times (a*sign (n-r)) (n-d) (norm s e q) := by
  induction q with
  | nil => exact ⟨by simp [Support,times],rfl⟩
  | cons v q ih =>
    obtain ⟨b,k⟩ := v
    have j : (k-s)%4 = 0 := m (b,k) (by simp)
    obtain ⟨t,l⟩ := ih (fun w z => m w (by simp [z]))
    rw [times]
    constructor
    · intro w g
      rcases List.mem_cons.mp g with g|g
      · subst w; dsimp; omega
      exact t w g
    · rw [norm,l,norm,times,show n+k-(r+s)=n-r+(k-s) by omega,sign_mul _ _ h j]
      congr 2 <;> grind

theorem sup_add (i : Support p r) (j : Support q r) : Support (p++q) r := by
  intro v t
  exact (List.mem_append.mp t).elim (i v) (j v)

theorem norm_product (u : Support p r) (m : Support q s) (d e : Int) :
    Support (product p q) (r+s) ∧ norm (r+s) (d+e) (product p q) =
      product (norm r d p) (norm s e q) := by
  induction p with
  | nil => exact ⟨by simp [Support,product],rfl⟩
  | cons v p ih =>
    obtain ⟨a,n⟩ := v
    obtain ⟨t,l⟩ := ih (fun w z => u w (by simp [z]))
    obtain ⟨b,j⟩ := norm_times a n (show (n-r)%4 = 0 from u (a,n) (by simp)) m d e
    rw [product]
    exact ⟨sup_add b t,by rw [norm_add,j,l,norm,product]⟩

theorem Good.plus (h : Good p r d x) (g : Good q r d y) :
    Good (p++q) r d (add x y) :=
  ⟨sup_add h.ok g.ok,by rw [norm_add,jet_add,h.value,g.value]⟩

theorem Good.flip (h : Good p r d x) : Good p (r+4) d (neg x) := by
  constructor
  · intro v m
    have := h.ok v m
    omega
  · rw [norm_neg,jet_times,h.value]
    apply eqJ <;> simp only [atom,mul,neg] <;> grind

theorem Good.prod (h : Good p r d x) (g : Good q s e y) :
    Good (product p q) (r+s) (d+e) (mul x y) := by
  obtain ⟨i,j⟩ := norm_product h.ok g.ok d e
  exact ⟨i,by rw [j,jet_product,h.value,g.value]⟩

theorem weight_norm (p : Poly) (r d : Int) (f : Int → Int) :
    weight (norm r d p) f = weight p (fun n => sign (n-r)*f (n-d)) := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    obtain ⟨a,n⟩ := v
    rw [norm,weight,ih,weight]
    grind

theorem phase_atom (a k : Int) (h : a = 1 ∨ a = -1) : Phase (atom a k) := by
  rcases h with rfl|rfl <;> constructor
  all_goals first | decide +kernel | (simp only [kappa,atom]; grind)

theorem Good.monomial (m : Good p r d x) (a k : Int) (u : a = 1 ∨ a = -1)
    (h : ∀ n, coeff p n = if n = k then a else 0) : Phase x := by
  have E : ∀ n, coeff (norm r d p) n = if n = k-d then a*sign (k-r) else 0 := by
    intro n
    rw [coeff,weight_norm,single p a k h]
    by_cases g : n = k-d
    · simp [g]
    · simp [g,Ne.symm g]
  rw [← m.value,single_jet _ _ _ E]
  apply phase_atom
  have := signs (k-r)
  grind

end Laurent

end Jones.Arborescent.Raw
