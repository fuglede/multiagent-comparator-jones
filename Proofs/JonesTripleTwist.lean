import Init.Grind

/-!
# Repeated Jones polynomials under coherent three-strand twists

Polynomials are evaluated against arbitrary integer functions on exponents.
A collision at n and 0, the fourth-root test on the straight-through term,
and the sixth-root divisibility test one twist away imply
3 * |V₀(ζ₆)|² divides V₀(-1).
-/

namespace Jones.TripleTwist

abbrev Poly := List (Int × Int)

def eval (p : Poly) (f : Int → Int) : Int :=
  (p.map fun (e,c) => c * f e).sum

def translate (s : Int) (f : Int → Int) (i : Int) := f (i+s)

def twist (v a : Poly) (n : Int) (f : Int → Int) :=
  eval v (translate (6*n) f) + eval a (translate (3*n) f) - eval a (translate (6*n) f)

def Collision (v a : Poly) (n : Int) := ∀ f, twist v a n f = eval v f

def fourth (i : Int) : Int := if i%4=0 then 1 else if i%4=2 then -1 else 0

def test (a b c i : Int) : Int :=
  let r := i%6
  if r=0 then a else if r=1 then b else if r=2 then c else
  if r=3 then -a else if r=4 then -b else -c

def minusOne := test 1 (-1) 1
def realPart := test 1 0 (-1)
def rootPart := test 0 1 1

/-- Norm of u+vζ in the basis 1,ζ for ζ²=ζ-1. -/
def norm (u v : Int) := u*u+u*v+v*v

theorem eval_neg (p : Poly) (f : Int → Int) :
    eval p (fun i => -f i) = -eval p f := by
  induction p with
  | nil => simp [eval]
  | cons x p ih =>
    simp only [eval,List.map_cons,List.sum_cons] at *
    grind only

theorem even {p a : Poly} {n : Int} (col : Collision p a n)
    (fp : eval p fourth ≠ 0) (fa : ∀ s, eval a (translate s fourth) = 0) :
    n%2=0 := by
  apply Classical.byContradiction
  intro h
  have neg : translate (6*n) fourth = fun i => -fourth i := by
    funext i
    unfold translate fourth
    split <;> repeat' first | omega | split
  have e := col fourth
  unfold twist at e
  rw [fa,fa,neg,eval_neg] at e
  omega

private theorem periodic (a b c k : Int) :
    translate (6*k) (test a b c) = test a b c := by
  funext i
  simp only [translate,test,show (i+6*k)%6=i%6 by omega]

private theorem half (a b c : Int) :
    translate 3 (test a b c) = fun i => -test a b c i := by
  funext i
  unfold translate test
  dsimp only
  split <;> repeat' first | omega | split

private theorem weighted (p : Poly) (a b c k : Int) :
    eval p (translate (6*k) fun i => i*test a b c i) =
    eval p (fun i => i*test a b c i) + 6*k * eval p (test a b c) := by
  induction p with
  | nil => simp [eval]
  | cons x p ih =>
    have step := congrFun (periodic a b c k) x.1
    simp only [eval,List.map_cons,List.sum_cons,translate] at *
    grind only

theorem adjacent {p a : Poly} {n : Int} (col : Collision p a n)
    (hn : n ≠ 0) (en : n%2=0) (x y z : Int) :
    twist p a 1 (test x y z) = -3 * eval p (test x y z) := by
  have e := col (fun i => i*test x y z i)
  unfold twist at e ⊢
  rw [weighted, show 3*n = 6*(n/2) by omega, weighted, weighted] at e
  have mul : n*(eval a (test x y z) - 2*eval p (test x y z)) = 0 := by
    have q : 2*(n/2)=n := by omega
    grind only
  have diff := (Int.mul_eq_zero.mp mul).resolve_left hn
  rw [periodic,show 3*(1 : Int) = 3 by decide,half,eval_neg]
  omega

theorem obstruction {p a : Poly} {n : Int} (col : Collision p a n)
    (hn : n ≠ 0) (fp : eval p fourth ≠ 0)
    (fa : ∀ s, eval a (translate s fourth) = 0)
    (sixth : norm (twist p a 1 realPart) (twist p a 1 rootPart) ∣ twist p a 1 minusOne) :
    3 * norm (eval p realPart) (eval p rootPart) ∣ eval p minusOne := by
  have adj := adjacent col hn (even col fp fa)
  unfold realPart rootPart minusOne at *
  rw [adj,adj,adj] at sixth
  obtain ⟨k,h⟩ := sixth
  refine ⟨-k,?_⟩
  unfold norm at *
  grind only

def through : Poly → Poly
  | [] => []
  | (e,c)::v => (e+1,c)::(e-1,c)::through v

theorem through_fourth (v : Poly) (s : Int) :
    eval (through v) (translate s fourth) = 0 := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    obtain ⟨e,c⟩ := x
    have opp : translate s fourth (e+1) = -translate s fourth (e-1) := by
      unfold translate fourth
      split <;> repeat' first | omega | split
    simp only [through,eval,List.map_cons,List.sum_cons,opp] at *
    grind only

theorem nine_dvd {p : Poly} {n : Int} (v : Poly)
    (hn : n ≠ 0) (fp : eval p fourth ≠ 0)
    (third : 3 ∣ eval p minusOne → 3 ∣ norm (eval p realPart) (eval p rootPart))
    (sixth : norm (twist p (through v) 1 realPart) (twist p (through v) 1 rootPart) ∣
      twist p (through v) 1 minusOne) (col : Collision p (through v) n) :
    9 ∣ eval p minusOne := by
  have h := obstruction col hn fp (through_fourth v) sixth
  obtain ⟨k,hk⟩ := third (Int.dvd_trans (Int.dvd_mul_right _ _) h)
  exact Int.dvd_trans ⟨k,by rw [hk]; grind only⟩ h

theorem determinant_one {p : Poly} {n : Int} (v : Poly)
    (hn : n ≠ 0) (fp : eval p fourth ≠ 0)
    (det : eval p minusOne = 1 ∨ eval p minusOne = -1)
    (sixth : norm (twist p (through v) 1 realPart) (twist p (through v) 1 rootPart) ∣
      twist p (through v) 1 minusOne) : ¬ Collision p (through v) n := by
  intro col
  have three : (3 : Int) ∣ eval p minusOne :=
    Int.dvd_trans (Int.dvd_mul_right _ _) (obstruction col hn fp (through_fourth v) sixth)
  omega

end Jones.TripleTwist
