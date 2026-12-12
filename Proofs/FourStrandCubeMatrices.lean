import Proofs.FourStrandEndObstruction
import Proofs.QuadraticExtension

/-!
The reduced three-strand matrix at y = -t a primitive cube root.
At trace -2 the matrix is scalar, and the exchange pairing on
any factorization of that matrix belongs to a seven-element set.
The 24 matrices used in the proof are checked for closure by the kernel.
-/

namespace Jones.TL₄.CubeRoot

open Lean.Grind Exchange MatrixTraceDerivatives

abbrev E := Quadratic (-1 : Int) (-1)
abbrev t : E := ⟨0,-1⟩
abbrev ti : E := ⟨1,1⟩

/-- The possible values of (1+t+t²) times the exchange trace.
The two coordinates are in the basis 1, ω with ω² = -1-ω. -/
def values : List E :=
  [⟨-4,-2⟩, ⟨-2,-1⟩, ⟨2,1⟩, ⟨4,2⟩, ⟨-6,3⟩, ⟨0,6⟩, ⟨6,9⟩]

def Allowed (p : E) : Prop := p ∈ values

private structure Mat where
  a : E
  b : E
  c : E
  d : E
  deriving DecidableEq

private def Mat.full (x : Mat) : Block E := ⟨x.a,x.b,x.c,x.d,0,0⟩
private def take (x : Block E) : Mat := ⟨x.a,x.b,x.c,x.d⟩

private def Mat.neg (x : Mat) : Mat := ⟨-x.a,-x.b,-x.c,-x.d⟩
private def times (x z : Mat) : Mat :=
  ⟨x.a*z.a+x.b*z.c, x.a*z.b+x.b*z.d, x.c*z.a+x.d*z.c, x.c*z.b+x.d*z.d⟩

private def minusOne : Mat := ⟨-1,0,0,-1⟩

private def partner (x : Mat) : Mat :=
  let det := x.a*x.d-x.b*x.c
  let inv : E := ⟨det.real-det.imag,-det.imag⟩
  ⟨-inv*x.d,inv*x.b,inv*x.c,-inv*x.a⟩

-- The matrices of 1, a, a² and aⁱ b aʲ for 0 ≤ i,j ≤ 2,
-- and their negatives.
private def matrices : List Mat :=
  let half : List Mat := [
    ⟨⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩⟩,
    ⟨⟨0,1⟩, ⟨1,0⟩, ⟨0,0⟩, ⟨1,0⟩⟩,
    ⟨⟨-1,-1⟩, ⟨1,1⟩, ⟨0,0⟩, ⟨1,0⟩⟩,
    ⟨⟨1,0⟩, ⟨0,0⟩, ⟨0,-1⟩, ⟨0,1⟩⟩,
    ⟨⟨0,1⟩, ⟨1,0⟩, ⟨1,1⟩, ⟨0,0⟩⟩,
    ⟨⟨-1,-1⟩, ⟨1,1⟩, ⟨-1,0⟩, ⟨1,1⟩⟩,
    ⟨⟨0,0⟩, ⟨0,1⟩, ⟨0,-1⟩, ⟨0,1⟩⟩,
    ⟨⟨0,0⟩, ⟨0,1⟩, ⟨1,1⟩, ⟨0,0⟩⟩,
    ⟨⟨0,0⟩, ⟨0,1⟩, ⟨-1,0⟩, ⟨1,1⟩⟩,
    ⟨⟨0,-1⟩, ⟨-1,0⟩, ⟨0,-1⟩, ⟨0,1⟩⟩,
    ⟨⟨1,1⟩, ⟨-1,-1⟩, ⟨1,1⟩, ⟨0,0⟩⟩,
    ⟨⟨-1,0⟩, ⟨0,0⟩, ⟨-1,0⟩, ⟨1,1⟩⟩]
  half ++ half.map Mat.neg

private def next (x : Mat) (i : Fin 2) (s : Sign) :=
  take (step t ti ⟨i,s⟩ x.full)

private def checks (x : Mat) : Bool :=
  decide (next x 0 .positive ∈ matrices ∧ next x 1 .positive ∈ matrices ∧
          next x 0 .negative ∈ matrices ∧ next x 1 .negative ∈ matrices ∧
          (x.a+x.d = -2 → x = minusOne) ∧ times (partner x) x = minusOne ∧
          pairing t ti x.full (partner x).full ∈ values)

set_option maxHeartbeats 1500000 in
private theorem table : matrices.all checks = true := by decide +kernel

private theorem valid (x : Mat) (mem : x ∈ matrices) :
    (∀ i s, next x i s ∈ matrices) ∧
    (x.a+x.d = -2 → x = minusOne) ∧ times (partner x) x = minusOne ∧
    Allowed (pairing t ti x.full (partner x).full) := by
  have check := List.all_eq_true.mp table x mem
  unfold checks at check
  obtain ⟨a,b,c,d,rest⟩ := _root_.of_decide_eq_true check
  refine ⟨?_,rest⟩
  intro i s
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> cases s
  all_goals assumption

private theorem mem (w : BraidWord 2) : take (block t ti w) ∈ matrices := by
  induction w with
  | nil => decide +kernel
  | cons l w ih =>
    obtain ⟨i,s⟩ := l
    have r := (valid _ ih).1 i s
    by_cases h : i.val = 0 <;> cases s <;>
      simpa only [block, next, step, h, ite_true, ite_false, take, Mat.full] using r

private theorem append (g h : BraidWord 2) :
    take (block t ti (g ++ h)) = times (take (block t ti g)) (take (block t ti h)) := by
  induction g with
  | nil => simp only [List.nil_append, block, take, times]; congr 1 <;> grind only
  | cons l g ih =>
    obtain ⟨i,s⟩ := l
    simp only [take, times, Mat.mk.injEq] at ih
    by_cases idx : i.val = 0 <;> cases s <;>
      simp only [List.cons_append, block, step, idx, ite_true, ite_false, take, times, Mat.mk.injEq] <;>
      grind only

private theorem partner_eq (x z : Mat) (inv : times (partner x) x = minusOne)
    (prod : times x z = minusOne) : z = partner x := by
  have h : times (times (partner x) x) z = times (partner x) (times x z) := by
    simp only [times, Mat.mk.injEq]
    grind only
  rw [inv, prod] at h
  simp only [times, minusOne, Mat.mk.injEq] at h
  cases z
  generalize partner x = y at *
  cases y
  simp only [Mat.mk.injEq] at *
  grind only

theorem scalar (g h : BraidWord 2) (tr : (block t ti (g ++ h)).trace = -2) :
    let a := block t ti (g ++ h)
    (a.a = -1 ∧ a.b = 0 ∧ a.c = 0 ∧ a.d = -1) ∧
      Allowed (pairing t ti (block t ti g) (block t ti h)) := by
  have eq := (valid _ (mem (g ++ h))).2.1 tr
  constructor
  · simpa only [take,minusOne, Mat.mk.injEq] using eq
  · rw [append] at eq
    obtain ⟨inv,ok⟩ := (valid _ (mem g)).2.2
    have other := partner_eq _ _ inv eq
    change Allowed (pairing t ti (take (block t ti g)).full (take (block t ti h)).full)
    rw [other]
    exact ok

end Jones.TL₄.CubeRoot
