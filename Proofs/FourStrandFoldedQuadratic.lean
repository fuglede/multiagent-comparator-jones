import Proofs.FourStrandProperPowers

/-!
# An integral quadratic obstruction on the folded word

At -1, use coordinates (u₀-u₂,u₁,u₂) for the standard Burau block.
The top two coordinates transform by the folded matrix, while the
last row has the form (x,y,1). A seventh integer h suffices to
recover the difference of the two trace derivatives.
-/

namespace Jones.TL₄.FoldedQuadratic

open FirstJet Lean.Grind

structure Data where
  a : Int
  b : Int
  c : Int
  d : Int
  x : Int
  y : Int
  h : Int

def step (i : Crossing 3) (z : Data) : Data :=
  let s := i.sign.exponent
  if i.index.val = 1 then
    {z with c := z.c-s*z.a, d := z.d-s*z.b}
  else
    let r := {z with a := z.a+s*z.c, b := z.b+s*z.d}
    if i.index.val = 0 then r else
      {r with x := z.x-s*z.c, y := z.y-s*z.d, h := z.h-s+s*(z.c*z.y-z.d*z.x)}

def data : BraidWord 3 → Data
  | [] => ⟨1,0,0,1,0,0,0⟩
  | i::w => step i (data w)

theorem det (w : BraidWord 3) : (data w).a*(data w).d-(data w).b*(data w).c = 1 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [data]
    unfold step
    split <;> dsimp <;> try split
    all_goals grind

private abbrev t := monomialJet 1
private abbrev ti := monomialJet (-1)

private def Models (z : Data) (u v r : Int) (s : Column3 Jet) (f : Column2 Jet) : Prop :=
  let m := z.x*u+z.y*v
  let l := z.a*u+z.b*v
  let n := z.c*u+z.d*v
  (f .parallel).value = l ∧ (f .nested).value = n ∧
  (s 0).value = l+m+r ∧ (s 1).value = n ∧ (s 2).value = m+r ∧
  (s 0).slope = (s 2).slope+(f .parallel).slope+m-z.h*l-
    (z.a*z.y-z.b*z.x)*(m+2*r)+(1-z.a-z.b)*r ∧
  (s 1).slope = (f .nested).slope+m-z.h*n-
    (z.c*z.y-z.d*z.x)*(m+2*r)+(1-z.c-z.d)*r ∧
  (u = 0 → v = 0 → (f .parallel).slope = 0 ∧ (f .nested).slope = 0 ∧ (s 2).slope = (2*z.h-z.x-z.y)*r)

private theorem jadd (x y : Jet) : x+y = ⟨x.value+y.value,x.slope+y.slope⟩ := rfl
private theorem jsub (x y : Jet) : x-y = ⟨x.value-y.value,x.slope-y.slope⟩ := rfl
private theorem jneg (x : Jet) : -x = ⟨-x.value,-x.slope⟩ := rfl
private theorem jmul (x y : Jet) : x*y =
    ⟨x.value*y.value,x.value*y.slope+x.slope*y.value⟩ := rfl

set_option maxHeartbeats 1500000 in
private theorem step_models (i : Crossing 3) (z : Data) (u v r : Int)
    (s : Column3 Jet) (f : Column2 Jet) (hd : z.a*z.d-z.b*z.c = 1)
    (h : Models z u v r s f) :
    Models (step i z) u v r (burauGenerator t ti i s)
      (burauGenerator2 t ti (foldCrossing i) f) := by
  have ht : t = ⟨-1,1⟩ := rfl
  have hi : ti = ⟨-1,-1⟩ := rfl
  have hz : (0 : Jet) = ⟨0,0⟩ := rfl
  unfold Models at h
  dsimp only at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  have pos := congrArg (· * (2*(z.x*u+z.y*v)+2*r-(z.c*u+z.d*v))) hd
  have neg := congrArg (· * (2*(z.x*u+z.y*v)+2*r+(z.c*u+z.d*v))) hd
  rcases i with ⟨i,sign⟩
  rcases fin_three i with rfl | rfl | rfl <;> cases sign <;>
    simp [Models, step, Sign.exponent, burauGenerator, foldCrossing, burauGenerator2,
      ht, hi, hz, jadd, jsub, jmul, jneg, h₁, h₂, h₃, h₄, h₅, h₆, h₇] <;>
    (repeat' apply And.intro) <;> clear h₁ h₂ h₃ h₄ h₅ h₆ h₇ <;> grind -lia

private theorem models (w : BraidWord 3) (u v r : Int) (s : Column3 Jet) (f : Column2 Jet)
    (base : Models (data []) u v r s f) :
    Models (data w) u v r (burauWord t ti w s) (foldedBurauWord t ti w f) := by
  induction w with
  | nil => exact base
  | cons i w ih => exact step_models i (data w) u v r _ _ (det w) ih

private theorem word_add (w : BraidWord 3) (s f : Column3 Jet) :
    burauWord t ti w (fun i => s i + f i) =
      fun i => burauWord t ti w s i + burauWord t ti w f i := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [burauWord, ih]
    funext j
    rcases fin_three j with rfl | rfl | rfl <;> cases c.sign <;>
      simp only [burauGenerator] <;> split <;> simp <;> grind

def defect (z : Data) : Int :=
  -z.b*z.x^2+(z.a-z.d)*z.x*z.y+z.c*z.y^2-(2-z.a-z.d)*z.h

theorem slope (w : BraidWord 3) :
    (foldedBurauTrace t ti w).slope - (standardBurauTrace t ti w).slope = defect (data w) := by
  have h₀ := models w 1 0 0 (supported 0 1) (supported .parallel 1) (by unfold Models; decide)
  have h₁ := models w 0 1 0 (supported 1 1) (supported .nested 1) (by unfold Models; decide)
  have h₂ := models w 0 0 1 (fun i => supported 0 1 i + supported 2 1 i)
    (fun _ => 0) (by unfold Models; decide)
  rw [word_add] at h₂
  simp only [Models, jadd] at h₀ h₁ h₂
  simp only [standardBurauTrace, foldedBurauTrace, jadd, defect]
  grind

/-- The signed unit condition on the folded matrix and extension row. -/
theorem unitJones_defect (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    defect (data w) = if (-((writhe w+1)/2)) % 2 = 0 then 1 else -1 := by
  rw [← slope]
  exact unitJones_slope w knot unit

/-- Completing the square gives an obstruction using only the folded matrix.
The witnessing integer uses the extension row, which can be forgotten. -/
theorem unitJones_square (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    let z := data w
    let sign : Int := if (-((writhe w+1)/2)) % 2 = 0 then 1 else -1
    ∃ r : Int, (2-z.a-z.d) ∣ (r*r+z.b*sign) := by
  let z := data w
  refine ⟨z.b*z.x-(z.a-1)*z.y, z.b*z.x*z.y-z.a*z.y^2-z.b*z.h, ?_⟩
  rw [← unitJones_defect w knot unit]
  have := det w
  dsimp [z, defect]
  grind

/-- Finite residue certificate for a matrix entry at writhe five. -/
def rejects (a b d : Int) (p : Nat) : Bool :=
  (p > 0) && ((2-a-d) % (p:Int) == 0) &&
    (List.range p).all fun i => ((i:Int)*i-b) % (p:Int) != 0

theorem not_unitJones_of_rejects (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (wr : writhe w = 5) (p : Nat)
    (bad : rejects (data w).a (data w).b (data w).d p = true) :
    jonesCoefficient ⟨3,w⟩ ≠ oneCoefficient := by
  intro unit
  obtain ⟨r, hr⟩ := unitJones_square w knot unit
  rw [wr] at hr
  simp only [show (if (-((5+1)/2 : Int)) % 2 = 0 then (1:Int) else -1) = -1 by decide,
    Int.mul_neg, Int.mul_one, ← Int.sub_eq_add_neg] at hr
  simp [rejects, List.all_eq_true] at bad
  obtain ⟨⟨pos, divisor⟩, hall⟩ := bad
  have hp : (0:Int) < p := by omega
  have hdiv := Int.dvd_trans (Int.dvd_of_emod_eq_zero divisor) hr
  have zero := Int.emod_eq_zero_of_dvd hdiv
  have h₁ := Int.emod_nonneg r (by omega : (p:Int) ≠ 0)
  have h₂ := Int.emod_lt_of_pos r hp
  have h := hall (r % (p:Int)).toNat (by omega)
  rw [Int.toNat_of_nonneg h₁] at h
  apply h
  rw [Int.sub_emod, Int.mul_emod, Int.emod_emod]
  rw [Int.sub_emod, Int.mul_emod] at zero
  exact zero

private def run (i : Fin 3) (e : Int) : BraidWord 3 :=
  List.replicate e.natAbs ⟨i, if e < 0 then .negative else .positive⟩

private def blocks (a b c d : Int) : BraidWord 3 :=
  run 0 a ++ run 1 b ++ run 0 c ++ run 1 d

/-- The six folded words from the eigenvalue test of Korzun–Lanina–Sleptsov,
each paired with a modulus for which the required square does not exist. -/
def klsExamples : List (BraidWord 3 × Nat) :=
  [(blocks (-5) 2 6 2, 31), (blocks (-2) (-1) 1 7, 5),
   (blocks (-2) (-1) 3 5, 13), (blocks (-2) 2 3 2, 7),
   (blocks (-1) 1 2 3, 5), (blocks (-2) 2 1 4, 5)]

private theorem kls_rejections :
    klsExamples.all (fun (v,p) =>
      rejects (data v).a (data v).b (data v).d p) = true := by decide +kernel

/-- Applies to every four-strand lift matching just three folded entries at -1. -/
theorem not_unitJones_of_kls (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (wr : writhe w = 5)
    (matchesExample : ∃ v p, (v,p) ∈ klsExamples ∧ (data w).a = (data v).a ∧
      (data w).b = (data v).b ∧ (data w).d = (data v).d) :
    jonesCoefficient ⟨3,w⟩ ≠ oneCoefficient := by
  obtain ⟨v,p,mem,ha,hb,hd⟩ := matchesExample
  apply not_unitJones_of_rejects w knot wr p
  rw [ha,hb,hd]
  exact List.all_eq_true.mp kls_rejections (v,p) mem

end Jones.TL₄.FoldedQuadratic
