import Proofs.SeifertCalibration

/-!
# An independent low-degree evaluation by the alternating tensor

Use the cyclic order (spoke, incoming rim, outgoing rim) at every wheel
vertex. The gluing metric is the identity. All sums are over three
colours. Projection onto the connected summand is done BEFORE evaluation.
No lens space or splice evaluations are used to determine the constants.
-/
namespace Jones.Arborescent.LMO.Tensor
open Lean.Grind

inductive Colour | red | green | blue
deriving DecidableEq, Repr
open Colour

def eps : Colour → Colour → Colour → Int
  | red,green,blue | green,blue,red | blue,red,green => 1
  | red,blue,green | blue,green,red | green,red,blue => -1
  | _,_,_ => 0

def sum (f : Colour → Int) : Int := f red + f green + f blue
def delta (i j : Colour) : Int := if i = j then 1 else 0
def arc (i j a c : Colour) := sum fun b => eps i a b * eps j b c

theorem antisymmetry (i j k : Colour) :
    eps i j k = -eps j i k ∧ eps i j k = eps j k i := by
  cases i <;> cases j <;> cases k <;> decide

theorem jacobi (i j k l : Colour) :
    (sum fun a => eps i j a * eps a k l + eps j k a * eps a i l +
        eps k i a * eps a j l) = 0 := by
  cases i <;> cases j <;> cases k <;> cases l <;> decide

def two (i j : Colour) := sum fun a => arc i j a a
def four (i j k l : Colour) := sum fun a => sum fun c => arc i j a c * arc k l c a

theorem trace_two (i j : Colour) : two i j = -2 * delta i j := by
  cases i <;> cases j <;> decide

theorem trace_four (i j k l : Colour) :
    four i j k l = delta i j * delta k l + delta i l * delta j k := by
  cases i <;> cases j <;> cases k <;> cases l <;> decide

/-- Two bigons joined by two edges, in the planar cyclic orders of
Massuyeau–Moussard (4.1). -/
def basis := sum fun i => sum fun j => two i j * two j i

/-- The bijections between the two sets of spokes. -/
def straight := sum fun i => sum fun j => two i j * two i j
def crossed := sum fun i => sum fun j => two i j * two j i

/-- The third pairing in the strut contraction of a disjoint pair
joins the legs of each individual wheel and stays disconnected. -/
def separate := sum fun i => sum fun j => two i i * two j j

def near := sum fun i => sum fun j => four i i j j
def opposite := sum fun i => sum fun j => four i j i j
def far := sum fun i => sum fun j => four i j j i

theorem contractions :
    basis = 12 ∧ straight = 12 ∧ crossed = 12 ∧ separate = 36 ∧
    near = 12 ∧ opposite = 6 ∧ far = 12 := by
  simp only [basis,straight,crossed,separate,near,opposite,far,sum,trace_two,trace_four]
  decide +kernel

/-- The two coefficients in (1/2) log(sinh(X/2)/(X/2)). -/
def b₂ : Rat := (1/24)/2
def b₄ : Rat := (1/1920 - (1/24)^2/2)/2

def doublePair : Rat := ((straight + crossed : Int) : Rat) / (basis : Rat)
def singleFour : Rat := ((near + opposite + far : Int) : Rat) / (basis : Rat)
def omega : Rat := doublePair * b₂^2

theorem constants : b₂ = 1/48 ∧ b₄ = -1/5760 ∧ doublePair = 2 ∧
    singleFour = 5/2 ∧ omega = 1/1152 ∧ omega ≠ 1/24 := by
  obtain ⟨a,b,c,_,d,e,f⟩ := contractions
  simp only [omega,doublePair,singleFour,a,b,c,d,e,f]
  decide +kernel

/-- Inverse pairing contributes minus omega. Leave the strut-to-theta
normalization free because theta has zero degree-four connected part. -/
def model (theta : Rat) : Params :=
  ⟨⟨0,-omega,0⟩,b₂,b₄,theta,doublePair,singleFour,1,0⟩

theorem direct (theta : Rat) :
    (model theta).alpha = 1/1152 ∧ (model theta).beta = 1/1152 ∧
    (model theta).C = -1/576 := by
  obtain ⟨a,b,c,d,e,_⟩ := constants
  simp only [Params.alpha,Params.beta,Params.C,Closed.L,model,a,b,c,d,e]
  decide +kernel

theorem seifert (theta e phase a b c : Rat) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (he : e^2 = (a*b*c)^2) :
    (model theta).value phase e [a,b,c] = (a^2-1)*(b^2-1)*(c^2-1)/576 := by
  obtain ⟨u,v,z⟩ := direct theta
  have E : e^2 = ([a,b,c] : List Rat).prod^2 := by simp [he]; grind
  rw [Params.forget_sign _ _ _ _ E,Params.count_rule _ _ (u.trans v.symm) (by grind),
      Params.count_three a b c ha hb hc,u]
  grind

/-- Recover Example 4.5 from the wheeling and pairing terms. Only
the two-legged wheel can pair across the cut in degree four.
L is twice the coefficient in (4.1), a is the Alexander coefficient. -/
def wheel (a : Rat) := b₂-a/2
def wheeled (L a : Rat) := L/2 - doublePair*b₂*wheel a
def spliceL (L R a b : Rat) :=
  2*(omega + wheeled L a + wheeled R b + doublePair*wheel a*wheel b)

theorem splice (L R a b : Rat) :
    spliceL L R a b = L + R + a*b ∧
    Standard (spliceL L R a b) L R (2*a) (2*b) := by
  obtain ⟨_,_,p,_,_,_⟩ := constants
  simp only [Standard,spliceL,wheeled,omega,wheel,p]
  grind

end Jones.Arborescent.LMO.Tensor
