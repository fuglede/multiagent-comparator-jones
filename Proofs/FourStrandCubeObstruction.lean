import Proofs.FourStrandCubeJet
import Proofs.ThreeStrandDetection

/-!
For writhe ±5 neither of two end exponents of a knot with unit Jones
polynomial can be a multiple of three. See notes/four-strand-cube-derivative.md.
-/

namespace Jones.TL₄.CubeRoot

open Lean.Grind Exchange MatrixTraceDerivatives
attribute [local instance] Lean.Grind.Ring.intCast
local notation "expRun" => MiddlePowers.exponent

private theorem residue (m n : Int) (dvd : m*n ∣ cubic (-5) (m+n))
    (hm : m%3 = 0) : n%3 = 1 := by
  have div : 3 ∣ cubic (-5) (m+n) :=
    Int.dvd_trans (Int.dvd_mul_of_dvd_left (Int.dvd_iff_emod_eq_zero.mpr hm)) dvd
  have h := Int.dvd_iff_emod_eq_zero.mp div
  rw [show cubic (-5) (m+n) = (m+n)*((m+n)*((m+n)+5)-5)+(-1) by
        unfold cubic; rw [show epsilon (-5) = -1 by decide +kernel]; grind only] at h
  have h' : (m+n)%3 = n%3 := by omega
  rw [Int.add_emod, Int.mul_emod, h'] at h
  rw [Int.sub_emod, Int.mul_emod (m+n) (m+n+5), h', Int.add_emod (m+n), h'] at h
  have : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
  rcases this with z | z | z <;> rw [z] at h <;> omega

private def identity (m n : Int) (u p : J) : Prop :=
  let s := T+Ti
  let f := (1+T+T*T)*(1+T)*(1+T)
  f*(s+ypow m+ypow n)*(s+u) + T*(1-ypow m)*(1-ypow n)*p =
    f*((1+T)*monomial 2)

private theorem identity_swap (m n : Int) (u p : J) (h : identity m n u p) :
    identity n m u p := by
  dsimp only [identity] at *
  grind only

private theorem real_add (x y : E) : (x+y).real = x.real+y.real := rfl
private theorem real_sub (x y : E) : (x-y).real = x.real + -y.real := rfl
private theorem imag_add (x y : E) : (x+y).imag = x.imag+y.imag := rfl
private theorem imag_sub (x y : E) : (x-y).imag = x.imag + -y.imag := rfl
private theorem real_mul (x y : E) : (x*y).real = x.real*y.real+(-1)*x.imag*y.imag := rfl
private theorem imag_mul (x y : E) :
    (x*y).imag = x.real*y.imag+x.imag*y.real+(-1)*x.imag*y.imag := rfl
private theorem slope_one : (1 : J).slope = 0 := rfl

private theorem ext (x : E) (r : x.real = -2) (i : x.imag = 0) : x = -2 := by
  cases x
  change _ = Quadratic.mk (-2) 0
  congr

private theorem coordinates (m n : Int) (u p : J)
    (hm : m%3 = 0) (hn : n%3 = 1) (h : identity m n u p) :
    u.value = -2 ∧ (u.slope = -(Int.cast (-5-(m+n)) : E) →
      m*p.value.real = 4*(m+n+11) ∧ m*p.value.imag = 2*(m+n+11)-6*(n+5)) := by
  have f : (1+T+T*T)*(1+T)*(1+T) = (⟨⟨-6,-6⟩,⟨-17,-7⟩⟩ : J) := by decide +kernel
  have z : (1+T+T*T)*(1+T)*(1+T)*((1+T)*monomial 2) =
      (⟨⟨6,12⟩,⟨45,54⟩⟩ : J) := by decide +kernel
  have s : T+Ti = (⟨⟨1,0⟩,⟨-1,-2⟩⟩ : J) := by decide +kernel
  have pm : phase m = 1 := by simp [phase,hm]
  have pn : phase n = ⟨0,1⟩ := by simp [phase,hn]
  dsimp only [identity] at h
  rw [z,f,s, show T = (⟨⟨0,-1⟩,⟨0,-1⟩⟩ : J) by decide +kernel] at h
  simp only [ypow, pm, pn, Semiring.mul_one] at h
  have hv := congrArg FirstJet.value h
  simp only [val_mul, jetValue_add, val_sub, val_one, show (1:E)-1 = 0 by decide +kernel, Semiring.mul_zero,
    Semiring.zero_mul, Semiring.add_zero] at hv
  have tr : u.value = -2 := by
    have r := congrArg Quadratic.real hv
    have i := congrArg Quadratic.imag hv
    simp only [real_add, imag_add, real_mul, imag_mul, show (1:E) = ⟨1,0⟩ from rfl] at r i
    apply ext <;> omega
  refine ⟨tr, ?_⟩
  intro sl
  have hs := congrArg FirstJet.slope h
  simp only [val_mul, jetValue_add, val_sub, val_one, jetSlope_mul, jetSlope_add, jetSlope_sub,
    slope_one, tr, sl, show (1:E)-1 = 0 by decide +kernel, Semiring.mul_zero,
    Semiring.zero_mul, Semiring.add_zero] at hs
  have r := congrArg Quadratic.real hs
  have i := congrArg Quadratic.imag hs
  simp only [real_add, real_sub, imag_add, imag_sub, real_mul, imag_mul,
    show (1:E) = ⟨1,0⟩ from rfl, show (0:E) = ⟨0,0⟩ from rfl,
    show (-2:E) = ⟨-2,0⟩ from rfl, show ∀ a : Int, (Int.cast a : E) = ⟨a,0⟩ from fun _ => rfl,
    show ∀ x : E, (-x).real = -x.real from fun _ => rfl,
    show ∀ x : E, (-x).imag = -x.imag from fun _ => rfl] at r i
  constructor <;> grind only

private theorem impossible (m n : Int) (p : E) (ok : Allowed p) (hm : m%3 = 0)
    (dvd : m*n ∣ cubic (-5) (m+n))
    (r : m*p.real = 4*(m+n+11)) (i : m*p.imag = 2*(m+n+11)-6*(n+5)) : False := by
  suffices n = -5 ∧ (m = -3 ∨ m = -12) by
    obtain ⟨rfl,rfl | rfl⟩ := this <;> revert dvd <;> decide +kernel
  simp only [Allowed, values, List.mem_cons, List.not_mem_nil, or_false] at ok
  rcases ok with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at r i <;> omega

private theorem exclude (g h : BraidWord 2) (m n : Int)
    (eq : identity m n (block T Ti (g ++ h)).trace (pairing T Ti (block T Ti g) (block T Ti h)))
    (e : exponent (g ++ h) = -5-(m+n))
    (dvd : m*n ∣ cubic (-5) (m+n)) (hm : m%3 = 0) : False := by
  have hn := residue _ _ dvd hm
  obtain ⟨tr,imp⟩ := coordinates _ _ _ _ hm hn eq
  obtain ⟨sl,ok⟩ := scalar_slope _ _ _ e (by omega) tr
  obtain ⟨r,i⟩ := imp sl
  exact impossible _ _ _ ok hm dvd r i

/-- Neither end run can vanish at the cube root when the writhe is -5.
The intervening three-braid words and all signs are unrestricted. -/
theorem unitJones_no_cubes_neg (g h : BraidWord 2) (m n : List Sign)
    (knot : IsKnot ⟨3,EndPowers.word g h m n⟩)
    (unit : jonesCoefficient ⟨3,EndPowers.word g h m n⟩ = oneCoefficient)
    (w : writhe (EndPowers.word g h m n) = -5) :
    expRun m % 3 ≠ 0 ∧ expRun n % 3 ≠ 0 := by
  have dvd := EndPowers.unitJones_dvd g h m n knot unit
  rw [w] at dvd
  have eq := cleared g h m n knot unit w
  have e : exponent (g ++ h) = -5-(expRun m+expRun n) := by
    rw [EndPowers.writhe_word] at w
    rw [show exponent (g ++ h) = exponent g + exponent h by simp [exponent]]
    omega
  refine ⟨exclude g h _ _ eq e dvd, ?_⟩
  rw [Int.mul_comm, Int.add_comm (expRun m)] at dvd
  rw [Int.add_comm (expRun m)] at e
  exact exclude g h _ _ (identity_swap _ _ _ _ eq) e dvd

private def mirror (x : Crossing k) : Crossing k := ⟨x.index,x.sign.flip⟩

private theorem run_flip (x : List Sign) : expRun (x.map Sign.flip) = -expRun x := by
  induction x with
  | nil => rfl
  | cons s x ih =>
    change s.flip.exponent + expRun (x.map Sign.flip) = -(s.exponent + expRun x)
    rw [ih]
    cases s <;> simp only [Sign.exponent, Sign.flip] <;> omega

private theorem writhe_flip (v : BraidWord 3) : writhe (v.map mirror) = -writhe v := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    change c.sign.flip.exponent + writhe (v.map mirror) = -(c.sign.exponent + writhe v)
    rw [ih]
    cases c.sign <;> simp only [Sign.exponent, Sign.flip] <;> omega

/-- The two-run cube-root obstruction in either orientation of the mirror pair. -/
theorem unitJones_no_cubes (g h : BraidWord 2) (m n : List Sign)
    (knot : IsKnot ⟨3,EndPowers.word g h m n⟩)
    (unit : jonesCoefficient ⟨3,EndPowers.word g h m n⟩ = oneCoefficient)
    (w : writhe (EndPowers.word g h m n) = 5 ∨ writhe (EndPowers.word g h m n) = -5) :
    expRun m % 3 ≠ 0 ∧ expRun n % 3 ≠ 0 := by
  rcases w with w | w
  · have eq : EndPowers.word (g.map mirror) (h.map mirror) (m.map Sign.flip) (n.map Sign.flip) =
        (EndPowers.word g h m n).map mirror := by
      simp [EndPowers.word, MiddlePowers.run, List.map_map, Function.comp_def, mirror, Crossing.widen]
    have mk : IsKnot ⟨3,(EndPowers.word g h m n).map mirror⟩ := by
      simpa only [IsKnot, List.map_map, Function.comp_def, mirror] using knot
    have mu : jonesCoefficient ⟨3,(EndPowers.word g h m n).map mirror⟩ = oneCoefficient := by
      funext i
      exact (ThreeStrand.jonesCoefficient_mirror (EndPowers.word g h m n) i).trans (by
        rw [unit]
        simp [oneCoefficient])
    have h' := unitJones_no_cubes_neg (g.map mirror) (h.map mirror)
      (m.map Sign.flip) (n.map Sign.flip) (by rw [eq]; exact mk) (by rw [eq]; exact mu)
      (by rw [eq, writhe_flip,w])
    rw [run_flip, run_flip] at h'
    omega
  · exact unitJones_no_cubes_neg g h m n knot unit w

end Jones.TL₄.CubeRoot
