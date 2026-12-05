import Proofs.FiveStrandTwistedProperPowers

/-! Laurent moments at minus one constrain five-strand full-twisted powers
whose normalized writhe exponent is odd. -/

namespace Jones.TL₅

open Lean.Grind MatrixTraceDerivatives

attribute [local instance] Lean.Grind.Ring.intCast

private def exponentSign (e : Int) : Int := if e % 2 = 0 then 1 else -1

private theorem exponentSign_add (a b : Int) : exponentSign (a+b) = exponentSign a*exponentSign b := by
  by_cases ea : a % 2 = 0 <;> by_cases eb : b % 2 = 0
  · simp [exponentSign, ea, eb, show (a+b) % 2 = 0 by omega]
  · simp [exponentSign, ea, eb, show (a+b) % 2 ≠ 0 by omega]
  · simp [exponentSign, ea, eb, show (a+b) % 2 ≠ 0 by omega]
  · simp [exponentSign, ea, eb, show (a+b) % 2 = 0 by omega]

private def eulerMonomial (e : Int) : SecondJet := ⟨⟨1,e⟩,⟨e,e*e⟩⟩

private theorem eulerMonomial_add (a b : Int) : eulerMonomial (a+b) = eulerMonomial a*eulerMonomial b := by
  have initial : (1 : Int) = 1*1 := rfl
  have first : a+b = 1*b+a*1 := by omega
  have second : (a+b)*(a+b) = 1*(b*b)+a*b+(a*b+(a*a)*1) := by grind only
  change FirstJet.mk (FirstJet.mk 1 (a+b)) (FirstJet.mk (a+b) ((a+b)*(a+b))) =
    FirstJet.mk (FirstJet.mk (1*1) (1*b+a*1))
      (FirstJet.mk (1*b+a*1) (1*(b*b)+a*b+(a*b+(a*a)*1)))
  congr

private def reflectedEuler (e : Int) : SecondJet := (Int.cast (exponentSign e) : SecondJet)*eulerMonomial e

private theorem reflectedEuler_add (a b : Int) : reflectedEuler (a+b) = reflectedEuler a*reflectedEuler b := by
  unfold reflectedEuler
  rw [exponentSign_add, Ring.intCast_mul, eulerMonomial_add]
  grind only

private theorem jetValue_mul {K : Type} [CommRing K] (a b : FirstJet K) :
    (a*b).value = a.value*b.value := rfl

private theorem jetValue_sub {K : Type} [CommRing K] (a b : FirstJet K) :
    (a-b).value = a.value-b.value := rfl

private theorem reflectedEuler_components (e : Int) :
    reflectedEuler e = ⟨⟨exponentSign e, e*exponentSign e⟩,
      ⟨e*exponentSign e, e*e*exponentSign e⟩⟩ := by
  change FirstJet.mk (FirstJet.mk (exponentSign e*1) (exponentSign e*e+0*1))
    (FirstJet.mk (exponentSign e*e+0*1) (exponentSign e*(e*e)+0*e+(0*e+0*1))) = _
  simp only [Int.mul_one, Int.zero_mul, Int.add_zero]
  rw [Int.mul_comm (exponentSign e) e, Int.mul_comm (exponentSign e) (e*e)]

private def reflectedTrace (b c : SecondJet) (m : Int) : SecondJet :=
  let s := reflectedEuler 1+reflectedEuler (-1)
  s*s-1+s*(reflectedEuler (5*m)*b)+reflectedEuler (8*m)*c

private theorem exponentSign_five (m : Int) : exponentSign (5*m) = exponentSign m := by
  unfold exponentSign
  rw [show (5*m) % 2 = m % 2 by omega]

private theorem exponentSign_eight (m : Int) : exponentSign (8*m) = 1 := by
  simp [exponentSign, show (8*m) % 2 = 0 by omega]

private theorem reflectedTrace_value (b c : SecondJet) (m : Int) :
    (reflectedTrace b c m).value.value = 3-2*(exponentSign m*b.value.value)+c.value.value := by
  simp only [reflectedTrace, jetValue_add, jetValue_mul, jetValue_sub, reflectedEuler_components,
    exponentSign_five, exponentSign_eight]
  change (-1 + -1)*(-1 + -1)-1+(-1 + -1)*(exponentSign m*b.value.value)+1*c.value.value = _
  grind only

private theorem reflectedTrace_first (b c : SecondJet) (m : Int) :
    (reflectedTrace b c m).value.slope =
      -10*m*(exponentSign m*b.value.value)+8*m*c.value.value
        -2*exponentSign m*b.value.slope+c.value.slope := by
  simp only [reflectedTrace, jetValue_add, jetValue_mul, jetValue_sub, jetSlope_add, jetSlope_mul,
    jetSlope_sub, reflectedEuler_components, exponentSign_five, exponentSign_eight]
  change _ - (0 : Int) + _ + _ = _
  grind only [exponentSign]

private theorem reflectedTrace_second (b c : SecondJet) (m : Int) :
    (reflectedTrace b c m).slope.slope =
      8-(2+50*m*m)*(exponentSign m*b.value.value)+64*m*m*c.value.value
        -10*m*exponentSign m*(b.value.slope+b.slope.value)-2*exponentSign m*b.slope.slope
        +8*m*(c.value.slope+c.slope.value)+c.slope.slope := by
  simp only [reflectedTrace, jetSlope_add, jetSlope_mul, jetSlope_sub, jetValue_add, jetValue_mul,
    reflectedEuler_components, exponentSign_five, exponentSign_eight]
  change _ - (0 : Int) + _ + _ = _
  grind only [exponentSign]

private theorem dvd_cancel_coprime_factor {n : Nat} {m a : Int}
    (coprime : m.natAbs.Coprime n) (dvd : (n : Int) ∣ m*a) : (n : Int) ∣ a := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  apply coprime.symm.dvd_of_dvd_mul_left
  simpa only [Int.natAbs_natCast, Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr dvd

private theorem dvd_nine_of_odd_dvd_144 {n : Nat} (odd : n % 2 = 1) (dvd : (n : Int) ∣ 144) : n ∣ 9 := by
  have asNat : n ∣ 16*9 := by
    have nat := Int.natAbs_dvd_natAbs.mpr dvd
    simpa only [Int.natAbs_natCast, show (144 : Int).natAbs = 16*9 by decide] using nat
  have coprime : n.Coprime 2 := by
    let d := n.gcd 2
    have positive : 0 < d := Nat.gcd_pos_of_pos_right _ (by decide)
    have bound : d ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right n 2)
    have noTwo : d ≠ 2 := by
      intro eq
      have divTwo : 2 ∣ n := eq ▸ Nat.gcd_dvd_left n 2
      omega
    change d = 1
    omega
  exact (coprime.pow_right 4).dvd_of_dvd_mul_left asNat

/-- If the writhe divided by two is odd, a unit-Jones full-twisted
five-strand power can have only the exponents dividing nine. -/
theorem powerExponent_dvd_nine_of_unitJones_fullTwisted_power_odd_halfWrithe
    (w : BraidWord 4) (m : Int) (n : Nat) (positive : 0 < n)
    (knot : IsKnot ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩ = oneCoefficient)
    (oddHalfWrithe : (writhe (fullTwistInsertion (List.replicate n w).flatten m)/2) % 2 = 1) : n ∣ 9 := by
  cases n with
  | zero => omega
  | succ n =>
    let power := (List.replicate (n+1) w).flatten
    let b := standardBurauTrace4 (reflectedEuler 1) (reflectedEuler (-1)) power
    let c := oneThroughLaurentTrace (reflectedEuler 1) (reflectedEuler (-1)) power
    let h := -(writhe w/2)
    let e := -(writhe power/2+10*m)
    have baseKnot : IsKnot ⟨4,power⟩ := (fullTwistInsertion_isKnot_iff power m).mp knot
    have exponent : e = (n+1 : Int)*h-10*m := by
      have scaled := negativeHalfWrithe_power w (n+1) baseKnot
      change -(writhe power/2) = (n+1 : Int)*h at scaled
      dsimp [e]
      omega
    have eOdd : e % 2 = 1 := by
      change (writhe (fullTwistInsertion power m)/2) % 2 = 1 at oddHalfWrithe
      rw [writhe_fullTwistInsertion, show (writhe power+20*m)/2 = writhe power/2+10*m by omega] at oddHalfWrithe
      dsimp [e]
      omega
    have nOdd : (n+1) % 2 = 1 := by
      by_cases even : (n+1) % 2 = 0
      · have integerEven : (n+1 : Int) = 2*(((n+1 : Nat) : Int)/2) := by omega
        have evenE : e = 2*((((n+1 : Nat) : Int)/2)*h-5*m) := by
          rw [exponent, integerEven]
          grind only
        omega
      · omega
    have eSign : exponentSign e = -1 := by simp [exponentSign, show e % 2 ≠ 0 by omega]
    have base := unitJones_fullTwistTraceConstraintInRing reflectedEuler rfl reflectedEuler_add
      power baseKnot m unit
    change reflectedTrace b c m = reflectedEuler e at base
    let z := exponentSign m*b.value.value
    let y := c.value.value
    have valueEquation : y = 2*z-4 := by
      have eq := congrArg (fun x : SecondJet => x.value.value) base
      rw [reflectedTrace_value, reflectedEuler_components, eSign] at eq
      change 3-2*z+y = -1 at eq
      omega
    obtain ⟨bRep, cRep⟩ := wordPower_traces (reflectedEuler 1) (reflectedEuler (-1)) w n
    change b = _ at bRep
    change c = _ at cRep
    have divB := trace_power_divisibility (List.finRange 4)
      (burauWordMatrix (reflectedEuler 1) (reflectedEuler (-1)) w) n
    have divC := trace_power_divisibility (List.finRange 5)
      (throughWordMatrix (reflectedEuler 1) (reflectedEuler (-1)) w) n
    rw [← bRep] at divB
    rw [← cRep] at divC
    obtain ⟨⟨b₁,hb₁⟩, ⟨b₂,hb₂⟩, ⟨b₃,hb₃⟩⟩ := divB
    obtain ⟨⟨c₁,hc₁⟩, ⟨c₂,hc₂⟩, ⟨c₃,hc₃⟩⟩ := divC
    let f := 6*(z-7)
    let g := 8-(2+50*m*m)*z+64*m*m*y+100*m*m
    have firstDiv : (n+1 : Int) ∣ m*f := by
      have eq := congrArg (fun x : SecondJet => x.value.slope) base
      rw [reflectedTrace_first, reflectedEuler_components, eSign, exponent, hb₁, hc₁] at eq
      change -10*m*z+8*m*y - 2*exponentSign m*((n+1 : Int)*b₁)+(n+1 : Int)*c₁ =
        ((n+1 : Int)*h-10*m)*(-1) at eq
      rw [valueEquation] at eq
      refine ⟨-h+2*exponentSign m*b₁-c₁, ?_⟩
      dsimp [f]
      clear base bRep cRep exponent eSign hb₁ hb₂ hb₃ hc₁ hc₂ hc₃
      grind only
    have fDiv := dvd_cancel_coprime_factor
      (coprime_of_unitJones_fullTwisted_power w m (n+1) positive knot unit) firstDiv
    have gDiv : (n+1 : Int) ∣ g := by
      have eq := congrArg (fun x : SecondJet => x.slope.slope) base
      rw [reflectedTrace_second, reflectedEuler_components, eSign, exponent, hb₁, hb₂, hb₃, hc₁, hc₂, hc₃] at eq
      change 8-(2+50*m*m)*z+64*m*m*y
        -10*m*exponentSign m*((n+1 : Int)*b₁+(n+1 : Int)*b₂)-2*exponentSign m*((n+1 : Int)*b₃)
        +8*m*((n+1 : Int)*c₁+(n+1 : Int)*c₂)+(n+1 : Int)*c₃ =
          ((n+1 : Int)*h-10*m)*((n+1 : Int)*h-10*m)*(-1) at eq
      refine ⟨-h*((n+1 : Int)*h-20*m)+10*m*exponentSign m*(b₁+b₂)+2*exponentSign m*b₃
        -8*m*(c₁+c₂)-c₃, ?_⟩
      dsimp [g]
      clear base bRep cRep exponent eSign valueEquation hb₁ hb₂ hb₃ hc₁ hc₂ hc₃ firstDiv fDiv
      grind only
    have original := powerExponent_dvd_of_unitJones_fullTwisted_power w m (n+1) positive knot unit
    obtain ⟨a, fa⟩ := fDiv
    obtain ⟨b, gb⟩ := gDiv
    obtain ⟨c, hc⟩ := original
    have combine : 15*g-5*(39*m*m-1)*f+39*(6-150*m*m) = 144 := by
      dsimp only [g, f]
      rw [valueEquation]
      grind only
    have final : ((n+1 : Nat) : Int) ∣ 144 := by
      refine ⟨15*b-5*(39*m*m-1)*a+39*c, ?_⟩
      rw [← combine, fa, gb, hc, Int.natCast_succ]
      grind only
    exact dvd_nine_of_odd_dvd_144 nOdd final

end Jones.TL₅
