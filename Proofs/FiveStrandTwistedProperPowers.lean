import Proofs.FiveStrandFullTwist
import Proofs.FiveStrandProperPowers
import Init.Data.Int.Gcd

/-! A unit-Jones full-twisted five-strand power must have coprime exponents. -/

namespace Jones.TL₅

open Lean.Grind MatrixTraceDerivatives

/-- A common factor greater than one would give a proper power by centrality,
so the twist count and positive power exponent must be coprime. -/
theorem coprime_of_unitJones_fullTwisted_power (w : BraidWord 4) (m : Int) (n : Nat) (positive : 0 < n)
    (knot : IsKnot ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩ = oneCoefficient) :
    m.natAbs.Coprime n := by
  let d := m.natAbs.gcd n
  change d = 1
  by_cases trivial : d = 1
  · exact trivial
  exfalso
  have dpos : 0 < d := Nat.gcd_pos_of_pos_right _ positive
  have proper : 1 < d := by omega
  have mdvd : (d : Int) ∣ m := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_natCast] using Nat.gcd_dvd_left m.natAbs n
  have ndvd : d ∣ n := Nat.gcd_dvd_right m.natAbs n
  obtain ⟨a, factorM⟩ := mdvd
  obtain ⟨k, factorN⟩ := ndvd
  let base := fullTwistInsertion (List.replicate k w).flatten a
  have equivalent : MarkovEquivalent ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩
      ⟨4,(List.replicate d base).flatten⟩ := by
    rw [factorM, factorN]
    exact (fullTwistInsertion_power_split w d k a dpos).markov
  exact not_markov_proper_power_of_unitJones knot unit base d proper equivalent

private theorem jetValue_mul {K : Type} [CommRing K] (a b : FirstJet K) :
    (a*b).value = a.value*b.value := rfl

private theorem jetValue_sub {K : Type} [CommRing K] (a b : FirstJet K) :
    (a-b).value = a.value-b.value := rfl

private theorem twistedTrace_second (b c : SecondJet) (m : Int)
    (b0 : b.value.value = -1) (c0 : c.value.value = 0) :
    let s := monomialAtOne 1+monomialAtOne (-1)
    (s*s-1+s*(monomialAtOne (5*m)*b)+monomialAtOne (8*m)*c).slope.slope =
      6-50*m*m+10*m+2*b.slope.slope+10*m*(b.value.slope+b.slope.value)+
        c.slope.slope+8*m*(c.value.slope+c.slope.value) := by
  dsimp only
  simp only [jetSlope_add, jetSlope_sub, jetSlope_mul, jetValue_add, jetValue_mul, monomialAtOne, b0, c0]
  change _ - (0 : Int) + _ + _ = _
  grind only

/-- The second derivative at one bounds the possible positive power
exponents of an integral full-twisted five-strand unit-Jones knot. -/
theorem powerExponent_dvd_of_unitJones_fullTwisted_power (w : BraidWord 4) (m : Int) (n : Nat)
    (positive : 0 < n)
    (knot : IsKnot ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion (List.replicate n w).flatten m⟩ = oneCoefficient) :
    (n : Int) ∣ 6-150*m*m := by
  cases n with
  | zero => omega
  | succ n =>
    let power := (List.replicate (n+1) w).flatten
    let b := standardBurauTrace4 (monomialAtOne 1) (monomialAtOne (-1)) power
    let c := oneThroughLaurentTrace (monomialAtOne 1) (monomialAtOne (-1)) power
    let h := -(writhe w/2)
    let e := -(writhe power/2+10*m)
    have baseKnot : IsKnot ⟨4,power⟩ := (fullTwistInsertion_isKnot_iff power m).mp knot
    have base := unitJones_fullTwistTraceConstraintInRing monomialAtOne rfl monomialAtOne_add
      power baseKnot m unit
    have b0 : b.value.value = -1 :=
      (atOne_burau_value power).trans (standardBurauTrace4_at_one_of_knot power baseKnot)
    have c0 : c.value.value = 0 := by
      have equation := congrArg (fun x : SecondJet => x.value.value) base
      change (let s := monomialAtOne 1+monomialAtOne (-1);
        (s*s-1+s*(monomialAtOne (5*m)*b)+monomialAtOne (8*m)*c).value.value) = _ at equation
      dsimp only at equation
      simp only [jetValue_add, jetValue_mul, jetValue_sub, monomialAtOne, b0] at equation
      change (1+1)*(1+1)-(1 : Int)+(1+1)*(1*(-1))+1*c.value.value = 1 at equation
      omega
    have exponent : e = (n+1 : Int)*h-10*m := by
      have scaled := negativeHalfWrithe_power w (n+1) baseKnot
      change -(writhe power/2) = (n+1 : Int)*h at scaled
      dsimp [e]
      omega
    have differential := congrArg (fun x : SecondJet => x.slope.slope) base
    change (let s := monomialAtOne 1+monomialAtOne (-1);
      (s*s-1+s*(monomialAtOne (5*m)*b)+monomialAtOne (8*m)*c).slope.slope) = e*(e-1) at differential
    rw [twistedTrace_second b c m b0 c0] at differential
    obtain ⟨bRep, cRep⟩ := wordPower_traces (monomialAtOne 1) (monomialAtOne (-1)) w n
    change b = _ at bRep
    change c = _ at cRep
    have divB := trace_power_divisibility (List.finRange 4)
      (burauWordMatrix (monomialAtOne 1) (monomialAtOne (-1)) w) n
    have divC := trace_power_divisibility (List.finRange 5)
      (throughWordMatrix (monomialAtOne 1) (monomialAtOne (-1)) w) n
    rw [← bRep] at divB
    rw [← cRep] at divC
    obtain ⟨⟨b₁, hb₁⟩, ⟨b₂,hb₂⟩, ⟨b₃,hb₃⟩⟩ := divB
    obtain ⟨⟨c₁, hc₁⟩, ⟨c₂,hc₂⟩, ⟨c₃,hc₃⟩⟩ := divC
    rw [hb₁, hb₂, hb₃, hc₁, hc₂, hc₃, exponent] at differential
    refine ⟨h*((n+1 : Int)*h-20*m-1)-2*b₃-10*m*(b₁+b₂)-c₃-8*m*(c₁+c₂), ?_⟩
    rw [Int.natCast_succ]
    clear base b0 c0 exponent bRep cRep hb₁ hb₂ hb₃ hc₁ hc₂ hc₃
    grind only

end Jones.TL₅
