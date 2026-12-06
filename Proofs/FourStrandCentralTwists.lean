import Proofs.FourStrandSignedTwists
import Proofs.BraidMirror

/-!
The four-strand full twist is central in the Artin quotient. This
allows distributing a signed twist across copies of a power.
-/

namespace Jones.TL₄

open ArtinWord (ofWord ofWord_eq_iff mul_assoc one_mul mul_one inv_mul mul_inv)

private def a : Crossing 3 := ⟨0,.positive⟩
private def b : Crossing 3 := ⟨1,.positive⟩
private def c : Crossing 3 := ⟨2,.positive⟩

private abbrev A := ofWord [a]
private abbrev B := ofWord [b]
private abbrev C := ofWord [c]
private abbrev delta := ofWord [a,b,c]
private abbrev twist := ofWord (addPositiveFullTwists 1 [])

private theorem ac : ArtinEq [a,c] [c,a] := .ofStep (.commute 0 2 (by decide))
private theorem aba : ArtinEq [a,b,a] [b,a,b] := .ofStep (.braid 0 1 (by decide))
private theorem bcb : ArtinEq [b,c,b] [c,b,c] := .ofStep (.braid 1 2 (by decide))

private theorem delta_a : delta*A = B*delta := by
  apply ofWord_eq_iff.mpr
  exact (ac.symm.context [a,b] []).trans (aba.context [] [c])

private theorem delta_b : delta*B = C*delta := by
  apply ofWord_eq_iff.mpr
  exact (bcb.context [a] []).trans (ac.context [] [b,c])

private theorem delta_squared_c : (delta*delta)*C = A*(delta*delta) := by
  apply ofWord_eq_iff.mpr
  exact (ac.symm.context [a,b] [b,c,c]).trans
    ((bcb.symm.context [a,b,a] [c]).trans
      ((aba.symm.context [a] [c,b,c]).trans (ac.context [a,a,b] [b,c])))

private theorem delta_squared_a : (delta*delta)*A = C*(delta*delta) := by
  rw [mul_assoc, delta_a, ← mul_assoc, delta_b, mul_assoc]

private theorem twist_eq : twist = (delta*delta)*(delta*delta) := rfl

private theorem twist_a : twist*A = A*twist := by
  rw [twist_eq, mul_assoc, delta_squared_a, ← mul_assoc, delta_squared_c, mul_assoc]

private theorem twist_c : twist*C = C*twist := by
  rw [twist_eq, mul_assoc, delta_squared_c, ← mul_assoc, delta_squared_a, mul_assoc]

private theorem twist_delta : twist*delta = delta*twist := by
  simp only [twist_eq, mul_assoc]

private theorem twist_b : twist*B = B*twist := by
  have multiplied : (twist*B)*delta = (B*twist)*delta := by
    calc
      (twist*B)*delta = twist*(delta*A) := by rw [mul_assoc, delta_a]
      _ = delta*(twist*A) := by rw [← mul_assoc, twist_delta, mul_assoc]
      _ = delta*(A*twist) := by rw [twist_a]
      _ = (B*twist)*delta := by rw [← mul_assoc, delta_a, mul_assoc, ← twist_delta, ← mul_assoc]
  have canceled := congrArg (fun q : ArtinWord 3 => q*delta⁻¹) multiplied
  simpa only [mul_assoc, mul_inv, mul_one] using canceled

private theorem commute_inv_right {x y : ArtinWord 3} (h : x*y = y*x) :
    x*y⁻¹ = y⁻¹*x := by
  calc
    x*y⁻¹ = y⁻¹*(y*x)*y⁻¹ := by rw [← mul_assoc y⁻¹ y x, inv_mul, one_mul]
    _ = y⁻¹*(x*y)*y⁻¹ := by rw [h]
    _ = y⁻¹*x := by simp only [mul_assoc, mul_inv, mul_one]

private theorem commute_inv_left {x y : ArtinWord 3} (h : x*y = y*x) :
    x⁻¹*y = y*x⁻¹ :=
  (commute_inv_right h.symm).symm

private theorem twist_generator (i : Fin 3) (s : Sign) :
    twist*ArtinWord.generator i s = ArtinWord.generator i s*twist := by
  have index : i = 0 ∨ i = 1 ∨ i = 2 := by
    have choices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases choices with h | h | h
    · exact .inl (Fin.ext h)
    · exact .inr (.inl (Fin.ext h))
    · exact .inr (.inr (Fin.ext h))
  have pos : twist*ArtinWord.generator i .positive = ArtinWord.generator i .positive*twist := by
    rcases index with rfl | rfl | rfl
    · exact twist_a
    · exact twist_b
    · exact twist_c
  cases s
  · exact pos
  · simpa only [ArtinWord.generator_inv, Sign.flip] using commute_inv_right pos

/-- The positive full twist commutes with every four-strand braid. -/
theorem fourStrandFullTwist_commutes (w : BraidWord 3) :
    ofWord (addPositiveFullTwists 1 [])*ofWord w =
      ofWord w*ofWord (addPositiveFullTwists 1 []) := by
  induction w with
  | nil => simp
  | cons g w ih =>
    rw [ArtinWord.ofWord_cons, ← mul_assoc, twist_generator, mul_assoc, ih, ← mul_assoc]

private theorem signed_index_induction (P : Int → Prop) (zero : P 0)
    (succ : ∀ m, P m → P (m+1)) (pred : ∀ m, P m → P (m-1)) (m : Int) : P m := by
  cases m with
  | ofNat n =>
    induction n with
    | zero => exact zero
    | succ n ih =>
      rw [show Int.ofNat (n+1) = Int.ofNat n+1 by rfl]
      exact succ _ ih
  | negSucc n =>
    induction n with
    | zero => exact pred 0 zero
    | succ n ih =>
      rw [show Int.negSucc (n+1) = Int.negSucc n-1 by omega]
      exact pred _ ih

private def twistAt (m : Int) : ArtinWord 3 := ofWord (addSignedFullTwists m [])

private theorem ofWord_twist_pred (m : Int) (w : BraidWord 3) :
    ofWord (addSignedFullTwists (m-1) w) = twist⁻¹*ofWord (addSignedFullTwists m w) := by
  have eq := ofWord_addSignedFullTwists_succ (m-1) w
  rw [Int.sub_add_cancel] at eq
  have scaled := congrArg (fun x : ArtinWord 3 => twist⁻¹*x) eq
  rw [← mul_assoc, inv_mul, one_mul] at scaled
  exact scaled.symm

private theorem twistAt_succ (m : Int) : twistAt (m+1) = twist*twistAt m :=
  ofWord_addSignedFullTwists_succ m []

private theorem twistAt_pred (m : Int) : twistAt (m-1) = twist⁻¹*twistAt m :=
  ofWord_twist_pred m []

private theorem ofWord_twist_apply (m : Int) (w : BraidWord 3) :
    ofWord (addSignedFullTwists m w) = twistAt m*ofWord w := by
  refine signed_index_induction (fun m => ofWord (addSignedFullTwists m w) =
    twistAt m*ofWord w) ?_ ?_ ?_ m
  · exact (one_mul _).symm
  · intro j ih
    rw [ofWord_addSignedFullTwists_succ, ih, twistAt_succ, mul_assoc]
  · intro j ih
    rw [ofWord_twist_pred, ih, twistAt_pred, mul_assoc]

private theorem twistAt_commutes (m : Int) (w : BraidWord 3) :
    twistAt m*ofWord w = ofWord w*twistAt m := by
  have commute := fourStrandFullTwist_commutes w
  have inverseCommute := commute_inv_left commute
  refine signed_index_induction (fun m => twistAt m*ofWord w = ofWord w*twistAt m)
    ?_ ?_ ?_ m
  · exact (one_mul _).trans (mul_one _).symm
  · intro j ih
    rw [twistAt_succ, mul_assoc, ih, ← mul_assoc, commute, mul_assoc]
  · intro j ih
    rw [twistAt_pred, mul_assoc, ih, ← mul_assoc, inverseCommute, mul_assoc]

private theorem twistAt_add (i j : Int) : twistAt (i+j) = twistAt i*twistAt j := by
  refine signed_index_induction (fun i => twistAt (i+j) = twistAt i*twistAt j) ?_ ?_ ?_ i
  · rw [Int.zero_add]
    exact (one_mul _).symm
  · intro k ih
    rw [show k+1+j = (k+j)+1 by omega, twistAt_succ, ih, twistAt_succ, mul_assoc]
  · intro k ih
    rw [show k-1+j = (k+j)-1 by omega, twistAt_pred, ih, twistAt_pred, mul_assoc]

private theorem ofWord_twist_power (j : Int) (n : Nat) (w : BraidWord 3) :
    ofWord (List.replicate n (addSignedFullTwists j w)).flatten =
      twistAt ((n : Int)*j)*ofWord (List.replicate n w).flatten := by
  induction n with
  | zero =>
    simp only [Int.natCast_zero, Int.zero_mul, List.replicate_zero, List.flatten_nil,
      ArtinWord.ofWord_nil, mul_one]
    rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, ArtinWord.ofWord_append,
      ofWord_twist_apply, ih]
    rw [show ((n+1 : Nat) : Int)*j = j+(n : Int)*j by
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]]
    rw [twistAt_add, mul_assoc, ← mul_assoc (ofWord w), ← twistAt_commutes,
      mul_assoc, mul_assoc]

/-- Moving a signed full twist into each copy of a braid word subtracts
the corresponding multiple of the power exponent from the outer index. -/
theorem signedFullTwist_of_power_shift (m j : Int) (n : Nat) (w : BraidWord 3) :
    ArtinEq
      (addSignedFullTwists (m+(n : Int)*j) (List.replicate n w).flatten)
      (addSignedFullTwists m (List.replicate n (addSignedFullTwists j w)).flatten) := by
  apply ofWord_eq_iff.mp
  rw [ofWord_twist_apply, ofWord_twist_apply, ofWord_twist_power, twistAt_add, mul_assoc]

private def artinPower (x : ArtinWord 3) : Nat → ArtinWord 3
  | 0 => 1
  | n+1 => x*artinPower x n

private theorem artinPower_mul (x : ArtinWord 3) (n : Nat) :
    artinPower x n*x = artinPower x (n+1) := by
  induction n with
  | zero => simp [artinPower]
  | succ n ih => rw [artinPower, mul_assoc, ih] <;> rfl

private theorem artinPower_cycle (x y : ArtinWord 3) (n : Nat) :
    artinPower (x*y) (n+1) = x*(artinPower (y*x) n*y) := by
  induction n with
  | zero => simp [artinPower]
  | succ n ih =>
    rw [artinPower, ih, artinPower]
    simp only [mul_assoc]

private theorem ofWord_power (w : BraidWord 3) (n : Nat) :
    ofWord (List.replicate n w).flatten = artinPower (ofWord w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ArtinWord.ofWord_append, ih, artinPower]

/-- Seed conjugacy preserves the closure class after taking a power and
adding any signed full twist. -/
theorem signedFullTwist_power_markov_of_cyclic
    {w v : BraidWord 3} (h : ArtinWord.Cyclic (ofWord w) (ofWord v)) (m : Int) (n : Nat) :
    MarkovEquivalent
      ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩
      ⟨3,addSignedFullTwists m (List.replicate n v).flatten⟩ := by
  have move {x y : ArtinWord 3} (cycle : ArtinWord.Cyclic x y) :
      ArtinWord.Cyclic (twistAt m*artinPower x n) (twistAt m*artinPower y n) := by
    induction cycle with
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | cycle x y =>
      cases n with
      | zero => exact .refl _
      | succ n =>
        have commutes : twistAt m*x = x*twistAt m := by
          obtain ⟨word,hw⟩ := Quotient.exists_rep x
          change ofWord word = x at hw
          rw [← hw]
          exact twistAt_commutes m word
        rw [artinPower_cycle, ← mul_assoc, commutes, mul_assoc]
        have cy := ArtinWord.Cyclic.cycle x (twistAt m*(artinPower (y*x) n*y))
        rwa [mul_assoc, mul_assoc, artinPower_mul] at cy
  exact (move h).markov
    (by rw [ofWord_twist_apply, ofWord_power]) (by rw [ofWord_twist_apply, ofWord_power])

private theorem artinPower_intertwines (x y q : ArtinWord 3) (move : x*q = q*y) (n : Nat) :
    artinPower x n*q = q*artinPower y n := by
  induction n with
  | zero => simp [artinPower]
  | succ n ih =>
    rw [artinPower, artinPower, mul_assoc, ih, ← mul_assoc, move, mul_assoc]

private theorem fullTwist_reverse :
    ofWord (addPositiveFullTwists 1 []).reverse = twist := by
  let half := ofWord [a,b,a]
  let revDelta := ofWord [c,b,a]
  have step : delta*half = half*revDelta := by
    apply ofWord_eq_iff.mpr
    exact ac.symm.context [a,b] [b,a]
  have relation := artinPower_intertwines delta revDelta half step 4
  change twist*half = half*ofWord (addPositiveFullTwists 1 []).reverse at relation
  rw [fourStrandFullTwist_commutes [a,b,a]] at relation
  have canceled := congrArg (fun x : ArtinWord 3 => half⁻¹*x) relation
  rwa [← mul_assoc, ← mul_assoc, inv_mul, one_mul, one_mul, Eq.comm] at canceled

private theorem inverseWord_eq_reverse_map (w : BraidWord 3) :
    ArtinWord.inverseWord w = w.reverse.map Crossing.mirror := by
  induction w with
  | nil => rfl
  | cons c w ih => simp [ArtinWord.inverseWord, List.map_append, Crossing.mirror, ih]

private theorem ofWord_fullTwist_mirror :
    ofWord ((addPositiveFullTwists 1 []).map Crossing.mirror) = twist⁻¹ := by
  have eq := inverseWord_eq_reverse_map (addPositiveFullTwists 1 []).reverse
  rw [List.reverse_reverse] at eq
  rw [← eq, ← ArtinWord.ofWord_inv, fullTwist_reverse]

/-- Mirroring two positive full twists gives two negative full twists
of the mirrored braid in the Artin quotient. -/
theorem mirror_doubleFullTwist (w : BraidWord 3) :
    ArtinEq ((addSignedFullTwists 2 w).map Crossing.mirror)
      (addSignedFullTwists (-2) (w.map Crossing.mirror)) := by
  let d := addPositiveFullTwists 1 []
  change ArtinEq ((d++(d++w)).map Crossing.mirror)
    (ArtinWord.inverseWord d++(ArtinWord.inverseWord d++w.map Crossing.mirror))
  apply ofWord_eq_iff.mp
  simp only [List.map_append, ArtinWord.ofWord_append, d, ofWord_fullTwist_mirror,
    ← ArtinWord.ofWord_inv]

/-- The four-strand writhe changes sign under mirroring. -/
theorem writhe_mirror_eq (w : BraidWord 3) : writhe (w.map Crossing.mirror) = -writhe w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change (Crossing.mirror c).sign.exponent+writhe (w.map Crossing.mirror) =
      -(c.sign.exponent+writhe w)
    rw [ih]
    cases h : c.sign <;> simp only [Crossing.mirror,h,Sign.flip,Sign.exponent] <;> omega

/-- Mirroring a power with two positive full twists gives the power of
the mirrored seed with two negative full twists, up to Markov equivalence. -/
theorem mirror_doubleFullTwist_power (w : BraidWord 3) (n : Nat) :
    MarkovEquivalent (⟨3,addSignedFullTwists 2 (List.replicate n w).flatten⟩ : Braid).mirror
      ⟨3,addSignedFullTwists (-2) (List.replicate n (w.map Crossing.mirror)).flatten⟩ := by
  have move := (mirror_doubleFullTwist (List.replicate n w).flatten).markov
  simpa [Braid.mirror] using move

end Jones.TL₄
