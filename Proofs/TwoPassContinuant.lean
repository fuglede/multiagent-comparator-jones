import Proofs.TwoPassJonesEvaluation
import Proofs.SparseLaurentSeparation

/-!
# An integral test for two increasing signed passes of arbitrary width

At A⁴ = -1 the two-value Jones trace becomes an integer continuant up
to a monomial. Use all translates of a sign function on exponents to
perform the specialization, without adjoining a complex root to Lean.
-/

namespace Jones.TwoPassTrace
open SparseLaurent

private def phase (e : Int) : Int := if e % 8 < 4 then 1 else -1

private theorem anti (e : Int) : phase (e+4) = -phase e := by
  unfold phase
  split <;> split <;> omega

private def sample (p : Polynomial) (i : Int) :=
  (p.map fun (e,d) => d * phase (e+i)).sum

private theorem on_keys (p : Polynomial) (i : Int) (keys : List Int)
    (nd : keys.Nodup) (cover : ∀ t ∈ p, t.1 ∈ keys) :
    sample p i = (keys.map fun e => coefficient p e * phase (e+i)).sum := by
  induction p with
  | nil =>
    simp [sample,coefficient]
    clear nd cover
    induction keys with
    | nil => rfl
    | cons k ks ih => simp only [List.map_cons,List.sum_cons,Int.zero_add,← ih]
  | cons t p ih =>
    obtain ⟨k,d⟩ := t
    have mem : k ∈ keys := cover (k,d) (by simp)
    have step (e : Int) :
        coefficient ((k,d)::p) e * phase (e+i) =
        (if e = k then d * phase (k+i) else 0) + coefficient p e * phase (e+i) := by
      change ((if e = k then d else 0) + coefficient p e) * _ = _
      split <;> grind
    have sum (l : List Int) (h : l.Nodup) :
        (l.map fun e => (if e = k then d * phase (k+i) else 0) +
          coefficient p e * phase (e+i)).sum =
        (if k ∈ l then d * phase (k+i) else 0) +
          (l.map fun e => coefficient p e * phase (e+i)).sum := by
      induction l with
      | nil => simp
      | cons j l hh =>
        rw [List.nodup_cons] at h
        simp only [List.map_cons,List.sum_cons,hh h.2,List.mem_cons]
        split <;> split <;> split <;> grind
    change d * phase (k+i) + sample p i = _
    rw [ih (fun t ht => cover t (List.mem_cons_of_mem _ ht))]
    simp only [step,sum keys nd,mem,ite_true]

private theorem sample_congr {p q : Polynomial} (eq : coefficient p = coefficient q) (i : Int) :
    sample p i = sample q i := by
  let keys := ((p ++ q).map Prod.fst).eraseDups
  have nd : keys.Nodup := nodup_eraseDups _
  have mem (t : Int × Int) (ht : t ∈ p ++ q) : t.1 ∈ keys :=
    List.mem_eraseDups.mpr (List.mem_map_of_mem ht)
  rw [on_keys p i keys nd (fun t ht => mem t (List.mem_append_left _ ht)),
    on_keys q i keys nd (fun t ht => mem t (List.mem_append_right _ ht)),eq]

private def shift (p : Polynomial) (k d : Int) : Polynomial :=
  p.map fun (e,c) => (e+k, d*c)

private theorem val_shift (p : Polynomial) (k d : Int) (a : Rat) (ha : a ≠ 0) :
    evaluate a (shift p k d) = (d : Rat) * a^k * evaluate a p := by
  induction p with
  | nil => simp [evaluate,shift]
  | cons t p ih =>
    obtain ⟨e,c⟩ := t
    change ((d*c : Int) : Rat) * a^(e+k) + evaluate a (shift p k d) =
      _ * ((c : Rat)*a^e + evaluate a p)
    rw [ih,Rat.zpow_add ha,Rat.intCast_mul]
    grind

private theorem smp_shift (p : Polynomial) (k d i : Int) :
    sample (shift p k d) i = d * sample p (k+i) := by
  induction p with
  | nil => simp [sample,shift]
  | cons t p ih =>
    obtain ⟨e,c⟩ := t
    change (d*c)*phase (e+k+i) + sample (shift p k d) i =
      d * (c*phase (e+(k+i)) + sample p (k+i))
    rw [ih,Int.add_assoc e]
    grind

private theorem val_append (p q : Polynomial) (a : Rat) :
    evaluate a (p ++ q) = evaluate a p + evaluate a q := by
  simp [evaluate]

private theorem smp_append (p q : Polynomial) (i : Int) :
    sample (p ++ q) i = sample p i + sample q i := by
  simp [sample]

/-- The diagonal of the continuant is the sum of the two signs.
The empty determinant and its predecessor are 1 and 0. -/
def continuant : (n : Nat) → (Fin n → Sign) → (Fin n → Sign) → Int × Int
  | 0, _, _ => (1,0)
  | n+1, f, g =>
    let p := continuant n (lowerBits f) (lowerBits g)
    (((f (Fin.last n)).exponent + (g (Fin.last n)).exponent) * p.1 - p.2, p.1)

private def pair (a : Rat) (f g : Fin n → Sign) : Rat × Rat :=
  let v := trace (loopValue a) n (fun i => smoothingWeight a (f i))
    (fun i => smoothingWeight a (g i))
  (v.1, innerFactor (loopValue a) n (fun i => smoothingWeight a (g i)) * v.2)

private def step (a : Rat) (s t : Sign) (x y h : Rat) : Rat × Rat :=
  let u := smoothingWeight a s false
  let v := smoothingWeight a s true
  let r := smoothingWeight a t false
  let z := smoothingWeight a t true
  let l := loopValue a
  ((u*r*l + v*r + u*z)*x + v*z*h*y, (l*r+z)*((u*l+v)*x))

private theorem inverse_powers (a : Rat) (ha : a ≠ 0) :
    a^(-1:Int) = a⁻¹ ∧ a^(-2:Int) = (a⁻¹)^2 ∧
    a^(-4:Int) = (a⁻¹)^4 ∧ a^(-6:Int) = (a⁻¹)^6 := by
  have nn : a^(-1:Int) = a⁻¹ := by rw [Rat.zpow_neg,Rat.zpow_one]
  have mm : a^(-2:Int) = (a⁻¹)^2 := by
    rw [show (-2:Int) = -1 + -1 from rfl,Rat.zpow_add ha,nn]; grind
  have ff : a^(-4:Int) = (a⁻¹)^4 := by
    rw [show (-4:Int) = -2 + -2 from rfl,Rat.zpow_add ha,mm]; grind
  have ss : a^(-6:Int) = (a⁻¹)^6 := by
    rw [show (-6:Int) = -2 + -4 from rfl,Rat.zpow_add ha,mm,ff]; grind
  exact ⟨nn,mm,ff,ss⟩

private theorem simplify_step (a : Rat) (ha : a ≠ 0) (s t : Sign) (x y h : Rat) :
    step a s t x y h =
      match s,t with
      | .positive, .positive => ((1-a^(4:Int))*x+a^(-2:Int)*(h*y), a^(6:Int)*x)
      | .negative, .negative => ((1-a^(-4:Int))*x+a^(2:Int)*(h*y), a^(-6:Int)*x)
      | _, _ => (h*y,x) := by
  have prod := Rat.mul_inv_cancel a ha
  obtain ⟨nn,mm,ff,ss⟩ := inverse_powers a ha
  cases s <;> cases t <;>
    simp only [step,smoothingWeight,loopValue,Sign.exponent,ite_false,ite_true,
      Bool.false_eq_true,Int.neg_neg,nn,mm,ff,ss,Rat.zpow_one,
      Prod.mk.injEq] <;> grind

private theorem pair_step (a : Rat) (ha : a ≠ 0) (f g : Fin (n+1) → Sign) :
    let p := pair a (lowerBits f) (lowerBits g)
    pair a f g =
      match f (Fin.last n), g (Fin.last n) with
      | .positive, .positive => ((1-a^(4:Int))*p.1+a^(-2:Int)*p.2, a^(6:Int)*p.1)
      | .negative, .negative => ((1-a^(-4:Int))*p.1+a^(2:Int)*p.2, a^(-6:Int)*p.1)
      | _, _ => (p.2,p.1) := by
  let u := fun i => smoothingWeight a (f i)
  let v := fun i => smoothingWeight a (g i)
  let p := trace (loopValue a) n (lowerBits u) (lowerBits v)
  exact simplify_step a ha (f (Fin.last n)) (g (Fin.last n)) p.1 p.2
    (innerFactor (loopValue a) n (lowerBits v))

private def next (s t : Sign) (p q : Polynomial) : Polynomial × Polynomial :=
  match s,t with
  | .positive, .positive => (p ++ shift p 4 (-1) ++ shift q (-2) 1,shift p 6 1)
  | .negative, .negative => (p ++ shift p (-4) (-1) ++ shift q 2 1,shift p (-6) 1)
  | _, _ => (q,p)

private def offset (s t : Sign) : Int :=
  match s,t with
  | .positive, .positive => 0
  | .negative, .negative => -4
  | _, _ => 2

private theorem next_sample (s t : Sign) (p q : Polynomial) (k x y : Int)
    (hp : ∀ i, sample p i = x * phase (k+i))
    (hq : ∀ i, sample q i = y * phase (k-2+i)) :
    let r := next s t p q
    let l := k + offset s t
    (∀ i, sample r.1 i = ((s.exponent+t.exponent)*x-y) * phase (l+i)) ∧
    (∀ i, sample r.2 i = x * phase (l-2+i)) := by
  have pm (i : Int) : phase (k + (4+i)) = -phase (k+i) := by
    rw [show k+(4+i) = k+i+4 by omega,anti]
  have nm (i : Int) : phase (k + (-4+i)) = -phase (k+i) := by
    have := anti (k+(-4+i))
    rw [show k+(-4+i)+4 = k+i by omega] at this
    omega
  have adj (i : Int) : phase (k+(6+i)) = phase (k-2+i) := by
    rw [show k+(6+i) = (k-2+i+4)+4 by omega,anti,anti,Int.neg_neg]
  have swap (i : Int) : phase (k+2+i) = -phase (k-2+i) := by
    rw [show k+2+i = k-2+i+4 by omega,anti]
  cases s <;> cases t <;> simp only [next,offset,Sign.exponent,smp_append,smp_shift,hp,hq] <;>
    constructor <;> intro i <;>
    simp only [pm,nm,adj,swap,show k-2+(-2+i) = k+(-4+i) by omega,
      show k + -4 + i = k+(-4+i) by omega, show k-2+(2+i) = k+i by omega,
      show k + -4 - 2 + i = k+(-6+i) by omega, show k+2-2+i = k+i by omega,
      Int.add_zero] <;> grind

private theorem pair_polynomials (f g : Fin n → Sign) :
    let d := continuant n f g
    ∃ (p q : Polynomial) (k : Int),
      (∀ a : Rat, a ≠ 0 → pair a f g = (evaluate a p, evaluate a q)) ∧
      (∀ i, sample p i = d.1 * phase (k+i)) ∧
      (∀ i, sample q i = d.2 * phase (k-2+i)) := by
  induction n with
  | zero =>
    refine ⟨[(0,1)],[(2,-1),(-2,-1)],0,?_,?_,?_⟩
    · intro a ha
      simp [pair,trace,innerFactor,loopValue,evaluate,Rat.zpow_zero]
      grind
    · intro i
      simp [sample,continuant]
    · intro i
      have := anti (-2+i)
      rw [show -2+i+4 = 2+i by omega] at this
      simp only [sample,continuant,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      grind
  | succ n ih =>
    obtain ⟨p,q,k,he,hp,hq⟩ := ih (lowerBits f) (lowerBits g)
    let s := f (Fin.last n)
    let t := g (Fin.last n)
    let d := continuant n (lowerBits f) (lowerBits g)
    refine ⟨(next s t p q).1,(next s t p q).2,k+offset s t,?_,
      next_sample s t p q k d.1 d.2 hp hq⟩
    intro a ha
    rw [pair_step a ha,he a ha]
    unfold s t
    cases f (Fin.last n) <;> cases g (Fin.last n) <;>
      simp only [next,val_append,val_shift _ _ _ a ha,Rat.intCast_one,Rat.intCast_neg,
        Prod.mk.injEq] <;> grind

/-- Jones one forces the signed continuant to be a unit, at every width. -/
theorem continuant_unit (f g : Fin n → Sign)
    (unit : jonesCoefficient ⟨n,ascending f ++ ascending g⟩ = oneCoefficient) :
    (continuant n f g).1 = 1 ∨ (continuant n f g).1 = -1 := by
  obtain ⟨p,_,k,he,hp,_⟩ := pair_polynomials f g
  let w := Khovanov.writhe (ascending f ++ ascending g)
  have hc : coefficient (shift p (-3*w) (Khovanov.paritySign w)) = coefficient [(0,1)] := by
    apply coefficient_eq_of_evaluations
    intro a ha
    rw [val_shift _ _ _ a ha, ← show (pair a f g).1 = evaluate a p from congrArg Prod.fst (he a ha)]
    have h := evaluateTwoPass_unit a ha f g unit
    exact h.trans (by simp [evaluate,Rat.zpow_zero,Rat.add_zero])
  have hs := sample_congr hc 0
  rw [smp_shift,hp] at hs
  change Khovanov.paritySign w * ((continuant n f g).1 * phase _) = 1 at hs
  unfold Khovanov.paritySign phase at hs
  split at hs <;> split at hs <;> omega

/- A common orbit for the continuant and the normalized bracket.
The rational shears are arbitrary inverse maps fixing the initial pair.
Only moves increasing the absolute value of a coordinate are constructors. -/
private inductive Orbit (l : Rat) (u v : Rat → Rat → Rat) : Int → Int → Rat → Rat → Prop
  | start : Orbit l u v 1 0 1 l
  | turn {x y a b} : Orbit l u v x y a b → Orbit l u v (-y) x b a
  | add {x y a b} : Orbit l u v x y a b → x.natAbs < (x+2*y).natAbs →
      y.natAbs < (x+2*y).natAbs → Orbit l u v (x+2*y) y (u a b) b
  | sub {x y a b} : Orbit l u v x y a b → x.natAbs < (x-2*y).natAbs →
      y.natAbs < (x-2*y).natAbs → Orbit l u v (x-2*y) y (v a b) b

private theorem orbit_one {l u v x y a b} (h : Orbit l u v x y a b) :
    (x.natAbs = 1 → a = 1) ∧ (y.natAbs = 1 → b = 1) := by
  induction h with
  | start => simp
  | turn _ ih => exact ⟨fun h => ih.2 (by omega),ih.1⟩
  | add _ _ _ ih | sub _ _ _ ih => exact ⟨fun h => by omega,ih.2⟩

private theorem shears {l u v} (hu : u 1 l = 1) (hv : v 1 l = 1)
    (huv : ∀ a b, u (v a b) b = a) (hvu : ∀ a b, v (u a b) b = a)
    {x y a b} (h : Orbit l u v x y a b) :
    Orbit l u v (x+2*y) y (u a b) b ∧ Orbit l u v (x-2*y) y (v a b) b ∧
    Orbit l u v x (y+2*x) a (v b a) ∧ Orbit l u v x (y-2*x) a (u b a) := by
  have up {i j : Int} {r s : Rat} (h : Orbit l u v i j r s)
      (lt : j.natAbs < i.natAbs) :
      Orbit l u v i (j+2*i) r (v s r) ∧ Orbit l u v i (j-2*i) r (u s r) := by
    have hu := (h.turn.sub (by omega) (by omega)).turn.turn.turn
    have hv := (h.turn.add (by omega) (by omega)).turn.turn.turn
    constructor
    · rw [Int.neg_neg,show -(-j-2*i) = j+2*i by omega] at hu; exact hu
    · rw [Int.neg_neg,show -(-j+2*i) = j-2*i by omega] at hv; exact hv
  induction h with
  | start =>
    refine ⟨?_,?_,up .start (by decide)⟩
    · rw [hu]; exact .start
    · rw [hv]; exact .start
  | @turn x y a b h ih =>
    obtain ⟨ha,hb,hc,hd⟩ := ih
    refine ⟨?_,?_,?_,?_⟩
    · rw [show -y+2*x = -(y-2*x) by omega]; exact hd.turn
    · rw [show -y-2*x = -(y+2*x) by omega]; exact hc.turn
    · rw [show x+2*(-y) = x-2*y by omega]; exact hb.turn
    · rw [show x-2*(-y) = x+2*y by omega]; exact ha.turn
  | @add x y a b h hy lt ih =>
    have step := h.add hy lt
    refine ⟨step.add (by omega) (by omega),?_,up step lt⟩
    rw [hvu,show x+2*y-2*y = x by omega]
    exact h
  | @sub x y a b h hy lt ih =>
    have step := h.sub hy lt
    refine ⟨?_,step.sub (by omega) (by omega),up step lt⟩
    rw [huv,show x-2*y+2*y = x by omega]
    exact h

private def plus (a b x y : Rat) := b^8*x+b^6*(1-a^4)*y

private theorem next_orbit (a b r p q : Rat) (hab : a*b = 1) (s t : Sign) (x y : Int)
    (h : Orbit (-a^2-b^2) (plus a b) (plus b a) x y (r*p) (r*q)) :
    let z := match s,t with
      | .positive, .positive => (r*b^6*((1-a^4)*p+b^2*q), r*b^6*(a^6*p))
      | .negative, .negative => (r*a^6*((1-b^4)*p+a^2*q), r*a^6*(b^6*p))
      | _, _ => (r*q,r*p)
    Orbit (-a^2-b^2) (plus a b) (plus b a) ((s.exponent+t.exponent)*x-y) x z.1 z.2 := by
  have inv (u v : Rat) (e : u*v = 1) (p q : Rat) :
      plus u v (plus v u p q) q = p := by unfold plus; grind
  have hp : plus a b 1 (-a^2-b^2) = 1 := by unfold plus; grind
  have hn : plus b a 1 (-a^2-b^2) = 1 := by unfold plus; grind
  obtain ⟨inc,dec,_⟩ := shears hp hn (inv a b hab) (inv b a (by grind)) h.turn
  cases s <;> cases t <;> simp only [Sign.exponent]
  · rw [show (1+1)*x-y = -y+2*x by omega,
        show r*b^6*((1-a^4)*p+b^2*q) = plus a b (r*q) (r*p) by unfold plus; grind,
        show r*b^6*(a^6*p) = r*p by grind]
    exact inc
  · rw [show (1 + -1)*x-y = -y by omega]; exact h.turn
  · rw [show (-1 + 1)*x-y = -y by omega]; exact h.turn
  · rw [show (-1 + -1)*x-y = -y-2*x by omega,
        show r*a^6*((1-b^4)*p+a^2*q) = plus b a (r*q) (r*p) by unfold plus; grind,
        show r*a^6*(b^6*p) = r*p by grind]
    exact dec

private def total (f g : Fin n → Sign) := Khovanov.writhe (ascending f ++ ascending g)

private theorem total_step (f g : Fin (n+1) → Sign) :
    total f g = total (lowerBits f) (lowerBits g) +
      ((f (Fin.last n)).exponent+(g (Fin.last n)).exponent) := by
  simp only [total,Khovanov.writhe,ascending,AdjacentProjection.signedWord,
    List.finRange_succ_last,List.map_append,List.map_map,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,Function.comp_def,lowerBits]
  omega

private theorem total_even (f g : Fin n → Sign) : total f g % 2 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih (lowerBits f) (lowerBits g)
    rw [total_step]
    cases f (Fin.last n) <;> cases g (Fin.last n) <;> simp only [Sign.exponent] <;> omega

private theorem normalized_orbit (a : Rat) (ha : a ≠ 0) (f g : Fin n → Sign) :
    let d := continuant n f g
    let r := a ^ (-3 * total f g)
    let p := pair a f g
    Orbit (-a^2-(a⁻¹)^2) (plus a a⁻¹) (plus a⁻¹ a) d.1 d.2 (r*p.1) (r*p.2) := by
  obtain ⟨_,mm,ff,ss⟩ := inverse_powers a ha
  induction n with
  | zero =>
    simp only [continuant,pair,trace,innerFactor,loopValue,mm,
      show total f g = 0 from rfl,Int.mul_zero,Rat.zpow_zero,Rat.mul_one,Rat.one_mul]
    exact .start
  | succ n ih =>
    let d := continuant n (lowerBits f) (lowerBits g)
    let r := a ^ (-3 * total (lowerBits f) (lowerBits g))
    let p := pair a (lowerBits f) (lowerBits g)
    have h := next_orbit a a⁻¹ r p.1 p.2 (Rat.mul_inv_cancel _ ha)
      (f (Fin.last n)) (g (Fin.last n)) d.1 d.2 (ih _ _)
    dsimp only [continuant]
    rw [total_step,pair_step a ha,Int.mul_add,Rat.zpow_add ha]
    revert h
    cases f (Fin.last n) <;> cases g (Fin.last n) <;>
      simp only [Sign.exponent,show (-3:Int)*(1+1) = -6 by decide,
        show (-3:Int)*(-1 + -1) = 6 by decide,show (-3:Int)*(1 + -1) = 0 by decide,
        show (-3:Int)*(-1+1) = 0 by decide,ss,mm,ff,Rat.zpow_zero,Rat.mul_one] <;> exact fun h => h

open ExactEvaluator in
/-- The two increasing passes have Jones polynomial one exactly when their
integer continuant has absolute value one. No knot hypothesis is needed. -/
theorem unit_iff_continuant (f g : Fin n → Sign) :
    jonesCoefficient ⟨n,ascending f ++ ascending g⟩ = oneCoefficient ↔
      (continuant n f g).1 = 1 ∨ (continuant n f g).1 = -1 := by
  refine ⟨continuant_unit f g,fun h => ?_⟩
  have eq := coefficient_eq_of_evaluations
    (referencePolynomial ⟨n,ascending f ++ ascending g⟩) [(0,1)] (by
      intro a ha
      have hv := (orbit_one (normalized_orbit a ha f g)).1 (by omega)
      have hs : Khovanov.paritySign (total f g) = 1 := by
        simp [Khovanov.paritySign,total_even f g]
      rw [← evaluateTwoPass_correct a ha]
      unfold total at hs
      simp only [evaluateTwoPass,normalize,hs,Rat.intCast_one,Rat.one_mul]
      exact hv.trans (by simp [evaluate,Rat.add_zero]))
  funext e
  rw [← referencePolynomial_correct,congrFun eq e]
  simp [coefficient,oneCoefficient]

/-- For identical passes the absolute continuants grow at every step. -/
theorem identical_growth (f : Fin n → Sign) :
    let d := continuant n f f
    n+1 ≤ d.1.natAbs ∧ d.2.natAbs < d.1.natAbs := by
  induction n with
  | zero => simp [continuant]
  | succ n ih =>
    have h := ih (lowerBits f)
    dsimp only [continuant]
    cases f (Fin.last n) <;> simp only [Sign.exponent] <;> omega

/-- Any nonempty unit-Jones example needs at least one mixed pair. -/
theorem unit_has_mixed (f g : Fin (n+1) → Sign)
    (unit : jonesCoefficient ⟨n+1,ascending f ++ ascending g⟩ = oneCoefficient) :
    ∃ i, f i ≠ g i := by
  apply Classical.byContradiction
  intro same
  have he : f = g := funext (fun i => Classical.byContradiction (fun h => same ⟨i,h⟩))
  subst g
  have := continuant_unit f f unit
  have := (identical_growth f).1
  omega

end Jones.TwoPassTrace
