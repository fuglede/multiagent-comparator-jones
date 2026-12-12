import Proofs.FourStrandBurauDeterminant
import Proofs.IntegerLaurentRing

/-!
# A single arc in the negative parabolic cases

Use the tridiagonal pairing between the two reciprocal Burau actions.
If the first simple root pairs to zero with its image at both parameters,
the square preserves its line at one of them. For Laurent identities the
choice of parameter is immaterial, by interpolation.
-/

namespace Jones.TL₄.ParabolicFold
open Lean.Grind
abbrev Col := Column3 Rat
def root : Col := supported 0 1

def pair (t : Rat) (u v : Col) : Rat :=
  u 0*((1+t)*v 0-v 1) + u 1*((1+t)*v 1-t*v 0-v 2) + u 2*((1+t)*v 2-t*v 1)

private theorem swap (t : Rat) (ht : t ≠ 0) (u v : Col) :
    pair t u v = t * pair t⁻¹ v u := by
  have inv := Rat.mul_inv_cancel _ ht
  unfold pair
  grind

theorem invariant (t : Rat) (ht : t ≠ 0) (w : BraidWord 3) (u v : Col) :
    pair t (burauWord t⁻¹ t w u) (burauWord t t⁻¹ w v) = pair t u v := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have inv := Rat.mul_inv_cancel _ ht
    rw [burauWord,burauWord,← ih]
    obtain ⟨index, sign⟩ := c
    rcases fin_three index with rfl | rfl | rfl <;> cases sign <;>
      simp [burauGenerator,pair] <;> grind

private def addScaled (u : Col) (a : Rat) (v : Col) : Col := fun j => u j+a*v j

private theorem left (t a : Rat) (u v x : Col) :
    pair t (addScaled u a v) x = pair t u x+a*pair t v x := by
  unfold addScaled pair
  grind

private theorem right (t a : Rat) (u v x : Col) :
    pair t u (addScaled v a x) = pair t u v+a*pair t u x := by
  unfold addScaled pair
  grind

private def L (t : Rat) (u : Col) := (1+t+t^2)*u 1-t*(1+t)*u 2
private def K (t : Rat) (u : Col) := (1+t)*u 2-u 1

private theorem plane (t : Rat) (u x : Col) (hx : pair t root x = 0) :
    pair t u x = L t u*x 0 + K t u*x 2 := by
  simp [pair,root,supported] at hx
  unfold pair L K
  grind

private theorem rows (a b c d i j k l : Rat) (nz : a*i+b*j ≠ 0)
    (x : a*k+b*l = 0) (y : c*i+d*j = 0) (z : c*k+d*l = 0) :
    (k = 0 ∧ l = 0) ∨ (c = 0 ∧ d = 0) := by
  by_cases h : i*l-j*k = 0
  · have eq : (a*i+b*j)*k = 0 ∧ (a*i+b*j)*l = 0 := by grind
    exact .inl ⟨(Rat.mul_eq_zero.mp eq.1).resolve_left nz,
      (Rat.mul_eq_zero.mp eq.2).resolve_left nz⟩
  · have eq : (i*l-j*k)*c = 0 ∧ (i*l-j*k)*d = 0 := by grind
    exact .inr ⟨(Rat.mul_eq_zero.mp eq.1).resolve_left h,
      (Rat.mul_eq_zero.mp eq.2).resolve_left h⟩

/-- In the two-dimensional orthogonal plane a nonzero pairing
precludes a second, mutually orthogonal pair of null vectors. -/
theorem plane_alternative (t : Rat) (hne : t ≠ -1) (u v x y : Col)
    (ve : pair t v root = 0) (ex : pair t root x = 0) (ey : pair t root y = 0)
    (ux : pair t u x ≠ 0) (uy : pair t u y = 0)
    (vx : pair t v x = 0) (vy : pair t v y = 0) :
    (∀ j, y j = 0) ∨ (∀ j, v j = 0) := by
  rw [plane t u x ex] at ux
  rw [plane t u y ey] at uy
  rw [plane t v x ex] at vx
  rw [plane t v y ey] at vy
  rcases rows _ _ _ _ _ _ _ _ ux uy vx vy with ⟨y0,y2⟩ | ⟨a,b⟩
  · left
    simp [pair,root,supported] at ey
    intro j
    rcases fin_three j with rfl | rfl | rfl <;> grind
  · right
    unfold L at a
    unfold K at b
    simp [pair,root,supported] at ve
    have sq : 0 ≤ t^2 := OrderedRing.sq_nonneg
    have v1 : v 1 = 0 := by
      have h : (1+t^2)*v 1 = 0 := by grind
      exact (Rat.mul_eq_zero.mp h).resolve_left (by grind)
    intro j
    rcases fin_three j with rfl | rfl | rfl <;> grind

private theorem second (t a d : Rat) (ht : t ≠ 0) (hne : t ≠ -1)
    (w : BraidWord 3) (e : Col)
    (first : standardBurauTrace t t⁻¹ w = -a)
    (next : (-t)^writhe w * standardBurauTrace t⁻¹ t w = d)
    (forward : pair t e (burauWord t t⁻¹ w e) = 0)
    (backward : pair t (burauWord t⁻¹ t w e) e = 0) :
    pair t e (burauWord t t⁻¹ w (burauWord t t⁻¹ w e)) = -d*pair t e e := by
  let b := burauWord t t⁻¹ w
  let u := burauWord t⁻¹ t w e
  have cubic : addScaled (addScaled (b (b (b e))) a (b (b e))) d (b e) =
      fun j => (-t)^writhe w * e j := by
    funext j
    have h := standardBurau_cayleyHamilton t ht hne w e j
    dsimp only at h
    rw [first,next] at h
    unfold addScaled b
    grind
  have h := congrArg (pair t u) cubic
  have rhs : pair t u (fun j => (-t)^writhe w * e j) = 0 := by
    change pair t u e = 0 at backward
    unfold pair at backward ⊢
    grind
  rw [right,right,rhs] at h
  dsimp only [u,b] at h
  rw [invariant t ht,invariant t ht,invariant t ht,forward] at h
  grind

def Along (t ti d : Rat) (w : BraidWord 3) : Prop :=
  ∀ j, burauWord t ti w (burauWord t ti w root) j = -d*root j

def Miss (t ti : Rat) (w : BraidWord 3) : Prop :=
  let x := burauWord t ti w root
  (1+t)*x 0-x 1 = 0

private theorem miss_pair (t ti : Rat) (w : BraidWord 3) (h : Miss t ti w) :
    pair t root (burauWord t ti w root) = 0 := by
  simpa [root,pair,supported,Miss,Rat.add_zero] using h

theorem arc (t a ai d di : Rat) (ht : t ≠ 0) (hne : t ≠ -1) (inv : d*di = 1)
    (w : BraidWord 3)
    (first : standardBurauTrace t t⁻¹ w = -a)
    (first' : standardBurauTrace t⁻¹ t w = -ai)
    (next : (-t)^writhe w * standardBurauTrace t⁻¹ t w = d)
    (next' : (-(t⁻¹))^writhe w * standardBurauTrace t t⁻¹ w = di)
    (miss : Miss t t⁻¹ w) (miss' : Miss t⁻¹ t w) :
    Along t t⁻¹ d w ∨ Along t⁻¹ t di w := by
  let b := burauWord t t⁻¹ w
  let c := burauWord t⁻¹ t w
  let e := root
  have tinv := Rat.mul_inv_cancel _ ht
  have f : pair t e (b e) = 0 := miss_pair _ _ w miss
  have g : pair t⁻¹ e (c e) = 0 := miss_pair _ _ w miss'
  have r : pair t (c e) e = 0 := by rw [swap _ ht,g,Rat.mul_zero]
  have h := second t a d ht hne w e first next f r
  have h' : pair t (c (c e)) e = -di*pair t e e := by
    have hi := second t⁻¹ ai di (by grind) (by grind) w e
    rw [Rat.inv_inv] at hi
    have rev : pair t⁻¹ (b e) e = 0 := by
      rw [swap _ (by grind),Rat.inv_inv,f,Rat.mul_zero]
    rw [swap _ ht,hi first' next' g rev,swap t ht e e]
    grind
  change pair t e (b (b e)) = _ at h
  have i (x y : Col) : pair t (c x) (b y) = pair t x y := invariant t ht w x y
  have nz : pair t (c e) (b e) ≠ 0 := by
    rw [i]
    simp [e,pair,root,supported]
    grind
  have alt := plane_alternative t hne (c e) (addScaled (c (c e)) di e)
    (b e) (addScaled (b (b e)) d e)
    (by rw [left,h']; grind) f (by rw [right,h]; grind) nz
    (by rw [right,i,f,r]; grind) (by rw [left,i,r,f]; grind)
    (by rw [left,right,right,i,i,h,h']; grind)
  rcases alt with y | v
  · left
    intro j
    have := y j
    dsimp only [addScaled,b,e] at this
    grind
  · right
    intro j
    have := v j
    dsimp only [addScaled,c,e] at this
    grind

/-- The two rows of the negative parabolic table. The square acts
by -d on the two-dimensional summand. -/
def Row (t d : Rat) (w : BraidWord 3) : Prop :=
  (writhe w = 3 ∧ foldedBurauTrace t t⁻¹ w = t^3-1 ∧ d = t) ∨
  (writhe w = 1 ∧ foldedBurauTrace t t⁻¹ w = t^3-(t⁻¹)^2 ∧ d = t⁻¹)

private theorem inverse_row (t d : Rat) (ht : t ≠ 0) (w : BraidWord 3) (row : Row t d w) :
    Row t⁻¹ d⁻¹ w := by
  have inv := Rat.mul_inv_cancel _ ht
  have f := foldedBurauTrace_reciprocal t ht w
  unfold Row
  rw [Rat.inv_inv]
  rcases row with ⟨hw,hf,rfl⟩ | ⟨hw,hf,rfl⟩
  · rw [hf,hw,show (3 : Int) = ((3 : Nat) : Int) by rfl,Rat.zpow_natCast] at f
    exact .inl ⟨hw,by grind,rfl⟩
  · rw [hf,hw,show (1 : Int) = ((1 : Nat) : Int) by rfl,Rat.zpow_natCast] at f
    exact .inr ⟨hw,by grind,Rat.inv_inv t⟩

private theorem data (t d : Rat) (ht : t ≠ 0) (w : BraidWord 3)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (row : Row t d w) :
    standardBurauTrace t t⁻¹ w = -(t^2) ∧ (-(t⁻¹))^writhe w * standardBurauTrace t t⁻¹ w = d⁻¹ := by
  have first := unitJones_standardTrace_parabolic t ht w knot unit (by unfold Row at row; grind)
  have inv := Rat.mul_inv_cancel _ ht
  refine ⟨first,?_⟩
  rw [first]
  rcases row with ⟨hw,_,rfl⟩ | ⟨hw,_,rfl⟩
  · rw [hw,show (3 : Int) = ((3 : Nat) : Int) by rfl,Rat.zpow_natCast]
    grind
  · rw [hw,show (1 : Int) = ((1 : Nat) : Int) by rfl,Rat.zpow_natCast]
    grind

/-- At any regular rational parameter and its reciprocal, a vanishing
arc pairing forces preservation of the first line at one of the two.
The row hypothesis is needed only at the forward parameter. -/
theorem unitJones_arc (t d : Rat) (ht : t ≠ 0) (hne : t ≠ -1)
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (row : Row t d w) (miss : Miss t t⁻¹ w) (miss' : Miss t⁻¹ t w) :
    Along t t⁻¹ d w ∨ Along t⁻¹ t d⁻¹ w := by
  have inv := Rat.mul_inv_cancel _ ht
  have hd : d ≠ 0 := by unfold Row at row; grind
  obtain ⟨first,next'⟩ := data t d ht w knot unit row
  have other := data t⁻¹ d⁻¹ (by grind) w knot unit (inverse_row t d ht w row)
  simp only [Rat.inv_inv] at other
  exact arc t _ _ d d⁻¹ ht hne (Rat.mul_inv_cancel _ hd) w first other.1
    other.2 next' miss miss'

open SparseLaurent

private theorem samples (p : Rat → Prop) (h : ∀ t : Rat, 1 < t → p t ∨ p t⁻¹) (n : Nat) :
    ∃ (l : List Rat) (b : Rat), l.length = n ∧ l.Nodup ∧ 1 < b ∧
      ∀ t ∈ l, t ≠ 0 ∧ p t ∧ t < b ∧ t⁻¹ < b := by
  induction n with
  | zero => exact ⟨[],2,by simp; decide⟩
  | succ n ih =>
    obtain ⟨l,b,len,nd,big,ok⟩ := ih
    have bt : b*b⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    have small : b⁻¹ < b := by
      have bb := Rat.mul_lt_mul_of_pos_left big (show 0 < b by grind)
      exact Rat.lt_of_mul_lt_mul_left (by grind : b*b⁻¹ < b*b) (by grind)
    have pick : ∃ t, (t = b ∨ t = b⁻¹) ∧ p t := by
      rcases h b big with hb | hb
      · exact ⟨b,.inl rfl,hb⟩
      · exact ⟨b⁻¹,.inr rfl,hb⟩
    obtain ⟨t,eq,ht⟩ := pick
    have swap' := Rat.inv_inv b
    refine ⟨t::l,b+1,by simp [len],List.nodup_cons.mpr ⟨?_,nd⟩,by grind,?_⟩
    · intro hm
      have := ok t hm
      grind
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · grind
      · have := ok x hm
        grind

/-- A zero in every reciprocal pair suffices for Laurent vanishing. -/
theorem reciprocal_zeros (p : Laurent)
    (zero : ∀ t : Rat, ∀ ht : 1 < t,
      p.val ⟨t,by grind⟩ = 0 ∨ p.val ⟨t⁻¹,by grind⟩ = 0)
    (u : Parameter) : p.val u = 0 := by
  obtain ⟨q,hq⟩ := p.property
  let keys := 0 :: q.map Prod.fst
  let lo := keys.min (by simp [keys])
  let hi := keys.max (by simp [keys])
  have support : SupportedIn q lo hi := by
    intro e outside
    apply coefficient_eq_zero_of_absent
    intro hm
    have mem : e ∈ keys := List.mem_cons_of_mem _ hm
    have a : lo ≤ e := List.min_le_of_mem mem
    have b : e ≤ hi := List.le_max_of_mem mem
    omega
  have alt (t : Rat) (ht : 1 < t) : evaluate t q = 0 ∨ evaluate t⁻¹ q = 0 := by
    have eq := zero t ht
    rwa [hq] at eq
  obtain ⟨l,_,count,nd,_,ok⟩ := samples (fun t => evaluate t q = 0) alt (hi-lo+1).toNat
  have coeff := coefficient_eq_of_samples q [] lo hi l nd (fun t h => (ok t h).1)
    (by omega) support (fun _ _ => rfl) (fun t h => (ok t h).2.1)
  rw [hq]
  exact evaluate_congr u.val (congrFun coeff)

private theorem specialize (t : Parameter) (w : BraidWord 3) (v : Column3 Laurent) :
    (fun j => (burauWord (monomial 1) (monomial (-1)) w v j).val t) =
      burauWord t.val t.val⁻¹ w (fun j => (v j).val t) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [burauWord,burauWord,← ih]
    funext j
    have sub (a b : Laurent) : (a-b).val t = a.val t - b.val t := by
      change a.val t + -(b.val t) = a.val t - b.val t
      grind
    have zx : (0 : Laurent).val t = 0 := rfl
    rcases fin_three j with rfl | rfl | rfl <;> cases hs : c.sign <;>
      simp only [burauGenerator,hs] <;> split <;>
      simp [add_value,mul_value,sub,zx,Field.zpow_neg_one]

def degree (w : BraidWord 3) : Int := if writhe w = 3 then 1 else -1

private theorem reverse_power (t : Rat) (w : BraidWord 3) :
    (t⁻¹)^degree w = (t^degree w)⁻¹ := by
  unfold degree
  split <;> simp [Field.zpow_neg_one]

/-- The square acts on the first simple root by the specified monomial
at every nonzero rational, including the singular parameter -1. -/
theorem unitJones_square (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (test : ∀ t : Rat, 0 < t → Row t (t^degree w) w ∧ Miss t t⁻¹ w)
    (t : Rat) (ht : t ≠ 0) : Along t t⁻¹ (t^degree w) w := by
  intro j
  let e : Column3 Laurent := supported 0 1
  let b := burauWord (monomial 1) (monomial (-1)) w
  let q := b (b e) j + monomial (degree w)*e j
  have eval (x : Parameter) : q.val x =
      burauWord x.val x.val⁻¹ w (burauWord x.val x.val⁻¹ w root) j +
        x.val^degree w * root j := by
    have ev : (fun i => (e i).val x) = root := by
      funext i
      unfold e root supported
      split <;> rfl
    have spec := specialize x w (b e)
    rw [show (fun i => (b e i).val x) = _ from specialize x w e,ev] at spec
    unfold q
    rw [add_value,mul_value,monomial_value,show (e j).val x = root j from congrFun ev j,
      show (b (b e) j).val x = _ from congrFun spec j]
  have alt (x : Rat) (hx : 1 < x) :
      q.val ⟨x,by grind⟩ = 0 ∨ q.val ⟨x⁻¹,by grind⟩ = 0 := by
    obtain ⟨row,miss⟩ := test x (by grind)
    have rev := (test x⁻¹ (Rat.inv_pos.mpr (by grind))).2
    rw [Rat.inv_inv] at rev
    rw [eval,eval]
    dsimp only
    rw [Rat.inv_inv,reverse_power]
    rcases unitJones_arc x _ (by grind) (by grind) w knot unit row miss rev with f | f
    · left
      rw [f j]
      grind
    · right
      rw [f j]
      grind
  have all := reciprocal_zeros q alt ⟨t,ht⟩
  rw [eval] at all
  dsimp only at all
  grind

private theorem linear (t ti : Rat) (w : BraidWord 3) (v : Col) (a : Rat) (u : Col) :
    burauWord t ti w (addScaled v a u) =
      addScaled (burauWord t ti w v) a (burauWord t ti w u) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [burauWord,ih]
    funext j
    rcases fin_three j with rfl | rfl | rfl <;> cases hs : c.sign <;>
      simp only [addScaled,burauGenerator,hs] <;> split <;> simp <;> grind

private theorem reflection (t ti : Rat) (v : Col) :
    burauGenerator t ti ⟨0,.positive⟩ v = addScaled v (-(pair t root v)) root := by
  funext j
  rcases fin_three j with rfl | rfl | rfl <;>
    simp [burauGenerator,addScaled,root,supported,pair] <;> grind

/-- In the two negative parabolic cases, a missed first arc makes the
square commute with the first half twist on every column. -/
theorem unitJones_commute (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (test : ∀ t : Rat, 0 < t → Row t (t^degree w) w ∧ Miss t t⁻¹ w)
    (t : Rat) (ht : t ≠ 0) (v : Col) :
    let b := burauWord t t⁻¹ w
    let a := burauGenerator t t⁻¹ ⟨0,.positive⟩
    b (b (a v)) = a (b (b v)) := by
  let b := burauWord t t⁻¹ w
  let c := burauWord t⁻¹ t w
  let d := t^degree w
  have inv := Rat.mul_inv_cancel _ ht
  have nz : d ≠ 0 := by unfold d degree; split <;> simp [Field.zpow_neg_one] <;> grind
  have dinv := Rat.mul_inv_cancel _ nz
  have f : b (b root) = fun j => -d*root j :=
    funext (unitJones_square w knot unit test t ht)
  have g : c (c root) = fun j => -d⁻¹*root j := by
    have z := unitJones_square w knot unit test t⁻¹ (by grind)
    rw [Rat.inv_inv, reverse_power] at z
    exact funext z
  have p : pair t (c (c root)) (b (b v)) = pair t root v :=
    (invariant t ht w (c root) (b v)).trans (invariant t ht w root v)
  rw [g] at p
  have scaled : pair t root (b (b v)) = -d*pair t root v := by
    unfold pair at p ⊢
    grind
  dsimp only
  rw [reflection,reflection,linear,linear]
  change addScaled (b (b v)) _ (b (b root)) = addScaled (b (b v)) (-(pair t root (b (b v)))) root
  rw [f,scaled]
  funext j
  unfold addScaled
  grind

end Jones.TL₄.ParabolicFold
