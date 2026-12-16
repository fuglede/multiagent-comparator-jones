import Proofs.ConwayTree

/-!
# Sharp triple comparison, after the scalar jet calculation

Use reciprocal denominators. Divide the curvature, the level and the
sum of variances by Q², and the signed sum of cubic terms by Q.
The analytic identification of the jet is separate from this module.
-/
namespace Jones.Arborescent.Triple
open Lean.Grind Lean.Grind.OrderedRing Tree

def U (a b c : Rat) := a^2+b^2+c^2
def S (a b c : Rat) := a*b+a*c+b*c
def T (a b c : Rat) := (a*b)^2+(a*c)^2+(b*c)^2
def D (a b c : Rat) := (a*b*c)^2

private theorem mono {a b x y : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a ≤ x) (hy : b ≤ y) : a*b ≤ x*y := by
  have := mul_nonneg (show 0 ≤ x-a by grind) hb
  have := mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ y-b by grind)
  grind

private theorem sq {a x : Rat} (ha : 0 ≤ a) (hx : a ≤ x) : a^2 ≤ x^2 := by
  have := mono ha ha hx hx
  grind

theorem monotone {a b c x y z : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : a ≤ x) (hy : b ≤ y) (hz : c ≤ z) :
    U a b c ≤ U x y z ∧ S a b c ≤ S x y z ∧ T a b c ≤ T x y z ∧ D a b c ≤ D x y z := by
  have ab := mono ha hb hx hy
  have ac := mono ha hc hx hz
  have bc := mono hb hc hy hz
  refine ⟨?_,?_,?_,sq (mul_nonneg (mul_nonneg ha hb) hc)
    (mono (mul_nonneg ha hb) hc ab hz)⟩
  · have := sq ha hx
    have := sq hb hy
    have := sq hc hz
    unfold U; grind
  · unfold S; grind
  · have := sq (mul_nonneg ha hb) ab
    have := sq (mul_nonneg ha hc) ac
    have := sq (mul_nonneg hb hc) bc
    unfold T; grind

/-- All triples outside (2,3,q) fall in these two boxes after sorting. -/
def Boxes (a b c : Rat) : Prop :=
  (a ≤ 1/3 ∧ b ≤ 1/4 ∧ c ≤ 1/5) ∨ (a = 1/2 ∧ b ≤ 1/5 ∧ c ≤ 1/7)

theorem endpoints {a b c : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : Boxes a b c) :
    U a b c ≤ 1/3 ∧ S a b c ≤ 1/5 ∧ T a b c ≤ 1/60 ∧ D a b c ≤ 1/3600 ∧
    (U a b c ≤ 1/4 ∨ a = 1/2) := by
  rcases h with ⟨x,y,z⟩|⟨x,y,z⟩
  · obtain ⟨u,s,t,d⟩ := monotone ha hb hc x y z
    have e : U (1/3) (1/4) (1/5) ≤ 1/4 ∧ S (1/3) (1/4) (1/5) ≤ 1/5 ∧
        T (1/3) (1/4) (1/5) ≤ 1/60 ∧ D (1/3) (1/4) (1/5) ≤ 1/3600 := by decide +kernel
    grind
  · obtain ⟨u,s,t,d⟩ := monotone ha hb hc (show a ≤ 1/2 by grind) y z
    have e : U (1/2) (1/5) (1/7) ≤ 1/3 ∧ S (1/2) (1/5) (1/7) ≤ 1/5 ∧
        T (1/2) (1/5) (1/7) ≤ 1/60 ∧ D (1/2) (1/5) (1/7) ≤ 1/3600 := by decide +kernel
    grind

theorem level_range {a b c l : Rat} (h : U a b c ≤ 1/3)
    (level : 576*l = (1-a^2)*(1-b^2)*(1-c^2)) :
    2/3 ≤ 576*l ∧ 576*l ≤ 1 ∧ (a = 1/2 → 576*l ≤ 3/4) := by
  have a2 := sq_nonneg (a := a)
  have b2 := sq_nonneg (a := b)
  have c2 := sq_nonneg (a := c)
  unfold U at h
  have bc : 0 ≤ (1-b^2)*(1-c^2) := mul_nonneg (by grind) (by grind)
  have t := mono (show 0 ≤ 1-b^2 by grind) (show 0 ≤ 1-c^2 by grind)
      (show 1-b^2 ≤ 1 by grind) (show 1-c^2 ≤ 1 by grind)
  have h1 := mono (show 0 ≤ 1-a^2 by grind) bc (show 1-a^2 ≤ 1 by grind)
      (show (1-b^2)*(1-c^2) ≤ 1 by grind)
  have := mul_nonneg a2 b2
  have := mul_nonneg a2 c2
  have := mul_nonneg (show 0 ≤ 1-a^2 by grind) (mul_nonneg b2 c2)
  refine ⟨by grind,by grind,?_⟩
  intro ah
  have up := mono (show 0 ≤ 1-a^2 by grind) bc
    (show 1-a^2 ≤ 3/4 by rw [ah]; decide +kernel)
    (show (1-b^2)*(1-c^2) ≤ 1 by grind)
  grind

/-- This step only uses the two one-box estimates in scaled form and
the explicit closure equation. -/
theorem numeric {u d j w l k : Rat} (small : 0 ≤ u ∧ u ≤ 1/3)
    (recip : 0 ≤ d ∧ d ≤ 1/3600) (cubic : -(1/5) ≤ 12*j ∧ 12*j ≤ 1/5)
    (variance : 0 ≤ w ∧ 4*w ≤ 1/60)
    (level : 2/3 ≤ 576*l ∧ 576*l ≤ 1) (alt : u ≤ 1/4 ∨ 576*l ≤ 3/4)
    (jet : 12*k = 3*(1-u)^2 - 24*j - 6*(5-u)*d + d*(1-d) - 12*w) :
    (48*l < k ∧ k < 288*l) ∧ 56*l ≤ k := by
  have up := sq (show 0 ≤ 1-u by grind) (show 1-u ≤ 1 by grind)
  have dn := sq (show (0:Rat) ≤ 2/3 by decide +kernel) (show 2/3 ≤ 1-u by grind)
  have dd := mul_nonneg recip.1 (show 0 ≤ 1-d by grind)
  have du := mul_nonneg recip.1 small.1
  have dm := mul_nonneg recip.1 (show 0 ≤ 29-6*u+d by grind)
  rcases alt with a|a
  · have := sq (show (0:Rat) ≤ 3/4 by decide +kernel) (show 3/4 ≤ 1-u by grind)
    grind
  · grind

structure JetBound (a b c j w l k : Rat) : Prop where
  pos : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c
  region : Boxes a b c
  cubic : -(S a b c) ≤ 12*j ∧ 12*j ≤ S a b c
  variance : 0 ≤ w ∧ 4*w ≤ T a b c
  level : 576*l = (1-a^2)*(1-b^2)*(1-c^2)
  jet : 12*k = 3*(1-U a b c)^2 - 24*j - 6*(5-U a b c)*D a b c +
    D a b c*(1-D a b c) - 12*w

theorem strong {a b c j w l k : Rat} (h : JetBound a b c j w l k) :
    (48*l < k ∧ k < 288*l) ∧ 56*l ≤ k := by
  obtain ⟨ha,hb,hc⟩ := h.pos
  obtain ⟨u,s,t,d,r⟩ := endpoints ha hb hc h.region
  obtain ⟨lo,hi,z⟩ := level_range u h.level
  have hu : 0 ≤ U a b c := by
    have := sq_nonneg (a := a)
    have := sq_nonneg (a := b)
    have := sq_nonneg (a := c)
    unfold U; grind
  have hj := h.cubic
  have hw := h.variance
  exact numeric ⟨hu,u⟩ ⟨sq_nonneg,d⟩ (by grind) (by grind) ⟨lo,hi⟩ (by grind) h.jet

theorem proper {a b c j w l k : Rat} (h : JetBound a b c j w l k) :
    48*l < k ∧ k < 288*l := (strong h).1

/-- The exception is a whole signed filling line. Only the leading
coefficient, the zero filling and the filling at one are needed. -/
theorem signed {n l k d e : Int} (hn : n ≠ 0)
    (level : 576*l = (2^2-1)*(3^2-1)*((6*n+1)^2-1))
    (zero : e = 0) (one : 132+d+e = 216) (poly : k = 132*n^2+d*n+e) :
    48*l ≤ k ∧ k < 288*l ∧ (k = 48*l ↔ n = -1) := by
  have lg : 2*l = 3*n^2+n := by grind
  have diff : k - 48*l = 60*n*(n+1) := by grind
  have diff2 : 288*l-k = 60*n*(5*n+1) := by grind
  by_cases hn' : 0 < n
  · have := Int.mul_pos hn' (show 0 < n+1 by omega)
    have := Int.mul_pos hn' (show 0 < 5*n+1 by omega)
    grind
  by_cases h : n = -1
  · subst n; grind
  have := Int.mul_pos (show 0 < -n by omega) (show 0 < -(n+1) by omega)
  have := Int.mul_pos (show 0 < -n by omega) (show 0 < -(5*n+1) by omega)
  grind

/-- Scalar evidence available *before* applying the triple comparison.
The proper case uses a positive change of scale (1/Q²). -/
inductive Cap (l k : Int) : Prop
  | trivial (hl : l = 0) (hk : k = 0)
  | ordinary (a b c j w r : Rat) (positive : 0 < r)
      (jet : JetBound a b c j w (l*r) (k*r))
  | family (n d e : Int) (hn : n ≠ 0)
      (level : 576*l = (2^2-1)*(3^2-1)*((6*n+1)^2-1))
      (zero : e = 0) (one : 132+d+e = 216) (poly : k = 132*n^2+d*n+e)

private theorem unscale (k l : Int) (r : Rat) (pos : 0 < r)
    (h : 48*((l:Rat)*r) < (k:Rat)*r ∧ (k:Rat)*r < 288*((l:Rat)*r)) :
    48*l < k ∧ k < 288*l := by
  constructor
  · apply Classical.byContradiction
    intro low
    have le : (k : Rat) ≤ 48*(l:Rat) := by
      have := Rat.intCast_le_intCast.mpr (show k ≤ 48*l by omega)
      simpa using this
    have := mul_nonneg (show 0 ≤ 48*(l:Rat)-(k:Rat) by grind) (show 0 ≤ r by grind)
    grind
  · apply Classical.byContradiction
    intro high
    have le : 288*(l:Rat) ≤ (k:Rat) := by
      have := Rat.intCast_le_intCast.mpr (show 288*l ≤ k by omega)
      simpa using this
    have := mul_nonneg (show 0 ≤ (k:Rat)-288*(l:Rat) by grind) (show 0 ≤ r by grind)
    grind

theorem Cap.compare {l k : Int} (h : Cap l k) :
    48*l ≤ k ∧ k ≤ 288*l ∧ (k = 48*l → l = 0 ∨ l = 1) ∧ (k = 288*l → l = 0) := by
  cases h with
  | trivial hl hk => omega
  | ordinary a b c j w r hp eq =>
    have := unscale _ _ _ hp (proper eq)
    omega
  | family n d e hn level zero one poly =>
    obtain ⟨le,lt,iff⟩ := signed hn level zero one poly
    refine ⟨le,by omega,?_,by omega⟩
    intro he
    have := iff.mp he
    subst n
    omega

/-- The only possible loss in the stronger estimate is a level-one
vertex of curvature 48. Such a vertex may lie inside a larger tree. -/
theorem Cap.gap {l k : Int} (h : Cap l k) : 56*l ≤ k ∨ (l = 1 ∧ k = 48) := by
  cases h with
  | trivial hl hk => omega
  | ordinary a b c j w r hp eq =>
    have u := (strong eq).2
    left
    apply Classical.byContradiction
    intro bad
    have d : (k : Rat) < 56*(l:Rat) := by
      have := Rat.intCast_lt_intCast.mpr (show k < 56*l by omega)
      simpa using this
    have := mul_pos (show 0 < 56*(l:Rat)-k by grind) hp
    grind
  | family n d e hn level zero one poly =>
    have lg : 2*l = 3*n^2+n := by grind
    have diff : k - 56*l = 8*n*(6*n+7) := by grind
    by_cases f : n = -1
    · subst n; omega
    by_cases u : 0 < n
    · have := Int.mul_pos u (show 0 < 6*n+7 by omega)
      grind
    have := Int.mul_pos (show 0 < -n by omega) (show 0 < -(6*n+7) by omega)
    grind

end Jones.Arborescent.Triple
