import Proofs.ConwayEdge

/-!
# Simultaneously bounded markings

Reduce the first two numerator residues, then reduce their sum modulo
the product. The last numerator and the other outgoing entries are
bounded by the same determinant argument. Zero denominators are allowed.
-/
namespace Jones.Arborescent.V
open Lean.Grind

def UnitVal (t : Int) := t = 1 ∨ t = -1

/-- Slot bounds include the strict inequality needed for a rational leaf. -/
def Good (x y : V) : Prop :=
  let k := max x.q y.q
  x.Fits k ∧ y.Fits k ∧ (2 ≤ x.q → -x.q < x.p ∧ x.p < x.q)

def Chart (x y z : V) : Prop :=
  x.Good (y.sum z) ∧ y.Good (z.sum x) ∧ z.Good (x.sum y)

private theorem div_unit (m t : Int) (hm : 0 ≤ m) (h : UnitVal (m*t)) :
    m = 1 ∧ (t = 1 ∨ t = -1) := by
  unfold UnitVal at h
  have ht : t ≠ 0 := by intro e; subst t; simp at h
  by_cases a : m = 0
  · subst m; simp at h
  have : m = 1 := by
    by_cases b : t > 0
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) hm
      omega
    · have := Int.mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) hm
      simp at this; omega
  subst m; simp_all

private theorem mate (a p c d : Int) (ha : 1 ≤ a) (hc : 0 ≤ c)
    (hp : -a < p ∧ p < a) (he : UnitVal (a*d+p*c)) :
    -(max 1 c) ≤ d ∧ d ≤ max 1 c ∧ (2 ≤ c → -c < d ∧ d < c) := by
  have low := Int.mul_le_mul_of_nonneg_right (show -a+1 ≤ p by omega) hc
  have high := Int.mul_le_mul_of_nonneg_right (show p ≤ a-1 by omega) hc
  by_cases zero : c = 0
  · subst c
    simp only [Int.mul_zero,Int.add_zero] at he
    have := div_unit a d (by omega) he
    omega
  have e := he
  unfold UnitVal at e
  have l : -c ≤ d := by
    by_cases h : d < -c
    · have := Int.mul_le_mul_of_nonneg_left (show d ≤ -c-1 by omega) (show 0 ≤ a by omega)
      grind
    · omega
  have r : d ≤ c := by
    by_cases h : c < d
    · have := Int.mul_le_mul_of_nonneg_left (show c+1 ≤ d by omega) (show 0 ≤ a by omega)
      grind
    · omega
  refine ⟨by omega,by omega,?_⟩
  intro h
  have ne : d ≠ c := by
    intro u; subst d
    have := div_unit c (a+p) hc (by unfold UnitVal; grind)
    omega
  have ne' : d ≠ -c := by
    intro u; subst d
    have := div_unit c (p-a) hc (by unfold UnitVal; grind)
    omega
  omega

private theorem good_of_lt (x y : V) (hx : 1 ≤ x.q) (hy : 0 ≤ y.q)
    (hp : -x.q < x.p ∧ x.p < x.q) (he : UnitVal (x.pair y)) : x.Good y := by
  have := mate x.q x.p y.q y.p hx hy hp he
  simp only [Good,Fits]; omega

private theorem finish (x y z : V) (hx : 1 ≤ x.q) (hy : 1 ≤ y.q) (hz : 0 ≤ z.q)
    (rx : -x.q < x.p ∧ x.p < x.q) (ry : -y.q < y.p ∧ y.p < y.q)
    (r : 0 ≤ (x.sum y).p ∧ (x.sum y).p < (x.sum y).q)
    (h : UnitVal (x.pair (y.sum z))) : Chart x y z := by
  have e : UnitVal (z.pair (x.sum y)) := by rwa [rotate_pair, rotate_pair] at h
  have ab : 1 ≤ (x.sum y).q := Int.mul_pos hx hy
  have t := mate (x.sum y).q (x.sum y).p z.q z.p ab hz (by omega)
    (by unfold UnitVal pair at *; grind)
  refine ⟨good_of_lt _ _ hx (Int.mul_nonneg (by omega : 0 ≤ y.q) hz) rx h,
    good_of_lt _ _ hy (Int.mul_nonneg hz (by omega : 0 ≤ x.q)) ry
      (by rwa [rotate_pair] at h), ?_⟩
  simp only [Good,Fits]; omega

/-- Any numerators at a primitive vertex with a unit pairing can be
changed to a bounded chart using only balanced integral shifts. -/
def CanMark (x y z : V) :=
  ∃ a b c : Int, a+b+c = 0 ∧ Chart (x.shift a) (y.shift b) (z.shift c)

private theorem first_two (x y z : V) (hx : 1 ≤ x.q) (hy : 1 ≤ y.q) (hz : 0 ≤ z.q)
    (h : UnitVal (x.pair (y.sum z))) : CanMark x y z := by
  let a := -(x.p / x.q)
  let b := -(y.p / y.q)
  have ex : (x.shift a).p = x.p % x.q := by
    have := Int.emod_add_mul_ediv x.p x.q
    simp only [shift,a]; grind
  have ey : (y.shift b).p = y.p % y.q := by
    have := Int.emod_add_mul_ediv y.p y.q
    simp only [shift,b]; grind
  have rx : 0 ≤ (x.shift a).p ∧ (x.shift a).p < x.q := by
    rw [ex]; exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hx⟩
  have ry : 0 ≤ (y.shift b).p ∧ (y.shift b).p < y.q := by
    rw [ey]; exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hy⟩
  let P := (x.shift a).p
  let R := (y.shift b).p
  have hx' := Int.mul_lt_mul_of_pos_right rx.2 hy
  have hy' := Int.mul_lt_mul_of_pos_left ry.2 hx
  have hl := Int.mul_nonneg rx.1 (show 0 ≤ y.q by omega)
  have hr := Int.mul_nonneg (show 0 ≤ x.q by omega) ry.1
  change P*y.q < _ at hx'
  change x.q*R < _ at hy'
  change 0 ≤ P*y.q at hl
  change 0 ≤ x.q*R at hr
  by_cases lt : P*y.q + x.q*R < x.q*y.q
  · refine ⟨a,b,-(a+b),by omega,?_⟩
    refine finish _ _ _ hx hy hz ?_ ?_ ?_ ?_
    · change -x.q < _ ∧ _ < x.q; omega
    · change -y.q < _ ∧ _ < y.q; omega
    · change 0 ≤ P*y.q+x.q*R ∧ _ < _
      exact ⟨by omega,lt⟩
    · rwa [(shifted_connector x y z a b (-(a+b)) (by omega)).2.2.2]
  · have nz : 0 < P := by
      by_cases hp : P = 0
      · rw [hp,Int.zero_mul,Int.zero_add] at lt; contradiction
      · change 0 ≤ P ∧ P < x.q at rx
        omega
    have ra : (x.shift (a-1)).p = P-x.q := by simp only [P,shift]; grind
    refine ⟨a-1,b,-(a-1+b),by omega,?_⟩
    refine finish _ _ _ hx hy hz ?_ ?_ ?_ ?_
    · change 0 ≤ P ∧ P < x.q at rx
      change -x.q < _ ∧ _ < x.q; omega
    · change -y.q < _ ∧ _ < y.q; omega
    · change 0 ≤ (x.shift (a-1)).p*y.q+x.q*R ∧
        (x.shift (a-1)).p*y.q+x.q*R < x.q*y.q
      rw [ra,Int.sub_mul]; omega
    · rwa [(shifted_connector x y z (a-1) b (-(a-1+b)) (by omega)).2.2.2]

private theorem cycle {x y z : V} (h : CanMark y z x) : CanMark x y z := by
  obtain ⟨b,c,a,e,h1,h2,h3⟩ := h
  exact ⟨a,b,c,by omega,h3,h1,h2⟩

theorem mark (x y z : V) (hx : 0 ≤ x.q) (hy : 0 ≤ y.q) (hz : 0 ≤ z.q)
    (h : UnitVal (x.pair (y.sum z))) : CanMark x y z := by
  by_cases h0 : x.q = 0
  · have h' := h
    simp only [UnitVal,pair,sum,h0,Int.zero_mul,Int.zero_add] at h'
    have nz : y.q ≠ 0 ∧ z.q ≠ 0 := by
      constructor <;> intro t <;> simp [t] at h'
    exact cycle (first_two y z x (by omega) (by omega) hx (by rwa [rotate_pair] at h))
  by_cases h1 : y.q = 0
  · have h' := h
    have nz : z.q ≠ 0 := by
      intro t; simp [UnitVal,pair,sum,h1,t] at h'
    exact cycle (cycle (first_two z x y (by omega) (by omega) hy
      (by rwa [rotate_pair,rotate_pair] at h)))
  exact first_two x y z (by omega) (by omega) hz h

/-- Complete a rational leaf to a small matrix using its actual
complementary column, then invoke the verified word construction. -/
theorem leaf (x y : V) (good : x.Good y) (hx : 2 ≤ x.q) (hu : UnitVal (x.pair y)) :
    ∃ w : M.Word, w.val.act ⟨1,0⟩ = x ∧ w.cost ≤ x.q.toNat := by
  let r := y.sign (x.pair y)
  have he : x.pair r = 1 := by
    have e : x.pair r = x.pair y * x.pair y := by simp only [r,sign,pair]; grind
    rw [e]; rcases hu with u|u <;> rw [u] <;> decide
  let z : V := ⟨r.q % x.q,r.p+(r.q / x.q)*x.p⟩
  have hz : -x.q < z.q ∧ z.q < x.q := by
    have := Int.emod_nonneg r.q (show x.q ≠ 0 by omega)
    have := Int.emod_lt_of_pos r.q (show 0 < x.q by omega)
    simp only [z]; omega
  have unit : x.pair z = 1 := by
    have e := Int.emod_add_mul_ediv r.q x.q
    have e' := congrArg (fun t => x.p*t) e
    simp only [z,pair] at he ⊢
    grind
  have hp := good.2.2 hx
  have lo : x.q*z.p ≤ 1 + (x.q-1)*(x.q-1) ∧
            1 - (x.q-1)*(x.q-1) ≤ x.q*z.p := by
    have b : -(x.q-1) ≤ z.q ∧ z.q ≤ x.q-1 := by omega
    have c : -(x.q-1) ≤ x.p ∧ x.p ≤ x.q-1 := by omega
    have hh := Int.mul_nonneg (show 0 ≤ x.q-1 by omega) (show 0 ≤ x.q-1 by omega)
    unfold pair at unit
    by_cases h : 0 ≤ x.p
    · have := Int.mul_le_mul_of_nonneg_left b.1 h
      have := Int.mul_le_mul_of_nonneg_left b.2 h
      have := Int.mul_le_mul_of_nonneg_right c.2 (show 0 ≤ x.q-1 by omega)
      grind
    · have := Int.mul_le_mul_of_nonneg_left b.1 (show 0 ≤ -x.p by omega)
      have := Int.mul_le_mul_of_nonneg_left b.2 (show 0 ≤ -x.p by omega)
      have := Int.mul_le_mul_of_nonneg_right c.1 (show 0 ≤ x.q-1 by omega)
      grind
  have hp' : -x.q ≤ z.p ∧ z.p ≤ x.q := by
    constructor
    · apply Classical.byContradiction
      intro t
      have := Int.mul_le_mul_of_nonneg_left (show z.p ≤ -x.q by omega) (show 0 ≤ x.q by omega)
      grind
    · apply Classical.byContradiction
      intro t
      have := Int.mul_le_mul_of_nonneg_left (show x.q ≤ z.p by omega) (show 0 ≤ x.q by omega)
      grind
  let C := M.frame x ⟨-z.q,z.p⟩
  have hC : C.det = 1 := by unfold pair at unit; simp only [C,M.frame,M.det]; grind
  have bC : C.Small x.q.toNat := by
    simp only [C,M.frame,M.Small]; omega
  obtain ⟨w,hw,h⟩ := M.short _ _ hC bC
  exact ⟨w,by rw [hw]; apply V.eq <;> simp [C,M.frame,M.act],h⟩

/-- Two local slot certificates suffice for an internal marked edge.
Only projective (sign-ambiguous) equality is needed at either end. -/
theorem draw_edge (g : M.Marking) (s t x w x' w' : V) (hd : g.linearPart.det = 1)
    (hx : 0 ≤ x.q) (hx' : 0 ≤ x'.q)
    (h : x.Good w) (h' : x'.Good w') (unit : UnitVal (x'.pair w'))
    (e : g.linearPart.act w' = x ∨ g.linearPart.act w' = x.sign (-1))
    (e' : g.linearPart.adj.act w = x' ∨ g.linearPart.adj.act w = x'.sign (-1)) :
    ∃ d : M.Drawing, M.Drawing.realizes s t d g ∧
      d.word.cost ≤ (max x.q w.q).toNat + (max x'.q w'.q).toNat := by
  apply M.marked_edge g s t w w' _ _ hd
  · rw [Int.toNat_of_nonneg (by omega)]
    rcases e with t|t
    · rw [t]; exact h.1
    · rw [t]; exact h.1.sign (.inr rfl)
  · rw [Int.toNat_of_nonneg (by omega)]
    exact h.2.1
  · rw [Int.toNat_of_nonneg (by omega)]
    rcases e' with t|t
    · rw [t]; exact h'.1
    · rw [t]; exact h'.1.sign (.inr rfl)
  · rw [Int.toNat_of_nonneg (by omega)]
    exact h'.2.1
  · rcases e' with t|t <;> rw [t] <;> simp only [UnitVal,pair,sign] at * <;> grind

def Projective (x y : V) := x = y ∨ x = y.sign (-1)

theorem Projective.shift_both {x y : V} (h : Projective x y) (k : Int) :
    Projective (x.shift k) (y.shift k) := by
  rcases h with rfl|e
  · exact .inl rfl
  · right
    rw [e]
    apply eq <;> simp only [shift,sign] <;> grind

/-- Feed the two locally normalized slots into the edge theorem. The
translation is the actual one after inserting the twists, whatever
their sides. No equality of the old and new offsets is required. -/
theorem collar_edge (s t r : V) (g : M) (x w x' w' : V) (a b : Int)
    (hd : g.det = 1) (hx : 0 ≤ x.q) (hx' : 0 ≤ x'.q)
    (h : (x.shift a).Good (w.shift (-a)))
    (h' : (x'.shift b).Good (w'.shift (-b)))
    (unit : UnitVal (x'.pair w'))
    (e : Projective (g.act w') x) (e' : Projective (g.adj.act w) x') :
    let G := ((M.twist a).mul g).mul (M.twist b)
    ∃ d : M.Drawing, M.Drawing.realizes s t d ⟨G,r⟩ ∧
      d.word.cost ≤ (max x.q w.q).toNat + (max x'.q w'.q).toNat := by
  obtain ⟨p,q,u⟩ := M.remark g w w' a b
  exact draw_edge ⟨_,r⟩ s t (x.shift a) (w.shift (-a)) (x'.shift b) (w'.shift (-b))
    (u.trans hd) hx hx' h h' (by rwa [pair_shift])
    (p.symm ▸ e.shift_both a) (q.symm ▸ e'.shift_both b)

end Jones.Arborescent.V
