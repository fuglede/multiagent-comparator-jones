/-!
# Short boundary words for the four-pointed sphere

The exact integral lift is retained. The final box half turn (a translation
by 2-torsion in the pillowcase description) is recorded separately.
All crossing counts below are counts of the exhibited syntax.
-/
namespace Jones.Arborescent
open Lean.Grind

structure M where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

namespace M
def one : M := ⟨1,0,0,1⟩
def turn : M := ⟨0,1,-1,0⟩
def twist (k : Int) : M := ⟨1,0,k,1⟩
def mul (x y : M) : M :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩
def inv (x : M) : M := ⟨x.d,-x.b,-x.c,x.a⟩
def adj (x : M) : M := ⟨x.d,x.b,x.c,x.a⟩
def det (x : M) := x.a*x.d-x.b*x.c
def Small (x : M) (k : Nat) : Prop :=
  - (k:Int) ≤ x.a ∧ x.a ≤ k ∧ - (k:Int) ≤ x.b ∧ x.b ≤ k ∧
  - (k:Int) ≤ x.c ∧ x.c ≤ k ∧ - (k:Int) ≤ x.d ∧ x.d ≤ k

theorem eq {x y : M} (a : x.a = y.a) (b : x.b = y.b)
    (c : x.c = y.c) (d : x.d = y.d) : x = y := by
  cases x; cases y; simp_all

theorem det_mul (x y : M) : (x.mul y).det = x.det*y.det := by
  simp only [det,mul]; grind
theorem assoc (x y z : M) : (x.mul y).mul z = x.mul (y.mul z) := by
  apply eq <;> simp only [mul] <;> grind
theorem cancel (x y : M) (h : y.det = 1) : (x.mul y).mul y.inv = x := by
  rw [assoc]
  have e : y.mul y.inv = one := by
    unfold det at h
    apply eq <;> simp only [one,inv,mul] <;> grind
  rw [e]; apply eq <;> simp [mul,one]

/-- Words in quarter turns, one positive crossing and their inverses. -/
inductive Word
  | empty | S | T | rev (w : Word) | cat (u v : Word)
def Word.val : Word → M
  | .empty => one
  | .S => turn
  | .T => twist 1
  | .rev w => w.val.inv
  | .cat u v => u.val.mul v.val
def Word.cost : Word → Nat
  | .empty | .S => 0
  | .T => 1
  | .rev w => w.cost
  | .cat u v => u.cost + v.cost

def Draw (x : M) (k : Nat) := ∃ w : Word, w.val = x ∧ w.cost ≤ k

theorem Draw.cat {x y : M} {k l} (hx : x.Draw k) (hy : y.Draw l) :
    (x.mul y).Draw (k+l) := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  exact ⟨.cat u v,rfl,Nat.add_le_add hu hv⟩
theorem Draw.rev {x : M} {k} (hx : x.Draw k) : x.inv.Draw k := by
  obtain ⟨u,rfl,hu⟩ := hx
  exact ⟨.rev u,rfl,hu⟩
theorem Draw.mono {x : M} {k l} (hx : x.Draw k) (kl : k ≤ l) : x.Draw l := by
  obtain ⟨w,r,h⟩ := hx
  exact ⟨w,r,Nat.le_trans h kl⟩

private theorem rot : turn.Draw 0 := ⟨.S,rfl,Nat.le_refl _⟩
private theorem pos : (twist 1).Draw 1 := ⟨.T,rfl,Nat.le_refl _⟩
private theorem neg : (twist (-1)).Draw 1 := by exact pos.rev

private theorem leftTurn {x : M} {k} (h : (turn.mul x).Draw k) :
    x.Draw k := by
  have t := rot.rev.cat h
  have e : turn.inv.mul (turn.mul x) = x := by
    apply eq <;> simp [turn,mul,inv]
  rwa [e,Nat.zero_add] at t

private theorem rightTurn {x : M} {k} (h : (x.mul turn).Draw k) :
    x.Draw k := by
  have t := h.cat rot.rev
  rwa [cancel x turn (by decide),Nat.add_zero] at t

private theorem tiny (b c d : Int) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1)
    (hd : d ≤ 1) (h : d-b*c = 1) : Draw ⟨1,b,c,d⟩ 1 := by
  have casesB : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  have casesC : c = -1 ∨ c = 0 ∨ c = 1 := by omega
  rcases casesB with rfl|rfl|rfl <;> rcases casesC with rfl|rfl|rfl <;>
    simp at h <;> first | omega | skip
  all_goals
    first | have e : d = 0 := by omega
            rw [e]
          | have e : d = 1 := by omega
            rw [e]
  all_goals
    first | exact rot.cat pos | exact rot.rev.cat neg
          | exact (rot.cat pos).cat rot.rev | exact (rot.cat neg).cat rot.rev
          | exact pos | exact neg | exact ⟨.empty,rfl,by decide⟩

private theorem magnitude {x y k l : Int} (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hx : -k ≤ x ∧ x ≤ k) (hy : -l ≤ y ∧ y ≤ l) :
    -(k*l) ≤ x*y ∧ x*y ≤ k*l := by
  rcases Int.le_total 0 x with h|h <;> rcases Int.le_total 0 y with t|t
  · have := Int.mul_nonneg h t
    have := Int.mul_le_mul_of_nonneg_right hx.2 t
    have := Int.mul_le_mul_of_nonneg_left hy.2 hk
    have := Int.mul_nonneg hk hl
    grind
  · have := Int.mul_nonneg h (show 0 ≤ -y by omega)
    have := Int.mul_le_mul_of_nonneg_right hx.2 (show 0 ≤ -y by omega)
    have := Int.mul_le_mul_of_nonneg_left hy.1 hk
    have := Int.mul_nonneg hk hl
    grind
  · have := Int.mul_nonneg (show 0 ≤ -x by omega) t
    have := Int.mul_le_mul_of_nonneg_right hx.1 t
    have := Int.mul_le_mul_of_nonneg_left hy.2 hk
    have := Int.mul_nonneg hk hl
    grind
  · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -y by omega)
    have := Int.mul_le_mul_of_nonneg_right hx.1 (show 0 ≤ -y by omega)
    have := Int.mul_le_mul_of_nonneg_left hy.1 hk
    have := Int.mul_nonneg hk hl
    grind

private theorem nodiv (a t : Int) (ha : 2 ≤ a) : a*t ≠ 1 := by
  intro h
  by_cases ht : 1 ≤ t
  · have := Int.mul_le_mul_of_nonneg_left ht (show 0 ≤ a by omega)
    grind
  · have := Int.mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ -t by omega)
    grind

private theorem strict (m b c d : Int) (hm : 2 ≤ m)
    (hb : -m ≤ b ∧ b ≤ m) (h : m*d-b*c = 1) :
    (-m < b ∧ b < m ∧ b ≠ 0) := by
  have lo : b ≠ -m := by
    intro e; subst b
    exact nodiv m (d+c) hm (by grind)
  have hi : b ≠ m := by
    intro e; subst b
    exact nodiv m (d-c) hm (by grind)
  have nz : b ≠ 0 := by
    intro e; subst b
    exact nodiv m d hm (by grind)
  omega

private theorem contract (m t : Int) (hm : 2 ≤ m)
    (h : -((m-1)*(m-1))-1 ≤ m*t ∧ m*t ≤ (m-1)*(m-1)+1) :
    -m < t ∧ t < m := by
  have h0 : 0 ≤ m := by omega
  constructor
  · apply Classical.byContradiction
    intro ht
    have := Int.mul_le_mul_of_nonneg_left (show t ≤ -m by omega) h0
    grind
  · apply Classical.byContradiction
    intro ht
    have := Int.mul_le_mul_of_nonneg_left (show m ≤ t by omega) h0
    grind

/-- With the positive maximum in the top left, subtract or add column
two. Both entries of the new column and the untouched column shrink
below the old maximum, even for triangular matrices. -/
private theorem reduce (m b c d : Int) (hm : 2 ≤ m)
    (hb : -m ≤ b ∧ b ≤ m) (hc : -m ≤ c ∧ c ≤ m) (h : m*d-b*c = 1) :
    -m < d ∧ d < m ∧ -m < b ∧ b < m ∧
    ((0 < b ∧ -m < c-d ∧ c-d < m) ∨ (b < 0 ∧ -m < c+d ∧ c+d < m)) := by
  obtain ⟨hb1,hb2,hb0⟩ := strict m b c d hm hb h
  obtain ⟨hc1,hc2,_⟩ := strict m c b d hm hc (by grind)
  have bound (u : Int) (hu : -(m-1) ≤ u ∧ u ≤ m-1) :=
    magnitude (k := m-1) (l := m-1) (x := u) (y := c)
      (by omega) (by omega) hu (by omega)
  have bc := bound b (by omega)
  have hd := contract m d hm (by grind)
  refine ⟨hd.1,hd.2,hb1,hb2,?_⟩
  by_cases hpos : 0 < b
  · have := bound (m-b) (by omega)
    exact .inl ⟨hpos,contract m (c-d) hm (by grind)⟩
  · have := bound (m+b) (by omega)
    exact .inr ⟨by omega,contract m (c+d) hm (by grind)⟩

private theorem orient (k : Nat)
    (top : ∀ x : M, x.det = 1 → x.Small k → x.a = (k:Int) → x.Draw k)
    (x : M) (det1 : x.det = 1) (hs : x.Small k) (he : x.a = k ∨ x.a = -(k:Int)) :
    x.Draw k := by
  rcases he with h|h
  · exact top x det1 hs h
  apply leftTurn
  apply leftTurn
  apply top
  · rw [det_mul,det_mul,det1]; decide
  · unfold Small at *
    simp [mul,turn] <;> omega
  · simp [mul,turn,h]

private theorem maxA (k : Nat)
    (top : ∀ x : M, x.det = 1 → x.Small k → x.a = (k:Int) → x.Draw k)
    (x : M) (det1 : x.det = 1) (hs : x.Small k)
    (he : x.a = k ∨ x.a = -(k:Int) ∨ x.c = k ∨ x.c = -(k:Int)) :
    x.Draw k := by
  by_cases e : x.a = k ∨ x.a = -(k:Int)
  · exact orient k top x det1 hs e
  apply leftTurn
  apply orient k top
  · rw [det_mul,det1]; decide
  · unfold Small at *
    simp [mul,turn] <;> omega
  · simp [turn,mul]; omega

theorem short (k : Nat) (x : M) (det1 : x.det = 1) (hs : x.Small k) :
    x.Draw k := by
  induction k generalizing x with
  | zero =>
    unfold Small at hs
    unfold det at det1
    grind
  | succ k ih =>
    have top (y : M) (hy : y.det = 1) (small : y.Small (k+1))
        (ha : y.a = ((k+1 : Nat):Int)) : y.Draw (k+1) := by
      obtain ⟨a,b,c,d⟩ := y
      simp only [det,Small] at hy small ha
      subst a
      by_cases hk : k = 0
      · subst k
        exact tiny b c d (by omega) (by omega) (by omega) (by simp at hy; omega)
      have hd := reduce ((k:Int)+1) b c d (by omega) (by omega) (by omega)
        (by simpa using hy)
      rcases hd with ⟨_,_,_,_,h|h⟩
      · have draws := ih ⟨(k:Int)+1-b,b,c-d,d⟩ (by simp [det]; grind)
          (by simp only [Small]; omega)
        have t := draws.cat pos
        simpa [mul,twist] using t
      · have draws := ih ⟨(k:Int)+1+b,b,c+d,d⟩ (by simp [det]; grind)
          (by simp only [Small]; omega)
        have t := draws.cat neg
        simpa [mul,twist,← Int.sub_eq_add_neg] using t
    by_cases sm : x.Small k
    · exact (ih x det1 sm).mono (by omega)
    by_cases e : x.a = (k:Int)+1 ∨ x.a = -((k:Int)+1) ∨
        x.c = (k:Int)+1 ∨ x.c = -((k:Int)+1)
    · exact maxA (k+1) top x det1 hs (by omega)
    apply rightTurn
    apply maxA (k+1) top
    · rw [det_mul,det1]; decide
    · unfold Small at *
      simp [turn,mul]; omega
    · unfold Small at *
      simp [turn,mul]; omega

end M
end Jones.Arborescent
