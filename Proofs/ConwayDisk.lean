import Proofs.ConwayContinuity

/-!
# A folded annulus is a disk with two marked points

The annulus has radius r in [0,1], and angle v of period two.
Its radius-zero circle is folded by v ~ -v. Work in four quadrants
with w = |1-2|v||, the sign of 1-2|v| and the sign of v. The resulting
piecewise linear coordinates avoid any trigonometric or limiting
argument. The deck involution, seams and the half turn are explicit.
-/

namespace Jones.Arborescent.Pillow.Disk
open Lean.Grind Lean.Grind.OrderedRing Std Strip
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

def clip (z : R) := if 0 ≤ z then z else 0
def mag (z : R) := if 0 ≤ z then z else -z
def side (s : Bool) (x : R) := if s then -x else x

def forward (r w : R) : Pt R :=
  (w+clip (r+w-1), r-clip (r+w-1))
def back (x y : R) : Pt R :=
  (y+clip (x+y-1), x-clip (x+y-1))

def Region (z : Pt R) := 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+2*z.2 ≤ 2
def Valid (z : Pt R) := interval z.1 ∧ interval z.2

theorem sector {r w : R} (a : interval r) (b : interval w) :
    Region (forward r w) ∧ back (forward r w).1 (forward r w).2 = (r,w) ∧
    ((forward r w).1 = 0 ↔ w = 0) ∧
    ((forward r w).2 = 0 ↔ r = 0 ∨ w = 1) := by
  simp only [Region,forward,back,clip,Prod.mk.injEq,interval] at *
  grind

theorem sector_back (z : Pt R) (a : Region z) :
    Valid (back z.1 z.2) ∧ forward (back z.1 z.2).1 (back z.1 z.2).2 = z := by
  obtain ⟨x,y⟩ := z
  simp only [Region,Valid,forward,back,clip,Prod.mk.injEq,interval] at *
  grind

structure Coord (R : Type) where
  r : R
  w : R
  i : Bool
  j : Bool

def Good (x : Coord R) := interval x.r ∧ interval x.w
def Same (x y : Coord R) :=
  x.r = y.r ∧ x.w = y.w ∧ (x.i = y.i ∨ x.w = 0) ∧
    (x.j = y.j ∨ x.r = 0 ∨ x.w = 1)

def point (x : Coord R) : Pt R :=
  let p := forward x.r x.w
  (side x.i p.1,side x.j p.2)
def diamond (z : Pt R) := mag z.1 + 2*mag z.2 ≤ 2
def unsigned (z : Pt R) : Pt R := (mag z.1,mag z.2)

private theorem abs_side (s : Bool) {z : R} (a : 0 ≤ z) : mag (side s z) = z := by
  by_cases e : z = 0
  · subst z; cases s <;> simp only [mag,side] <;> grind
  have p : 0 < z := by grind
  have n : ¬ 0 ≤ -z := by grind
  cases s <;> simp only [mag,side] <;> grind

theorem image {x : Coord R} (a : Good x) : unsigned (point x) = forward x.r x.w ∧
    diamond (point x) := by
  obtain ⟨⟨u,v,w⟩,_⟩ := sector a.1 a.2
  have e : unsigned (point x) = forward x.r x.w :=
    Prod.ext (abs_side _ u) (abs_side _ v)
  exact ⟨e,by
    change (unsigned (point x)).1 + 2*(unsigned (point x)).2 ≤ 2
    rw [e]; exact w⟩

omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
private theorem restore (x : R) : side (decide (x ≤ 0)) (mag x) = x := by
  simp only [side,mag,decide_eq_true_eq]
  grind

theorem onto (z : Pt R) (a : diamond z) : ∃ x : Coord R, Good x ∧ point x = z := by
  have e : Region (unsigned z) := by
    refine ⟨?_,?_,a⟩ <;> simp only [unsigned,mag] <;> grind
  obtain ⟨h,p⟩ := sector_back _ e
  let k := back (unsigned z).1 (unsigned z).2
  refine ⟨⟨k.1,k.2,decide (z.1 ≤ 0),decide (z.2 ≤ 0)⟩,h,?_⟩
  simp only [point,k,p]
  exact Prod.ext (restore z.1) (restore z.2)

omit [DecidableLE R] in
private theorem same_sign (i j : Bool) {z : R} (a : 0 ≤ z) :
    side i z = side j z ↔ i = j ∨ z = 0 := by
  cases i <;> cases j <;> simp only [side] <;> grind

/-- Precisely the sector boundaries and the fold are identified. -/
theorem seams {x y : Coord R} (a : Good x) (b : Good y) :
    point x = point y ↔ Same x y := by
  obtain ⟨⟨u,v,_⟩,m,f,g⟩ := sector a.1 a.2
  have t := (sector b.1 b.2).2.1
  have p (e : x.r = y.r) (d : x.w = y.w) : point x = point y ↔ Same x y := by
    simp only [Same,point,← e,← d,Prod.mk.injEq,same_sign _ _ u,same_sign _ _ v,f,g,
      true_and]
  constructor
  · intro j
    have r := congrArg unsigned j
    rw [(image a).1,(image b).1] at r
    rw [r,t,Prod.mk.injEq] at m
    exact (p m.1.symm m.2.symm).mp j
  · intro j
    exact (p j.1 j.2.1).mpr j

def half (x : Coord R) : Coord R := ⟨x.r,x.w,!x.i,!x.j⟩
def twiceAngle (x : Coord R) := side x.j (1-side x.i x.w)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem turn_angle (x : Coord R) :
    twiceAngle (half x) = twiceAngle x + (if x.j then 2 else -2) := by
  obtain ⟨r,w,i,j⟩ := x
  cases i <;> cases j <;> simp only [half,twiceAngle,side] <;> grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem turn (x : Coord R) : point (half x) = neg (point x) := by
  obtain ⟨r,w,i,j⟩ := x
  cases i <;> cases j <;> simp only [half,point,neg,side,Prod.mk.injEq] <;> grind

theorem marked (i j : Bool) :
    point (Coord.mk (0:R) 1 i j) = (side i 1,0) := by
  cases j <;> simp only [point,forward,clip,side,Prod.mk.injEq] <;> grind

/-- In a closed fundamental interval the ends -2,2 are identified.
At r=0 we also reflect the angle. -/
def Fold (r a b : R) :=
  a = b ∨ (a = -2 ∧ b = 2) ∨ (a = 2 ∧ b = -2) ∨ (r = 0 ∧ a = -b)

omit [DecidableLE R] in
theorem angles {r a : R} (e : interval r) (l : -2 ≤ a) (u : a ≤ 2) :
    ∃ x : Coord R, Good x ∧ x.r = r ∧ twiceAngle x = a := by
  by_cases b : 0 ≤ a
  · by_cases s : a ≤ 1
    · exact ⟨⟨r,1-a,false,false⟩,⟨e,by unfold interval; dsimp; grind⟩,rfl,
        by simp only [twiceAngle,side]; grind⟩
    · exact ⟨⟨r,a-1,true,false⟩,⟨e,by unfold interval; dsimp; grind⟩,rfl,
        by simp only [twiceAngle,side]; grind⟩
  by_cases s : -1 ≤ a
  · exact ⟨⟨r,1+a,false,true⟩,⟨e,by unfold interval; dsimp; grind⟩,rfl,
      by simp only [twiceAngle,side]; grind⟩
  exact ⟨⟨r,-a-1,true,true⟩,⟨e,by unfold interval; dsimp; grind⟩,rfl,
    by simp only [twiceAngle,side]; grind⟩

theorem folded {x y : Coord R} (a : Good x) (b : Good y) :
    point x = point y ↔ x.r = y.r ∧ Fold x.r (twiceAngle x) (twiceAngle y) := by
  rw [seams a b]
  obtain ⟨u,v,i,j⟩ := x
  obtain ⟨p,q,k,l⟩ := y
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp only [Good,interval,Same,Fold,twiceAngle,side,ite_true,ite_false,Bool.false_eq_true] at * <;>
    grind

/-- The subdisk on which the motion is a rigid half turn. -/
theorem inner {x : Coord R} (h : Good x) :
    2*x.r ≤ 1 ↔ 2*mag (point x).2 ≤ 1 ∧
      2*mag (point x).1 + 4*mag (point x).2 ≤ 3 := by
  change _ ↔ 2*(unsigned (point x)).2 ≤ 1 ∧
    2*(unsigned (point x)).1 + 4*(unsigned (point x)).2 ≤ 3
  rw [(image h).1]
  simp only [forward,clip]
  grind

/-- At time one, in the coordinates of the supported disk, the
actual generator acts by central inversion on the inner polygon.
The angle representative may change by a period of two. -/
theorem core (F : Periods R) {u v r : R} (i : interval u) (hr : 2*r = 3*(1-u))
    (j : 2 ≤ 3*u) (l : -1 ≤ v) (m : v ≤ 1) :
    ∃ (x : Coord R) (k : Int), Good x ∧ x.r = r ∧ twiceAngle x = 2*v ∧
      twiceAngle (half x) = 2*(v+1+2*(k:R)) ∧
      twist F false 1 (proj (u,v)) = proj (u,v+1+2*(k:R)) ∧
      point (half x) = neg (point x) := by
  have c : interval r := by unfold interval at *; grind
  obtain ⟨x,p,e,t⟩ := angles (a := 2*v) c (by grind) (by grind)
  let k : Int := if x.j then 0 else -1
  refine ⟨x,k,p,e,t,?_,?_,turn x⟩
  · rw [turn_angle,t]
    unfold k
    split <;> grind
  · rw [descend F false 1 (u,v) i,(supported (u,v)).2.1 j]
    exact Quot.sound ⟨⟨0,-k⟩,Or.inl (by simp only [period,Prod.mk.injEq]; grind)⟩

end Jones.Arborescent.Pillow.Disk
