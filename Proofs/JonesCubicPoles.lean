import Init.Grind

/-!
# Three places at infinity on the cubic x+y+z=1, xyz=r

See notes/jones-periodic-gap.md. The residue field, the construction
of the three places, and spanning by the normal forms are inputs.
The argument below proves that x-a and y-b have no common nonunit
factor for nonzero scalars a and b. In the application the generic
affine coordinate ring is factorial, so a rational point would
produce just such a factor.
-/

namespace Jones.CubicPoles
open Lean.Grind

variable {R : Type} [CommRing R]

def Invertible (f : R) : Prop := ∃ g, f*g = 1

/-- Pole order at most n, allowing zero and negative orders. -/
structure Place (R : Type) [CommRing R] where
  le : R → Int → Prop
  zero : ∀ n, le 0 n
  mono : ∀ {f n m}, le f n → n ≤ m → le f m
  add : ∀ {f g n}, le f n → le g n → le (f+g) n
  sub : ∀ {f g n}, le f n → le g n → le (f-g) n
  mul : ∀ {f g n m}, le f n → le g m → le (f*g) (n+m)
  sharp : ∀ {f g n m}, le f n → ¬le f (n-1) → le g m → ¬le g (m-1) →
    ¬le (f*g) (n+m-1)
  finite : ∀ f, f ≠ 0 → ∃ n, le f n ∧ ¬le f (n-1)

def At (P : Place R) (f : R) (n : Int) := P.le f n ∧ ¬P.le f (n-1)

theorem At.unique {P : Place R} {f : R} {n m : Int}
    (h : At P f n) (k : At P f m) : n = m := by
  rcases Int.lt_trichotomy n m with a|a|a
  · exact False.elim (k.2 (P.mono h.1 (by omega)))
  · exact a
  · exact False.elim (h.2 (P.mono k.1 (by omega)))

theorem At.times {P : Place R} {f g : R} {n m : Int}
    (h : At P f n) (k : At P g m) : At P (f*g) (n+m) :=
  ⟨P.mul h.1 k.1, P.sharp h.1 h.2 k.1 k.2⟩

theorem At.power {P : Place R} {f : R} {n : Int}
    (h : At P f n) (k : Nat) : At P (f^(k+1)) (n*(k+1)) := by
  induction k with
  | zero => simpa [Semiring.pow_one] using h
  | succ k ih =>
    rw [Semiring.pow_succ]
    have eq : n*((↑(k+1) : Int)+1) = n*((k : Int)+1)+n := by grind
    rw [eq]
    exact ih.times h

/-- Coordinates are ordered so that x is small at this place. -/
structure Branch (K : R → Prop) (x y z : R) where
  P : Place R
  small : At P x (-2)
  first : At P y 1
  second : At P z 1
  scalar : ∀ {a}, K a → a ≠ 0 → At P a 0

variable {K : R → Prop} {x y z : R}

/-- Each new degree adds three terms, one for each direction at infinity. -/
inductive Layer (K : R → Prop) (x y z : R) : Nat → R → Prop where
  | linear {a b c} : K a → K b → K c →
      Layer K x y z 0 (a*x + b*y + c*z)
  | step {n f a b c} : Layer K x y z n f → K a → K b → K c →
      Layer K x y z (n+1)
        (f + a*y^(n+1)*z + b*z^(n+1)*x + c*x^(n+1)*y)

theorem Layer.rotate {n f} (h : Layer K x y z n f) : Layer K y z x n f := by
  induction h with
  | @linear a b c ha hb hc =>
    rw [show a*x+b*y+c*z = b*y+c*z+a*x by grind only]
    exact .linear hb hc ha
  | @step n f a b c _ ha hb hc ih =>
    rw [show f+a*y^(n+1)*z+b*z^(n+1)*x+c*x^(n+1)*y =
          f+b*z^(n+1)*x+c*x^(n+1)*y+a*y^(n+1)*z by grind only]
    exact .step ih hb hc ha

namespace Branch
variable (B : Branch K x y z)

theorem low {a} (h : K a) : B.P.le a 0 := by
  by_cases e : a = 0
  · rw [e]; exact B.P.zero _
  · exact (B.scalar h e).1

theorem terms {n : Nat} {b c} (hb : K b) (hc : K c) :
    B.P.le (b*z^(n+1)*x) (n+1) ∧ B.P.le (c*x^(n+1)*y) (n+1) := by
  constructor
  · exact B.P.mono (B.P.mul (B.P.mul (B.low hb) (B.second.power n).1) B.small.1)
      (by omega)
  · exact B.P.mono (B.P.mul (B.P.mul (B.low hc) (B.small.power n).1) B.first.1)
      (by omega)

theorem bound {n f} (h : Layer K x y z n f) : B.P.le f (n+1) := by
  induction h with
  | linear ha hb hc =>
    exact B.P.add (B.P.add (B.P.mono (B.P.mul (B.low ha) B.small.1) (by omega))
      (B.P.mono (B.P.mul (B.low hb) B.first.1) (by omega)))
      (B.P.mono (B.P.mul (B.low hc) B.second.1) (by omega))
  | @step n f a b c _ ha hb hc ih =>
    have ⟨t,u⟩ := B.terms (n := n) hb hc
    exact B.P.add (B.P.add (B.P.add (B.P.mono ih (by omega))
      (B.P.mono (B.P.mul (B.P.mul (B.low ha) (B.first.power n).1) B.second.1)
        (by omega))) (B.P.mono t (by omega))) (B.P.mono u (by omega))

theorem vanish {n f a b c} (h : Layer K x y z n f) (ha : K a) (hb : K b) (hc : K c)
    (lowF : B.P.le (f+a*y^(n+1)*z+b*z^(n+1)*x+c*x^(n+1)*y) 1) : a = 0 := by
  have ⟨t,u⟩ := B.terms (n := n) hb hc
  have tmp := B.P.sub (B.P.sub (B.P.sub (B.P.mono lowF (show 1 ≤ (n:Int)+1 by omega)) u)
    t) (B.bound h)
  rw [show f+a*y^(n+1)*z+b*z^(n+1)*x+c*x^(n+1)*y-c*x^(n+1)*y-b*z^(n+1)*x-f =
    a*y^(n+1)*z by grind only] at tmp
  apply Classical.byContradiction
  intro ne
  exact (((B.scalar ha ne).times (B.first.power n)).times B.second).2
    (B.P.mono tmp (by omega))

theorem equal {a b c} (sum : x+y+z=1) (diff : ∀ {u v}, K u → K v → K (u-v))
    (ha : K a) (hb : K b) (hc : K c) (lowF : B.P.le (a*x+b*y+c*z) 0) : b = c := by
  have tmp := B.P.sub (B.P.sub lowF (B.low hc))
    (B.P.mono (B.P.mul (B.low (diff ha hc)) B.small.1) (show 0 + (-2:Int) ≤ 0 by omega))
  rw [show a*x+b*y+c*z-c-(a-c)*x = (b-c)*y by grind only] at tmp
  apply Classical.byContradiction
  intro ne
  have nz : b-c ≠ 0 := by grind only
  exact ((B.scalar (diff hb hc) nz).times B.first).2 tmp

end Branch

structure Triangle (R : Type) [CommRing R] where
  K : R → Prop
  x : R
  y : R
  z : R
  sum : x+y+z=1
  diff : ∀ {u v}, K u → K v → K (u-v)
  units : ∀ {a}, K a → a ≠ 0 → Invertible a
  span : ∀ f, ∃ n, Layer K x y z n f
  X : Branch K x y z
  Y : Branch K y z x
  Z : Branch K z x y

def Small (a b c : Int) : Prop :=
  a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ ((a ≤ 0 ∧ b ≤ 0) ∨ (b ≤ 0 ∧ c ≤ 0) ∨ (c ≤ 0 ∧ a ≤ 0))

/-- Shift the pole orders by powers of the three coordinate functions.
Adding a common integer to the powers has no effect, so all powers
can be chosen positive. -/
theorem balance (a b c : Int) (s : a+b+c ≤ 1) :
    ∃ i j k : Nat, Small (a-2*(i+1)+(j+1)+(k+1))
      (b+(i+1)-2*(j+1)+(k+1)) (c+(i+1)+(j+1)-2*(k+1)) := by
  let m := max 0 (max (-(a/3)) (max (-(b/3)) (-(c/3))))
  let i := (a/3+m).toNat
  let j := (b/3+m).toNat
  let k := (c/3+m).toNat
  have hi : (i : Int) = a/3+m := by unfold i m; omega
  have hj : (j : Int) = b/3+m := by unfold j m; omega
  have hk : (k : Int) = c/3+m := by unfold k m; omega
  by_cases ab : a%3=2 ∧ b%3=2 ∧ c%3=0
  · refine ⟨i+1,j+1,k,?_⟩
    unfold Small; omega
  by_cases bc : b%3=2 ∧ c%3=2 ∧ a%3=0
  · refine ⟨i,j+1,k+1,?_⟩
    unfold Small; omega
  by_cases ca : c%3=2 ∧ a%3=2 ∧ b%3=0
  · refine ⟨i+1,j,k+1,?_⟩
    unfold Small; omega
  refine ⟨i,j,k,?_⟩
  unfold Small; omega

namespace Triangle

variable (T : Triangle R)

structure Orders (f : R) (a b c : Int) : Prop where
  left : At T.X.P f a
  mid : At T.Y.P f b
  right : At T.Z.P f c

theorem affine {n f} (layer : Layer T.K T.x T.y T.z n f)
    (hx : T.X.P.le f 1) (hy : T.Y.P.le f 1) (hz : T.Z.P.le f 1) :
    Layer T.K T.x T.y T.z 0 f := by
  induction layer with
  | linear ha hb hc => exact .linear ha hb hc
  | @step n f a b c layer ha hb hc ih =>
    have zero := T.X.vanish layer ha hb hc hx
    rw [show f+a*T.y^(n+1)*T.z+b*T.z^(n+1)*T.x+c*T.x^(n+1)*T.y =
      f+b*T.z^(n+1)*T.x+c*T.x^(n+1)*T.y+a*T.y^(n+1)*T.z by grind only] at hy
    rw [show f+a*T.y^(n+1)*T.z+b*T.z^(n+1)*T.x+c*T.x^(n+1)*T.y =
      f+c*T.x^(n+1)*T.y+a*T.y^(n+1)*T.z+b*T.z^(n+1)*T.x by grind only] at hz
    have zero' := T.Y.vanish layer.rotate hb hc ha hy
    have zero'' := T.Z.vanish layer.rotate.rotate hc ha hb hz
    simp only [zero,zero',zero'',Semiring.zero_mul,Semiring.add_zero] at hx hy hz ⊢
    exact ih hx hy hz

theorem constant {f a b c} (ord : T.Orders f a b c) (small : Small a b c) :
    T.K f := by
  obtain ⟨n,l⟩ := T.span f
  obtain ⟨sa,sb,sc,e⟩ := small
  have lf := T.affine l (T.X.P.mono ord.left.1 sa) (T.Y.P.mono ord.mid.1 sb)
    (T.Z.P.mono ord.right.1 sc)
  cases lf with
  | @linear u v w hu hv hw =>
    have ex : a ≤ 0 → v = w := fun h =>
      T.X.equal T.sum T.diff hu hv hw (T.X.P.mono ord.left.1 h)
    have ey : b ≤ 0 → w = u := by
      intro h
      apply T.Y.equal (a := v) (by have := T.sum; grind only) T.diff hv hw hu
      rw [show v*T.y+w*T.z+u*T.x = u*T.x+v*T.y+w*T.z by grind only]
      exact T.Y.P.mono ord.mid.1 h
    have ez : c ≤ 0 → u = v := by
      intro h
      apply T.Z.equal (a := w) (by have := T.sum; grind only) T.diff hw hu hv
      rw [show w*T.z+u*T.x+v*T.y = u*T.x+v*T.y+w*T.z by grind only]
      exact T.Z.P.mono ord.right.1 h
    have eq : u = v ∧ v = w := by grind
    rw [show u*T.x+v*T.y+w*T.z = u by have := T.sum; grind only]
    exact hu

theorem Orders.times {T : Triangle R} {f g a b c i j k}
    (h : T.Orders f a b c) (l : T.Orders g i j k) : T.Orders (f*g) (a+i) (b+j) (c+k) :=
  ⟨h.left.times l.left, h.mid.times l.mid, h.right.times l.right⟩

theorem exists_orders {f} (nonzero : f ≠ 0) : ∃ a b c, T.Orders f a b c := by
  obtain ⟨a,ha⟩ := T.X.P.finite f nonzero
  obtain ⟨b,hb⟩ := T.Y.P.finite f nonzero
  obtain ⟨c,hc⟩ := T.Z.P.finite f nonzero
  exact ⟨a,b,c,ha,hb,hc⟩

theorem short {f a b c} (ord : T.Orders f a b c) (sum : a+b+c ≤ 1) :
    Invertible f ∧ (a-b)%3=0 := by
  obtain ⟨i,j,k,small⟩ := balance a b c sum
  have ox : T.Orders (T.x^(i+1)) (-2*(i+1)) (1*(i+1)) (1*(i+1)) :=
    ⟨T.X.small.power i, T.Y.second.power i, T.Z.first.power i⟩
  have oy : T.Orders (T.y^(j+1)) (1*(j+1)) (-2*(j+1)) (1*(j+1)) :=
    ⟨T.X.first.power j, T.Y.small.power j, T.Z.second.power j⟩
  have oz : T.Orders (T.z^(k+1)) (1*(k+1)) (1*(k+1)) (-2*(k+1)) :=
    ⟨T.X.second.power k, T.Y.first.power k, T.Z.small.power k⟩
  have p := ((ord.times ox).times oy).times oz
  have scalar := T.constant p (by unfold Small at *; omega)
  have nz : f*T.x^(i+1)*T.y^(j+1)*T.z^(k+1) ≠ 0 := by
    intro e
    have tmp := p.left.2
    rw [e] at tmp
    exact tmp (T.X.P.zero _)
  have l := p.left.unique (T.X.scalar scalar nz)
  have m := p.mid.unique (T.Y.scalar scalar nz)
  obtain ⟨g,eq⟩ := T.units scalar nz
  refine ⟨⟨T.x^(i+1)*T.y^(j+1)*T.z^(k+1)*g,?_⟩,by omega⟩
  grind only

theorem difference {P : Place R} {f g : R} {a b : Int}
    (h : At P f a) (k : At P g b) (ne : a ≠ b) : At P (f-g) (max a b) := by
  refine ⟨P.sub (P.mono h.1 (by omega)) (P.mono k.1 (by omega)), ?_⟩
  intro small
  by_cases hi : b < a
  · have s := P.add small (P.mono k.1 (show b ≤ max a b - 1 by omega))
    rw [show f-g+g=g+(f-g) by grind only, show g+(f-g)=f by grind only] at s
    exact h.2 (P.mono s (by omega))
  · have s := P.sub (P.mono h.1 (show a ≤ max a b - 1 by omega)) small
    rw [show f-(f-g)=g by grind only] at s
    exact k.2 (P.mono s (by omega))

theorem common {f g h : R} (a : T.Orders (f*g) 0 1 1)
    (b : T.Orders (f*h) 1 0 1) : Invertible f := by
  have nz₁ : f*g ≠ 0 := by
    intro e
    have := a.left.2
    rw [e] at this
    exact this (T.X.P.zero _)
  have nz₂ : f*h ≠ 0 := by
    intro e
    have := b.left.2
    rw [e] at this
    exact this (T.X.P.zero _)
  obtain ⟨u,v,w,p⟩ := T.exists_orders (f := f) (by grind only)
  obtain ⟨i,j,k,q⟩ := T.exists_orders (f := g) (by grind only)
  obtain ⟨l,m,n,r⟩ := T.exists_orders (f := h) (by grind only)
  by_cases low : u+v+w ≤ 1
  · exact (T.short p low).1
  have e := p.times q
  have e1 := e.left.unique a.left
  have e2 := e.mid.unique a.mid
  have e3 := e.right.unique a.right
  have d := p.times r
  have d1 := d.left.unique b.left
  have d2 := d.mid.unique b.mid
  have d3 := d.right.unique b.right
  have eq := (T.short q (by omega)).2
  have dr := (T.short r (by omega)).2
  omega

/-- In a factorial model of the affine cubic, a rational point
with both coordinates nonzero would give a common nonunit. -/
theorem no_common_nonunit {a b f g h : R}
    (ha : T.K a) (hb : T.K b) (na : a ≠ 0) (nb : b ≠ 0)
    (xval : f*g = T.x-a) (yval : f*h = T.y-b) : Invertible f := by
  apply T.common (g := g) (h := h)
  · rw [xval]
    exact ⟨difference T.X.small (T.X.scalar ha na) (by decide),
           difference T.Y.second (T.Y.scalar ha na) (by decide),
           difference T.Z.first (T.Z.scalar ha na) (by decide)⟩
  · rw [yval]
    exact ⟨difference T.X.first (T.X.scalar hb nb) (by decide),
           difference T.Y.small (T.Y.scalar hb nb) (by decide),
           difference T.Z.second (T.Z.scalar hb nb) (by decide)⟩

end Triangle
end Jones.CubicPoles
