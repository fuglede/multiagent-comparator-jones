import Proofs.ConwayPeripheral

/-!
# The integral presentation of a two-slot filling of pants times a circle

Generators are the section curves d₁, d₂ and a common regular fibre f.
On the remaining boundary d₃ = -d₁-d₂. Killing the first two filling
slopes gives an explicit quotient, with no freeness assumption. The
existence of a third slope with unit bracket pairing suffices for the
two-slot exterior to have infinite cyclic homology. We also compute
the relation for any further filling, including one of order zero.
-/
namespace Jones.Arborescent.Pants
open Lean.Grind Boundary

structure Cycle where
  x : Int
  y : Int
  h : Int

def sub (u v : Cycle) : Cycle := ⟨u.x-v.x,u.y-v.y,u.h-v.h⟩
def multiple (u : Cycle) (t : Int) : Cycle := ⟨u.x*t,u.y*t,u.h*t⟩
def third (z : V) : Cycle := ⟨-z.q,-z.q,z.p⟩

/-- Linear combination of the three meridian relations. -/
def rel (a b c : V) (r s t : Int) : Cycle :=
  ⟨a.q*r-c.q*t, b.q*s-c.q*t, a.p*r+b.p*s+c.p*t⟩

def row (a b : V) (z : Cycle) : Int :=
  -a.p*b.q*z.x-a.q*b.p*z.y+a.q*b.q*z.h

theorem boundary (a b z : V) :
    row a b (third z) = (a.sum b).pair z := by
  simp only [row,third,V.sum,V.pair]; grind

theorem relations (a b c : V) (r s t : Int) :
    row a b (rel a b c r s t) = (a.sum b).pair c * t := by
  simp only [row,rel,V.sum,V.pair]; grind

/-- Three rows of the adjugate. No division by a denominator. -/
def first (b c : V) (z : Cycle) :=
  (b.q*c.p+b.p*c.q)*z.x-b.p*c.q*z.y+b.q*c.q*z.h
def second (a c : V) (z : Cycle) :=
  -a.p*c.q*z.x+(a.q*c.p+a.p*c.q)*z.y+a.q*c.q*z.h

theorem adjugate (a b c : V) (z : Cycle) :
    rel a b c (first b c z) (second a c z) (row a b z) =
      multiple z ((a.sum b).pair c) := by
  simp only [rel,first,second,row,multiple,V.sum,V.pair,Cycle.mk.injEq]
  grind

def Same (a b : V) (u v : Cycle) : Prop :=
  ∃ r s, sub u v = rel a b H r s 0

def Filled (a b d : V) (u v : Cycle) : Prop :=
  ∃ r s t, sub u v = rel a b d r s t

theorem kernel {a b c : V} (h : V.UnitVal ((a.sum b).pair c)) (u v : Cycle) :
    Same a b u v ↔ row a b u = row a b v := by
  have e : row a b (sub u v) = row a b u - row a b v := by
    simp only [sub,row]; grind
  constructor
  · rintro ⟨r,s,k⟩
    rw [k,relations] at e
    omega
  · intro j
    have y : row a b (sub u v) = 0 := by omega
    have x := adjugate a b c (sub u v)
    rw [y] at x
    rcases h with p | p <;> rw [p] at x
    · exact ⟨first b c (sub u v), second a c (sub u v), by
        simpa [multiple,rel,sub] using x.symm⟩
    · refine ⟨-first b c (sub u v), -second a c (sub u v), ?_⟩
      simp only [rel,multiple,Cycle.mk.injEq] at x
      simp only [rel,sub,Cycle.mk.injEq] at *
      grind

def Homology (a b : V) := Quot (Same a b)

variable {a b c : V}

def encode (h : V.UnitVal ((a.sum b).pair c)) : Homology a b → Int :=
  Quot.lift (row a b) (fun u v => (kernel h u v).mp)
def decode (a b c : V) (t : Int) : Homology a b :=
  Quot.mk _ (multiple (third c) ((a.sum b).pair c*t))

theorem cyclic (h : V.UnitVal ((a.sum b).pair c)) :
    (∀ n, encode h (decode a b c n) = n) ∧
    (∀ z : Homology a b, decode a b c (encode h z) = z) := by
  have r (n : Int) : row a b (multiple (third c) ((a.sum b).pair c*n)) = n := by
    have p (z : Cycle) (d : Int) : row a b (multiple z d) = row a b z * d := by
      simp only [multiple,row]; grind
    rw [p,boundary]
    rcases h with u|u <;> rw [u] <;> grind
  refine ⟨r, fun z => ?_⟩
  induction z using Quot.inductionOn with
  | _ y => exact Quot.sound ((kernel h _ _).mpr (r (row a b y)))

theorem cap (h : V.UnitVal ((a.sum b).pair c)) (d : V) (u v : Cycle) :
    Filled a b d u v ↔ (a.sum b).pair d ∣ row a b u - row a b v := by
  have e : row a b (sub u v) = row a b u - row a b v := by
    simp only [sub,row]; grind
  constructor
  · rintro ⟨r,s,t,k⟩
    rw [← e,k,relations]
    exact ⟨t,rfl⟩
  · rintro ⟨t,p⟩
    have x : row a b (sub u v) = row a b (rel a b d 0 0 t) := by
      rw [e,p,relations]
    obtain ⟨r,s,k⟩ := (kernel h _ _).mpr x
    refine ⟨r,s,t,?_⟩
    simp only [sub,rel,Cycle.mk.injEq] at k ⊢
    grind

theorem trivial (h : V.UnitVal ((a.sum b).pair c)) (u v : Cycle) :
    Filled a b c u v := by
  apply (cap h c u v).mpr
  rcases h with p|p <;> simp [p]

/-- Outgoing boundary coordinates before the reflection of the cap.
The total fibre is the vertical coordinate. -/
def inclusion (a b : V) : V := ⟨(a.sum b).p,-(a.sum b).q⟩

theorem exterior (h : V.UnitVal ((a.sum b).pair c)) :
    Orders (inclusion a b) (a.sum b) ∧
    (∀ z : V, encode h (Quot.mk _ (third z.dual)) = dot (inclusion a b) z) ∧
    Peripheral (inclusion a b) (c.dual.sign ((a.sum b).pair c)) (a.sum b) := by
  have o : Orders (inclusion a b) (a.sum b) := by
    constructor <;> simp only [inclusion,H,I,D,dot,V.pair,V.dual] <;> grind
  refine ⟨o,fun z => ?_,peripheral o ?_⟩
  · change row a b (third z.dual) = _
    rw [boundary]
    simp only [dot,inclusion,V.pair,V.dual]
    grind
  · have u : (a.sum b).pair c * (a.sum b).pair c = 1 := by
      rcases h with p|p <;> rw [p] <;> decide
    rw [← u]
    simp only [det,V.pair,V.sign,V.dual]
    grind

theorem winding (z : V) : det z I = z.q ∧ det z.dual I = z.q := by
  simp [det,V.dual,I]

/-- No homology probe data is needed on either side in this case.
The signed pairing alone gives the interchange of peripheral bases. -/
theorem join (g : M) (hg : g.det = 1) (a b d e : V)
    (pair : (a.sum b).pair (g.act (d.sum e)) = 1) :
    let x := a.sum b
    let y := d.sum e
    Peripheral (inclusion a b) (glue g y) x ∧
    Peripheral (inclusion d e) (glue g.adj x) y ∧
    ∀ r s : Int, glue g (vec (glue g.adj x) y r s) = vec (glue g y) x s r := by
  have p : (d.sum e).pair (g.adj.act (a.sum b)) = 1 := by
    rw [← pair]
    simp only [V.pair,M.act,M.adj]
    grind
  exact splice g _ _ _ _ hg (exterior (Or.inl pair)).1 (exterior (Or.inl p)).1 pair

end Jones.Arborescent.Pants
