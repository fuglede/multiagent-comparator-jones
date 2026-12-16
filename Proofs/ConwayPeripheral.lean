import Proofs.ConwayMarking

/-!
# Boundary homology of a determinant-one cut

Work in the meridian coordinates of the horizontal and vertical rational
boxes. Inclusion in an integral homology solid torus is an integer row.
Recover that row from only three filling orders, without assuming the
longitude or its sign. A zero order denotes infinite first homology.
-/
namespace Jones.Arborescent.Boundary
open Lean.Grind

def det (x y : V) := x.q*y.p-x.p*y.q
def dot (i z : V) := i.q*z.q+i.p*z.p
def vec (x y : V) (a b : Int) : V := ⟨a*x.q+b*y.q,a*x.p+b*y.p⟩
def H : V := ⟨1,0⟩
def I : V := ⟨0,1⟩
def D : V := ⟨1,1⟩

/-- The order data for the horizontal, vertical and unit diagonal slopes
in the chart of the exterior. The rational partners are their reflections.
Use squares so no orientation of the target generator is presupposed. -/
structure Orders (i x : V) : Prop where
  horizontal : dot i H ^ 2 = x.pair H.dual ^ 2
  vertical : dot i I ^ 2 = x.pair I.dual ^ 2
  diagonal : dot i D ^ 2 = x.pair D.dual ^ 2

private theorem signs {a b : Int} (e : a^2 = b^2) : a = b ∨ a = -b := by
  have t : (a-b)*(a+b) = 0 := by grind
  have := Int.mul_eq_zero.mp t
  omega

theorem recover {i x : V} (h : Orders i x) :
    (i.q = x.p ∧ i.p = -x.q) ∨ (i.q = -x.p ∧ i.p = x.q) := by
  obtain ⟨a,b,c⟩ := h
  simp [dot,H,I,D,V.pair,V.dual] at a b c
  have := signs a
  have := signs b
  have := signs c
  omega

theorem all_orders {i x : V} (h : Orders i x) (z : V) :
    (dot i z)^2 = (det z x)^2 := by
  rcases recover h with ⟨p,q⟩|⟨p,q⟩ <;> simp only [dot,det,p,q] <;> grind

theorem coordinates {m x : V} (e : det m x = 1) (z : V) :
    vec m x (det z x) (det m z) = z := by
  unfold det at e
  apply V.eq <;> simp only [vec,det] <;> grind

/-- The kernel is precisely the span of x. The companion rational
cap m freely generates the solid torus homology after inclusion. -/
structure Peripheral (i m x : V) : Prop where
  basis : det m x = 1
  meridian : V.UnitVal (dot i m)
  longitude : ∀ z, dot i z = 0 ↔ ∃ n : Int, z = x.sign n

theorem peripheral {i m x : V} (h : Orders i x) (e : det m x = 1) :
    Peripheral i m x := by
  have a := all_orders h m
  rw [e] at a
  refine ⟨e,signs a,fun z => ?_⟩
  have b := all_orders h z
  constructor
  · intro hz
    rw [hz] at b
    have d : det z x = 0 := by have := signs b; omega
    refine ⟨det m z,?_⟩
    have c := coordinates e z
    simpa [d,vec,V.sign] using c.symm
  · rintro ⟨n,rfl⟩
    have d : det (x.sign n) x = 0 := by simp only [det,V.sign]; grind
    rw [d] at b
    have := signs b
    omega

/-- From the y chart to the x chart, apply g then reflect for the
numerator pairing. The reverse chart uses the bracket adjoint. -/
def glue (g : M) (y : V) := (g.act y).dual

theorem inverse (g : M) (e : g.det = 1) (z : V) :
    glue g (glue g.adj z) = z ∧ glue g.adj (glue g z) = z := by
  unfold M.det at e
  constructor <;> apply V.eq <;> simp only [glue,V.dual,M.act,M.adj] <;> grind

/-- A standard splice as an equality on the entire homology lattice,
in the actual meridian-longitude bases. Choose column signs so the
original pairing is +1. -/
theorem splice (g : M) (x y i j : V) (e : g.det = 1) (hx : Orders i x) (hy : Orders j y)
    (pair : x.pair (g.act y) = 1) :
    Peripheral i (glue g y) x ∧ Peripheral j (glue g.adj x) y ∧
    ∀ a b : Int, glue g (vec (glue g.adj x) y a b) = vec (glue g y) x b a := by
  have a : det (glue g y) x = 1 := by
    simp only [glue,det,V.dual,V.pair] at *; grind
  have b : det (glue g.adj x) y = 1 := by
    simp only [glue,det,V.dual,M.act,M.adj,V.pair] at *; grind
  refine ⟨peripheral hx a,peripheral hy b,fun r s => ?_⟩
  have u := (inverse g e x).1
  have p := congrArg V.q u
  have q := congrArg V.p u
  apply V.eq <;> simp only [vec,glue,V.dual,M.act] at * <;> grind

theorem vertical_line (i : V) (h : Orders i H) :
    Peripheral i I.dual H ∧
    ∀ n : Int, (V.mk n 1).dual = vec I.dual H 1 n ∧
      dot i (V.mk n 1).dual = dot i I.dual := by
  have p : Peripheral i I.dual H := peripheral h (by decide)
  have f := (p.longitude H).mpr ⟨1,by decide⟩
  simp [dot,H] at f
  refine ⟨p,fun n => ⟨?_,?_⟩⟩
  · apply V.eq <;> simp [vec,I,H,V.dual]
  · simp [dot,I,V.dual,f]

end Jones.Arborescent.Boundary
