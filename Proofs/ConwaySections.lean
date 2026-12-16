import Proofs.ConwayCollar
import Proofs.ConwayPants

/-!
# Changing sections, with explicit collars

Equal denominators and equal signed unit determinants determine a
single orbit under balanced twists. This holds even with a zero
denominator. Applications include the signed exceptional family,
the extremal pretzel and both trefoil caps at level one.
-/
namespace Jones.Arborescent.Sections
open Lean.Grind Pillow

def degree (a b c : V) := a.pair (b.sum c)
def slide (a b c x y z : V) :=
  degree a b c * (x.p*(b.sum c).p-a.p*(y.sum z).p)

def Equivalent (a b c x y z : V) : Prop :=
  ∃ l m n : Collar, Cycle l m n ∧ a.shift l.n = x ∧ b.shift m.n = y ∧ c.shift n.n = z

theorem single (a b c x y z : V) (i : a.q = x.q) (j : b.q = y.q) (k : c.q = z.q)
    (h : V.UnitVal (degree a b c)) (d : degree a b c = degree x y z) :
    a.shift (slide a b c x y z) = x := by
  have t : x.p*degree a b c - a.p*degree x y z =
      x.q*(x.p*(b.sum c).p-a.p*(y.sum z).p) := by
    simp only [degree,V.pair,V.sum,i,j,k]; grind
  rw [← d] at t
  apply V.eq
  · exact i
  · simp only [V.shift,slide,i]
    rcases h with p|p <;> rw [p] at t ⊢ <;> grind

theorem rotate (a b c : V) : degree b c a = degree a b c := by
  simp only [degree,V.sum,V.pair]; grind

theorem change (a b c x y z : V) (i : a.q = x.q) (j : b.q = y.q) (k : c.q = z.q)
    (h : V.UnitVal (degree a b c)) (d : degree a b c = degree x y z) :
    Equivalent a b c x y z := by
  have e : slide a b c x y z + slide b c a y z x + slide c a b z x y = 0 := by
    simp only [slide,rotate a b c,rotate b c a,V.sum,i,j,k]
    grind
  obtain ⟨l,m,n,t,f,g,r⟩ := balanced _ _ _ e
  refine ⟨l,m,n,t,?_⟩
  rw [f,g,r]
  refine ⟨single a b c x y z i j k h d, single b c a y z x j k i ?_ ?_,
    single c a b z x y k i j ?_ ?_⟩
  · rwa [rotate a b c]
  · rwa [rotate a b c, rotate x y z]
  · rwa [rotate b c a, rotate a b c]
  · rwa [rotate b c a, rotate a b c, rotate y z x, rotate x y z]

/-- Every signed representative, not just the specific words used for the jets. -/
theorem family (p r s n : Int)
    (h : V.UnitVal (degree ⟨2,p⟩ ⟨3,r⟩ ⟨6*n+1,s⟩)) :
    ∃ t, V.UnitVal t ∧ Equivalent ⟨2,p⟩ ⟨3,r⟩ ⟨6*n+1,s⟩
      ⟨2,-t⟩ ⟨3,t⟩ ⟨6*n+1,t*n⟩ := by
  let t := -degree ⟨2,p⟩ ⟨3,r⟩ ⟨6*n+1,s⟩
  refine ⟨t,by unfold t; unfold V.UnitVal at *; omega,change _ _ _ _ _ _ rfl rfl rfl h ?_⟩
  have u : degree ⟨2,-t⟩ ⟨3,t⟩ ⟨6*n+1,t*n⟩ = -t := by
    simp only [degree,V.pair,V.sum]; grind
  rw [u]
  exact (Int.neg_neg _).symm

theorem extremal (p r s : Int) (h : V.UnitVal (degree ⟨2,p⟩ ⟨3,r⟩ ⟨5,s⟩)) :
    ∃ t, V.UnitVal t ∧ Equivalent ⟨2,p⟩ ⟨3,r⟩ ⟨5,s⟩ ⟨2,-t⟩ ⟨3,t⟩ ⟨5,t⟩ := by
  refine ⟨_,h,change _ _ _ _ _ _ rfl rfl rfl h ?_⟩
  simp only [degree,V.pair,V.sum]; grind

theorem regular (p r s : Int) (h : V.UnitVal (degree ⟨2,p⟩ ⟨3,r⟩ ⟨1,s⟩)) :
    ∃ t, V.UnitVal t ∧ Equivalent ⟨2,p⟩ ⟨3,r⟩ ⟨1,s⟩ ⟨2,-t⟩ ⟨3,t⟩ ⟨1,0⟩ := by
  simpa using family p r s 0 h

def refChart (t : Int) := (M.twist (-6*t)).mul M.turn
def refPair (t : Int) := (V.mk 2 (-t)).sum ⟨3,t⟩

/-- After transferring the turns and twists in Section 8, the
meridional annulus is vertical and the fibre has coefficient six
up to handedness. The reference circle is the longitude. -/
theorem trefoil (t : Int) (h : V.UnitVal t) :
    (refChart t).act (refPair t) = Boundary.H.sign (-t) ∧
    (refChart t).act Boundary.H = Boundary.I.dual ∧
    (refChart t).act Boundary.I = (V.mk 1 (-6*t)) ∧
    Boundary.det ((refChart t).act Boundary.I) Boundary.I = 1 := by
  rcases h with rfl|rfl <;> decide +kernel

end Jones.Arborescent.Sections
