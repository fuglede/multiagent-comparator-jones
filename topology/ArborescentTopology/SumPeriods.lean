import ArborescentTopology.RestrictRow

/-!
# Cancellation of the internal half-meridians in a horizontal sum
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Patch SumBall
variable {G : Type} [AddCommGroup G]

def halfPeriod (F : Plane → G) (i : Bool) := F (strip i (1,0)) - F (strip i (0,0))

theorem halves {F : Plane → G} {a b : G}
    (m : ∀ z k, F (period z k) = F z + k.q • a + k.p • b) :
    halfPeriod F false - halfPeriod F true = a := by
  have l : strip false (1,0) = strip true (1,0) := by norm_num [strip,position]
  have r : strip true (0,0) = period (strip false (0,0)) ⟨1,0⟩ := by norm_num [strip,position,period]
  rw [halfPeriod,halfPeriod,l,r,m]
  simp only [one_zsmul,zero_zsmul,add_zero]
  abel

theorem half_eq {c d : Cochain Torus G} {F H : Plane → G} {i j : Bool}
    (p : Potential (pull c wrap) F) (q : Potential (pull d wrap) H)
    (e : pull c (belt i) = pull d (belt j)) : halfPeriod F i = halfPeriod H j := by
  have u := p.pullback (strip_continuous i)
  have v := q.pullback (strip_continuous j)
  change Potential (pull (pull c (belt i)) (unroll I)) _ at u
  rw [e] at u
  exact u.unique v (0,0) (1,0)

theorem longitude_eq {c d : Cochain Torus G} {a b x y : G} {i j : Bool}
    (p : Row c a b) (q : Row d x y)
    (e : pull c (belt i) = pull d (belt j)) : b = y := by
  have t := p.belt_period i
  rw [e] at t
  exact t.unique (q.belt_period j)

theorem row_add {c d f : Cochain Torus G} {a b x y u v : G}
    (p : Row c a b) (q : Row d x y) (r : Row f u v)
    (l : pull c (belt false) = pull d (belt false))
    (h : pull c (belt true) = pull f (belt true))
    (e : pull d (belt true) = pull f (belt false)) :
    a = x+u ∧ b = y ∧ y = v := by
  refine ⟨?_,longitude_eq p q l,longitude_eq q r e⟩
  obtain ⟨F,t,m⟩ := p
  obtain ⟨H,z,n⟩ := q
  obtain ⟨K,j,o⟩ := r
  rw [← halves m,← halves n,← halves o,half_eq t z l,half_eq t j h,half_eq z j e]
  abel

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A B : Set Ball}
variable (C : TangleCover X A) (D : TangleCover Y B)

theorem horizontal_row {c : Cochain (attachments C D).Space G} {a b x y u v : G}
    (p : Row (pull c (outer C D)) a b)
    (q : Row (pull (pull c (attachments C D).left) C.port) x y)
    (r : Row (pull (pull c (attachments C D).right) D.port) u v) :
    a = x+u ∧ b = y ∧ y = v := by
  apply row_add p q r
  · funext i j; simp only [pull,outer_left]
  · funext i j; simp only [pull,outer_right]
  exact overlap (attachments C D) c

theorem horizontal_boundary {c : Cochain (attachments C D).Space G} {x y u v : G}
    (h : Closed c)
    (q : Row (pull (pull c (attachments C D).left) C.port) x y)
    (r : Row (pull (pull c (attachments C D).right) D.port) u v) :
    Row (pull c (outer C D)) (x+u) y ∧ y = v := by
  obtain ⟨a,b,t⟩ := (h.pullback (outer_continuous C D)).row
  obtain ⟨rfl,rfl,w⟩ := horizontal_row C D t q r
  exact ⟨t,w⟩

end Jones.Arborescent.Pillow.Geometry.Periods
