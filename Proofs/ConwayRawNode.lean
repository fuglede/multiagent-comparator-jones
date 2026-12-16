import Proofs.ConwayExpression

/-!
The local score now comes from the actual bracket. The two child
closures use fresh rational caps, constructed from their complementary
vectors. Both index and curvature are computed before doing estimates.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

open Tree Connector

def orient (x : V) := if 0 ≤ x.q then x else x.sign (-1)

theorem orientation (x : V) :
    0 ≤ (orient x).q ∧ (orient x).q^2 = x.q^2 ∧
    ((orient x).q:Rat)^2 = (x.q:Rat)^2 := by
  unfold orient
  split <;> simp only [V.sign] <;> grind

theorem orient_unit {x y z : V} (h : V.UnitVal (x.pair (y.sum z))) :
    V.UnitVal ((orient x).pair ((orient y).sum (orient z))) := by
  unfold orient
  split <;> split <;> split <;> simp only [V.UnitVal,V.sign,V.pair,V.sum] at * <;> grind

structure Local (v : Vertex) (x y z : C) : Prop where
  ok : Witness v
  outside : (v.a:Rat)^2 = z.a.c^2
  left : (v.b:Rat)^2 = x.a.c^2
  right : (v.c:Rat)^2 = y.a.c^2
  curve : (v.k:Rat) = K (join x y) z

variable {x y z b c d e : C} {v : Vertex} {i j k l : Int}

theorem local_score {a b c : V} (r : Rational x) (s : Rational y) (t : Rational z)
    (h : Det (join x y) z) (u : At z a) (w : At x b) (p : At y c) :
    ∃ k : Int, Local (label (orient a).q (orient b).q (orient c).q k) x y z := by
  have E := (u.unit (w.sum p)).mp h.symm
  have Q := slots a b c E
  have R := slots b c a (by rwa [← V.rotate_pair] )
  have T := slots c a b (by rwa [V.rotate_pair])
  have Z := Int.mul_ediv_cancel' (triple_exact Q R T)
  obtain ⟨k,g⟩ := (r.lattice.sum s.lattice).closed t.lattice
  obtain ⟨ha,j,j'⟩ := orientation a
  obtain ⟨hb,f,f'⟩ := orientation b
  obtain ⟨hc,o,o'⟩ := orientation c
  let v := label (orient a).q (orient b).q (orient c).q k
  have M : 576*v.l = (a.q^2-1)*(b.q^2-1)*(c.q^2-1) := by
    simp only [v,label,j,f,o]
    exact Z
  have A : (v.a:Rat)^2 = z.a.c^2 := by rw [u.1]; exact j'
  have B : (v.b:Rat)^2 = x.a.c^2 := by rw [w.1]; exact f'
  have C' : (v.c:Rat)^2 = y.a.c^2 := by rw [p.1]; exact o'
  have G : Triple.Cap v.l k := by
    apply estimate r s t h _ k _ g
    have := congrArg (fun z : Int => (z:Rat)) M
    unfold Product
    rw [u.1,w.1,p.1]
    grind
  exact ⟨k,⟨⟨⟨_,_,_,ha,hb,hc,orient_unit E,rfl⟩,G⟩,A,B,C',g⟩⟩

theorem computed_local (r : Rational x) (s : Rational y) (t : Rational z)
    (h : Det (join x y) z) : ∃ v, Local v x y z := by
  obtain ⟨_,a⟩ := r.lattice.coords
  obtain ⟨_,b⟩ := s.lattice.coords
  obtain ⟨_,c⟩ := t.lattice.coords
  obtain ⟨_,g⟩ := local_score r s t h c a b
  exact ⟨_,g⟩

def Index (x : C) (i : Int) := f x + 1 = 24*(i:Rat)

theorem index_sum (a : Index x i) (b : Index y j)
    (e : (v.b:Rat)^2 = x.a.c^2) (g : (v.c:Rat)^2 = y.a.c^2) (p : v.Valid) :
    Index (join x y) (v.out i j) := by
  have m := congrArg (fun z : Int => (z:Rat)) p.hA
  unfold Index at *
  rw [f_join]
  unfold Vertex.out
  grind

/-- Polarize one branch at a time. The cross term is counted once. -/
theorem node_score (h : Det (join x y) z) (s : Rational z)
    (r : Rational b) (t : Rational c) (u : Matches x b) (w : Matches y c)
    (f1 : Rational d) (f2 : Rational e)
    (md : Matches (join y z) d) (me : Matches (join x z) e)
    (q : Local v b c z) (ix : Index x i) (iy : Index y j)
    (kx : (k:Rat) = K x d) (ky : (l:Rat) = K y e) :
    Index (join x y) (v.out i j) ∧
    ((v.k+k+l+288*v.across i j : Int):Rat) = K (join x y) z := by
  have V := q.ok.valid
  have a := q.outside
  have m := q.left
  have n := q.right
  rw [← u.1] at m
  rw [← w.1] at n
  refine ⟨index_sum ix iy m n V,?_⟩
  have E := cut u md r f1 h.turn.symm
  have h' : Det y (join x z) := by
    have j := h.turn.turn.symm
    rwa [add_comm z x] at j
  have P := u.sum (Matches.same z)
  have F := cut w (P.flip.chain me) t f2 ((Matches.same y).det P h')
  have g : K x (join y z) = K (join x y) z := congrArg kappa (slide x y z).symm
  have q1 : K b (join y z) = K y (join b z) := by
    unfold K; rw [← slide,add_comm,slide]
  have q2 : K c (join b z) = (v.k:Rat) := by
    rw [q.curve]; unfold K; rw [← slide,add_comm]
  rw [g,q1,← kx,f_join,s.flat] at E
  rw [q2,← ky,f_join,s.flat,r.flat] at F
  have hb := congrArg (fun z : Int => (z:Rat)) V.hB
  have hc := congrArg (fun z : Int => (z:Rat)) V.hC
  unfold Index at ix iy
  unfold Vertex.across
  rw [u.1] at m
  grind

end Jones.Arborescent.Raw
