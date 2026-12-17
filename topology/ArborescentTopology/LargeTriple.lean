import ArborescentTopology.TriangleFilling

/-!
# A reduced three-box terminal cannot have simply connected standard cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Raw
open Holonomy (Injects)
open Assembly Jones.Arborescent.Tree

variable {A B C : Set Ball} {K : Set RoundThree} {x y z : Expr}

theorem large_triple (a : Placed join x A) (b : Placed join y B) (c : Placed join z C)
    (u : x.box) (v : y.box) (w : z.box) (l : Big x) (m : Big y) (n : Big z)
    (h : Ambient K (Three.round '' numerator (join A B) C)) : ¬ HasSimpleCover K := by
  intro t
  obtain ⟨U,p⟩ := prepare a
  obtain ⟨V,q⟩ := prepare b
  obtain ⟨W,r⟩ := prepare c
  exact triple_obstruction p.localExt q.localExt r.localExt (p.rational u)
    (q.rational v) (r.rational w) l m n
    (t.filling (U := U.sum V) h (p.axial.sum q.axial) r.axial)

theorem triple_frame {v : Vertex} {f : Frame v} (a : Placed join x A)
    (b : Placed join y B) (c : Placed join z C) (u : x.box) (r : y.box) (w : z.box)
    (e : f.a.x = orient z.vec) (g : f.b.x = orient x.vec) (j : f.c.x = orient y.vec)
    (l : 2 ≤ v.a) (m : 2 ≤ v.b) (n : 2 ≤ v.c)
    (h : Ambient K (Three.round '' numerator (join A B) C)) : ¬ HasSimpleCover K := by
  rw [f.denoms.1,e,integral_sign] at l
  rw [f.denoms.2.1,g,integral_sign] at m
  rw [f.denoms.2.2,j,integral_sign] at n
  exact large_triple a b c u r w (Int.ofNat_le.mp m) (Int.ofNat_le.mp n) (Int.ofNat_le.mp l) h

end Jones.Arborescent.Pillow.Geometry.Direct
