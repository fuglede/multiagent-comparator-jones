import ArborescentTopology.TidyCovers

/-!
# The exposed edge of a reduced Conway tree gives a genuine incompressible torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Raw
open Holonomy (Injects)
open Assembly Jones.Arborescent.Tree

variable {A B : Set Ball} {x y : Expr} {o : Option Slot} {g : M} {ρ : Marks} {z : Branch}

theorem big_link {a : Slot} (i : Link a o) (e : a.x = orient x.vec)
    (u : x.box → o = none) (h : x.box) : Big x := by
  obtain rfl := u h
  cases i with
  | endBox k =>
    rw [e,integral_sign] at k
    exact Int.ofNat_le.mp k

theorem built_tidy {p : Plan z o} (h : Built ρ x g p) : Tidy x ∧ (x.box → o = none) := by
  induction h with
  | leaf => exact ⟨True.intro,fun _ => rfl⟩
  | turn _ ih | down _ ih | back _ ih => exact ih
  | @node _ _ _ _ _ _ _ _ _ _ _ _ _ i j a b _ _ _ _ ih jh =>
    exact ⟨⟨ih.1,jh.1,big_link i a ih.2,big_link j b jh.2⟩,fun h => False.elim h⟩

theorem built_injection {s : Slot} {p : Plan z (some s)} (h : Built ρ x g p)
    (a : Placed join x A) :
    ∃ U : Piece A, Prepared x U ∧ Injects U.cover.embedding.continuous := by
  obtain ⟨U,u⟩ := prepare a
  obtain ⟨t,r⟩ := built_tidy h
  exact ⟨U,u,u.injective t (fun h => by cases r h)⟩

variable {K : Set RoundThree} {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W}

theorem reduced_torus {s t : Slot} {p : Plan z (some s)} {b : Branch} {q : Plan b (some t)}
    {m : M} {marking : Marks} (i : Built ρ x g p) (j : Built marking y m q)
    (u : Placed join x A) (v : Placed join y B)
    (a : Ambient K (Three.round '' numerator A B)) (h : BranchMap r τ K) (k : Standard τ) :
    IncompressibleTorus W := by
  obtain ⟨U,c,l⟩ := built_injection i u
  obtain ⟨V,d,n⟩ := built_injection j v
  obtain ⟨_,f,_⟩ := presented_cover U.cover V.cover a
  obtain ⟨e,_⟩ := Comparison.unique f h (c.axial.close d.axial) k
  let P := filling U.cover V.cover
  have t : IncompressibleTorus P.Space :=
    ⟨P.left ∘ P.l,P.left_embedding.comp P.a,(sewn_torus c.localExt d.localExt l n).2.2⟩
  exact t.transport e

/-- An intrinsic condition on the branch set. -/
def HasSimpleCover (K : Set RoundThree) :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
    (p : X → RoundThree) (d : X → X), BranchMap p d K ∧ Standard d ∧ SimplyConnectedSpace X

theorem HasSimpleCover.test (s : HasSimpleCover K) (h : BranchMap r τ K) (k : Standard τ) :
    SimplyConnectedSpace W := by
  obtain ⟨_,_,_,_,_,_,j,i,t⟩ := s
  obtain ⟨e,_⟩ := Comparison.unique h j k i
  exact e.toHomotopyEquiv.simplyConnectedSpace

theorem HasSimpleCover.filling {U : Piece A} {V : Piece B}
    (s : HasSimpleCover K) (a : Ambient K (Three.round '' numerator A B))
    (h : Axial U.cover) (k : Axial V.cover) :
    SimplyConnectedSpace (Branched.filling U.cover V.cover).Space := by
  obtain ⟨_,p,_⟩ := presented_cover U.cover V.cover a
  exact s.test p (h.close k)

end Jones.Arborescent.Pillow.Geometry.Direct
