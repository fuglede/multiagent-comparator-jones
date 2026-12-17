import ArborescentTopology.FixedLoops

/-!
# Free indecomposability for arbitrary reduced Conway pieces and closed internal edges
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Holonomy Reduced Three
open Assembly Jones.Arborescent.Tree

variable {A B : Set Ball} {U : Piece A} {x y : Expr}

def SideGroup (x : Expr) (U : Piece A) :=
  (x.box → ∀ u : U.X, IsMulCommutative (FundamentalGroup U.X u)) ∧ (¬ x.box → FixedLoops U.X)

theorem SideGroup.side (h : SideGroup x U) (i : Bool) :
    FixesFactor (AtPort U.cover i) ∨ IsMulCommutative (AtPort U.cover i) := by
  by_cases b : x.box
  · exact .inr (h.1 b _)
  exact .inl (h.2 b _)

theorem prepare_tidy (a : Placed join x A) (t : Tidy x) :
    ∃ U : Piece A, Prepared x U ∧ SideGroup x U := by
  induction x generalizing A with
  | flat =>
    rw [Placed] at a
    subst A
    exact ⟨Piece.horizontal,⟨standard_axial,solid_extension,fun _ => horizontal_profile,
      fun _ h => (h True.intro).elim⟩,fun _ => solid_comm,fun h => (h True.intro).elim⟩
  | turn x ih =>
    obtain ⟨k,B,b,rfl⟩ := a
    obtain ⟨_,u,f⟩ := ih b t
    exact ⟨_,u.mark (by decide) k rfl Iff.rfl id,f⟩
  | down x ih | back x ih =>
    obtain ⟨k,B,b,rfl⟩ := a
    obtain ⟨_,u,f⟩ := ih b t
    exact ⟨_,u.mark (by decide) k (shift_action _ _).symm Iff.rfl id,f⟩
  | sum x y ih jh =>
    obtain ⟨k,B,F,b,f,rfl⟩ := a
    obtain ⟨s,t,m,n⟩ := t
    obtain ⟨_,u,L⟩ := ih b s
    obtain ⟨_,v,R⟩ := jh f t
    exact ⟨_,u.sum v k,fun h => False.elim h,fun _ =>
      fixed_sum u.localExt v.localExt (u.independent s m true)
        (v.independent t n false) (L.side true) (R.side false)⟩

theorem tidy_fixed (a : Placed join x A) (t : Tidy x) (h : ¬ x.box) (j : Axial U.cover) :
    FixedLoops U.X := by
  obtain ⟨V,p,q⟩ := prepare_tidy a t
  obtain ⟨e,_⟩ := Comparison.marked j p.axial
  exact (q.2 h).move e

variable {K : Set RoundThree} {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W}

theorem tidy_edge (u : Placed join x A) (v : Placed join y B)
    (t : Tidy x) (s : Tidy y) (l : ¬ x.box) (m : ¬ y.box)
    (a : Ambient K (Three.round '' numerator A B)) (h : BranchMap r τ K) (k : Standard τ) :
    FixedLoops W := by
  obtain ⟨U,c,f⟩ := prepare_tidy u t
  obtain ⟨V,d,g⟩ := prepare_tidy v s
  obtain ⟨_,j,_⟩ := presented_cover U.cover V.cover a
  obtain ⟨e,_⟩ := Comparison.unique h j k (c.axial.close d.axial)
  exact (fixed_close (C := U.cover) (D := V.cover) c.localExt d.localExt (c.injective t l)
    (d.injective s m) (f.2 l) (g.2 m)).move e

theorem fixed_edge {s t : Slot} {z b : Branch} {p : Plan z (some s)} {q : Plan b (some t)}
    {m g : M} {ρ marking : Marks} (i : Built ρ x g p) (j : Built marking y m q)
    (u : Placed join x A) (v : Placed join y B)
    (a : Ambient K (Three.round '' numerator A B)) (h : BranchMap r τ K) (k : Standard τ) :
    FixedLoops W := by
  obtain ⟨c,d⟩ := built_tidy i
  obtain ⟨l,n⟩ := built_tidy j
  exact tidy_edge u v c l (fun t => by cases d t) (fun t => by cases n t) a h k

end Jones.Arborescent.Pillow.Geometry.Direct
