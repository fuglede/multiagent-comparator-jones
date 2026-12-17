import ArborescentTopology.JoinTransport
import ArborescentTopology.CommonSphere

/-!
# Cutting an arbitrary collared vertical sum in a given standard cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Reduced

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W} {A B : Set Ball}

theorem split_pieces (a : Collared A) (b : Collared B) (m : Ambient K (closeCap (join A B)))
    (d : BranchMap r τ K) (j : Standard τ) (l : LocalExtension W) :
    (∃ U : Piece A, Axial U.cover ∧ LocalExtension U.X) ∧
    (∃ V : Piece B, Axial V.cover ∧ LocalExtension V.X) := by
  have v := placed_collared Redraw.infinity
  have i := m.trans ((SumBall.cycle A B Screen.vertical).transport Three.round)
  have k := i.trans ((SumBall.cycle B Screen.vertical A).transport Three.round)
  exact ⟨Comparison.cut_sphere a (b.sum v)
      (i.trans ((numerator_swap _ _).transport Three.round)) d j l,
    Comparison.cut_sphere b (v.sum a)
      (k.trans ((numerator_swap _ _).transport Three.round)) d j l⟩

theorem simple_summand (a : Collared A) (b : Collared B) (m : Ambient K (closeCap (join A B)))
    (d : BranchMap r τ K) (j : Standard τ) (l : LocalExtension W) (h : FixedLoops W) :
    HasSimpleCover (closeCap A) ∨ HasSimpleCover (closeCap B) := by
  obtain ⟨⟨U,p,s⟩,⟨V,q,t⟩⟩ := split_pieces a b m d j l
  exact fixed_cut (U := U) (V := V) p q s t d j h m

theorem family_simple_summand {n p : ℕ} (u : 0 < n) (v : p ≤ n)
    (a : Collared A) (b : Collared B) (m : Ambient (Series.knot n p) (closeCap (join A B))) :
    HasSimpleCover (closeCap A) ∨ HasSimpleCover (closeCap B) := by
  let P : Presentation (Series.knot n p) := ⟨Series.left n p,Series.right,Screen.ambient_refl _⟩
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  exact simple_summand a b m d j (closure_extension P) (family_fixed u v d j)

/-- Each side has a cover with no prior restriction on the capped knot. -/
def AdmissibleCover (K : Set RoundThree) :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
    (p : X → RoundThree) (δ : X → X), BranchMap p δ K ∧ Standard δ ∧
      LocalExtension X ∧ PathConnectedSpace X

theorem admissible_cap {U : Piece A} (p : Axial U.cover) (s : LocalExtension U.X) :
    AdmissibleCover (closeCap A) := by
  obtain ⟨F,k⟩ := axial_cap (v := ⟨0,1⟩) ⟨0,1,rfl⟩
  let L : Piece (Ball.slope ⟨0,1⟩) := ⟨Solid,F.cover⟩
  exact ⟨_,_,inferInstance,inferInstance,_,_,round_cover U.cover F.cover,p.close k,
    cover_extension (filling_match _ _) s solid_extension torus_extension,
    filling_paths (U := U) (V := L) s solid_extension⟩

theorem cut_covers (a : Collared A) (b : Collared B) (m : Ambient K (closeCap (join A B)))
    (d : BranchMap r τ K) (j : Standard τ) (l : LocalExtension W) :
    AdmissibleCover (closeCap A) ∧ AdmissibleCover (closeCap B) := by
  obtain ⟨⟨U,p,s⟩,⟨V,q,t⟩⟩ := split_pieces a b m d j l
  exact ⟨admissible_cap (U := U) p s,admissible_cap (U := V) q t⟩

end Jones.Arborescent.Pillow.Geometry.Direct
