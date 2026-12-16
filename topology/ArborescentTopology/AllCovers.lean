import ArborescentTopology.ConnectedCover

/-!
# Branched double covers for arbitrary marked expressions and embedded Conway diagrams
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

open Ball Three SumBall
attribute [local instance] two_pos

structure Piece (A : Set Ball) where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  [separated : T2Space X]
  cover : TangleCover X A

attribute [instance] Piece.top Piece.compact Piece.separated

namespace Piece

variable {A B : Set Ball}

def horizontal : Piece flat := ⟨Solid,standard⟩

def mark (U : Piece A) (g : M) (k : V) (h : g.det = 1) : Piece (action g k A) :=
  ⟨U.X,U.cover.marked ⟨g,k⟩ h⟩

def sum (U : Piece A) (V : Piece B) : Piece (join A B) :=
  ⟨(attachments U.cover V.cover).Space,horizontal_sum U.cover V.cover⟩

def move (U : Piece A) (h : Relative A B) : Piece B :=
  ⟨U.X,U.cover.moved h.choose h.choose_spec.2.2 (h.choose_spec.2.1 1)⟩

theorem placed {x : Raw.Expr} (a : Placed join x A) : Nonempty (Piece A) := by
  induction x generalizing A with
  | flat =>
    rw [Placed] at a
    subst A
    exact ⟨horizontal⟩
  | turn _ ih | down _ ih | back _ ih =>
    obtain ⟨k,B,b,rfl⟩ := a
    obtain ⟨C⟩ := ih b
    exact ⟨C.mark _ _ (by decide)⟩
  | sum _ _ ih jh =>
    obtain ⟨k,B,D,b,d,rfl⟩ := a
    obtain ⟨C⟩ := ih b
    obtain ⟨E⟩ := jh d
    exact ⟨(C.sum E).mark _ _ (by decide)⟩

theorem vertical_step : Relative (action M.turn ⟨0,0⟩ flat) Screen.vertical := by
  have e : slope (M.turn.act ⟨1,0⟩) = Screen.vertical := slope_sign (Or.inr rfl)
  rw [show action M.turn ⟨0,0⟩ flat = Screen.vertical from
    (action_slope _ _ _ (by decide)).trans e]
  exact .refl _

def vertical : Piece Screen.vertical :=
  (horizontal.mark M.turn ⟨0,0⟩ (by decide)).move vertical_step

def tile (b : Bool) : Piece (crossing b) :=
  (horizontal.mark _ ⟨0,0⟩ (Redraw.twist_det (exponent b))).move (single_crossing b)

/-- A sum sews two annuli. A marking changes only the boundary chart
and the projection. Every terminal cover has solid-torus total space. -/
def diagram : (d : Diagram) → Piece d.realize
  | .horizontal => horizontal
  | .vertical => vertical
  | .tile b => tile b
  | .turn d => (diagram d).mark M.turn ⟨0,1⟩ (by decide)
  | .translate k d => (diagram d).mark M.one k (by decide)
  | .sum d e => (diagram d).sum (diagram e)

end Piece

variable {K : Set RoundThree} (P : Diagram.Presentation K)

def closure := filling (Piece.diagram P.left).cover (Piece.diagram P.right).cover

theorem closure_connected : ConnectedSpace (closure P).Space := filling_connected _ _

theorem constructed :
    ∃ (p : (closure P).Space → RoundThree) (τ : (closure P).Space → (closure P).Space),
      BranchMap p τ K ∧ IsCoveringMap (Kᶜ.restrictPreimage p) ∧
      (∀ y ∈ K, (p ⁻¹' {y}).ncard = 1) ∧
      (∀ y ∉ K, (p ⁻¹' {y}).ncard = 2) := by
  obtain ⟨p,h,_⟩ := presented_cover (Piece.diagram P.left).cover
    (Piece.diagram P.right).cover P.realizes
  exact ⟨p,_,h,h.complement,fun _ e => h.one e,fun _ e => h.two e⟩

end Jones.Arborescent.Pillow.Geometry.Branched
