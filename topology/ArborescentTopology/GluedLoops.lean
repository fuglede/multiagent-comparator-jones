import ArborescentTopology.Representations

/-!
# Extending compatible group representations over the sewn space
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] [CompactSpace Z]
    (P : Ports Z X Y)

def leftSide : C(X,P.Space) := ⟨P.left,P.left_continuous⟩
def rightSide : C(Y,P.Space) := ⟨P.right,P.right_continuous⟩
def inlet : C(Z,X) := ⟨P.l,P.a.continuous⟩
def outlet : C(Z,Y) := ⟨P.r,P.b.continuous⟩

variable [Group G] [LocallyPathConnectedSpace Z]

theorem sew_systems (s : Periods.LocalExtension X) (t : Periods.LocalExtension Y)
    (a : System X G) (b : System Y G)
    (e : ∀ {u v} (p : Route u v), a.val (p.map (inlet P)) = b.val (p.map (outlet P))) :
    ∃ c : System P.Space G,
      (∀ {x y} (p : Route x y), c.val (p.map (leftSide P)) = a.val p) ∧
      ∀ {x y} (p : Route x y), c.val (p.map (rightSide P)) = b.val p := by
  have := s.local_paths
  have := t.local_paths
  obtain ⟨i⟩ := s.small_loops
  obtain ⟨j⟩ := t.small_loops
  obtain ⟨_,h,l,r⟩ := sew_same P (a.flat i) (b.flat j)
    (compatible (inlet P) (outlet P) e i j)
  exact ⟨parallel h,fun p => a.restrict i h (leftSide P) l p,
    fun p => b.restrict j h (rightSide P) r p⟩

variable [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace Z]

/-- The extension part of van Kampen for a closed union along an
embedded compact seam. We keep both basepoints to avoid paths of
identification in subsequent calculations. -/
theorem extend_loops (s : Periods.LocalExtension X) (t : Periods.LocalExtension Y)
    (o : Z) (a : FundamentalGroup X (P.l o) →* G) (b : FundamentalGroup Y (P.r o) →* G)
    (e : ∀ p : FundamentalGroup Z o,
      a (FundamentalGroup.map (inlet P) o p) = b (FundamentalGroup.map (outlet P) o p)) :
    ∃ c : System P.Space G,
      (∀ p, c.val (p.map (leftSide P)) = a (FundamentalGroup.fromPath p)) ∧
      ∀ p, c.val (p.map (rightSide P)) = b (FundamentalGroup.fromPath p) := by
  have := s.local_paths
  have := t.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := X)
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Y)
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Z)
  obtain ⟨A,u⟩ := of_representation a
  obtain ⟨B,v⟩ := of_representation b
  have j (p : Route o o) :
      (A.pullback (inlet P)).val p = B.val (p.map (outlet P)) := by
    exact (u _).trans ((e (.of p)).trans (v _).symm)
  obtain ⟨D,w,m⟩ := match_seam _ _ _ P.b.injective j
  obtain ⟨C,l,r⟩ := sew_systems P s t A D m
  exact ⟨C,fun p => (l p).trans (u p),fun p => (r p).trans ((w p).trans (v p))⟩

end Jones.Arborescent.Pillow.Geometry.Holonomy
