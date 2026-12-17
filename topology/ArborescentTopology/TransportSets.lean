import ArborescentTopology.ThreeModels

/-!
# Propagation of subsets along paths in a closed union
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods
open _root_.Path.Homotopic.Quotient

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]

def Tracks (w : System X G) (a : X → G → Prop) : Prop :=
  ∀ {x y : X} (p : Route x y) (g : G), a x g ↔ a y (w.val p * g)

variable {a : X → G → Prop} {w : System X G}

theorem tracks_local (s : Periods.Small X)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, ∀ g, a x g ↔ a y (w.increment s x y * g)) :
    Tracks w a := by
  intro x y p g
  induction p using _root_.Path.Homotopic.Quotient.ind with
  | mk p =>
    let F (t : I) := a (p t) (w.val (.mk (p.subpath 0 t)) * g)
    have l (t) : ∀ᶠ u in 𝓝 t, F t ↔ F u := by
      filter_upwards [short_paths p t (s.near _),p.continuous.continuousAt.eventually (h (p t))]
        with u k j
      have e := j (w.val (.mk (p.subpath 0 t)) * g)
      rw [w.read_path s (p.subpath t u) k,← mul_assoc,← w.trans,
        _root_.Path.Homotopic.mk_subpath_trans_mk_subpath] at e
      exact e
    have e : F 0 ↔ F 1 := isPreconnected_univ.induction₂ (fun t u => F t ↔ F u)
      (fun t _ => by rw [nhdsWithin_univ]; exact l t)
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
      (Set.mem_univ _) (Set.mem_univ _)
    dsimp only [F] at e
    rw [_root_.Path.subpath_self,mk_refl,w.refl,one_mul,_root_.Path.subpath_zero_one,
      w.cast,p.source,p.target] at e
    exact e

theorem Tracks.near [LocallyPathConnectedSpace Y] (s : Periods.Small X) (f : C(Y,X))
    (h : Tracks (w.pullback f) (a ∘ f)) (x : Y) :
    ∀ᶠ y in 𝓝 x, ∀ g, a (f x) g ↔ a (f y) (w.increment s (f x) (f y) * g) := by
  have t : f ⁻¹' s.patch (f x) ∈ 𝓝 x := f.continuous.continuousAt (s.near _)
  filter_upwards [pathComponentIn_mem_nhds t] with y j
  obtain ⟨p,u⟩ := j
  rw [w.read_path s (p.map f.continuous) (fun v => u v),mk_map]
  exact h (.mk p)

variable {Z : Type} [TopologicalSpace Z] [CompactSpace X] [CompactSpace Y]
    [CompactSpace Z] [T2Space X] [T2Space Y] [LocallyPathConnectedSpace X]
    [LocallyPathConnectedSpace Y]

theorem tracks_union (P : Ports Z X Y) (s : Periods.Small P.Space) {a : P.Space → G → Prop}
    {w : System P.Space G} (l : Tracks (w.pullback (leftSide P)) (a ∘ P.left))
    (r : Tracks (w.pullback (rightSide P)) (a ∘ P.right)) : Tracks w a := by
  apply tracks_local s
  intro p
  apply sewn_nhds P
  · rintro x rfl
    exact Tracks.near s (leftSide P) (w := w) (a := a) l x
  rintro y rfl
  exact Tracks.near s (rightSide P) (w := w) (a := a) r y

end Jones.Arborescent.Pillow.Geometry.Holonomy
