import ArborescentTopology.LargeTriple

/-!
# Vanishing holonomy, global sections and transport through a homotopy
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    {c : Cochain X G} {x y : X}

theorem along_map (h : Flat c) (f : C(Y,X)) {z t : Y} (p : Route z t) :
    along (h.pullback f.continuous) p = along h (p.map f) := by
  induction p using _root_.Path.Homotopic.Quotient.ind with
  | mk p =>
    obtain ⟨_,u⟩ := (h.pullback f.continuous).path p
    rw [← _root_.Path.Homotopic.Quotient.mk_map]
    exact (integrate _ p u).trans (integrate h (p.map f.continuous) u).symm

theorem System.shift [PathConnectedSpace X] (w : System X G)
    (u : ∀ p : Route x x, w.val p = 1) (q : Route y y) : w.val q = 1 := by
  let r : Route x y := .mk (PathConnectedSpace.somePath x y)
  have e := u ((r.trans q).trans r.symm)
  rw [w.trans,w.trans,w.inv,inv_mul_eq_one,eq_comm,mul_eq_right] at e
  exact e

theorem transport_unique (h : Flat c) (a : ∀ p : Route x x, along h p = 1)
    (p q : Route x y) : along h p = along h q := by
  let w := parallel h
  have t : w.val (p.trans q.symm) = 1 := a _
  rw [w.trans,w.inv,inv_mul_eq_one] at t
  exact t.symm

theorem lifted (h : Flat c) (p : _root_.Path x y) (L : C(I,Fibre c))
    (u : Fibre.base ∘ L = p) : along h (.mk p) = (L 1).label * (L 0).label⁻¹ := by
  have a := Fibre.primitive h L.continuous
  rw [u] at a
  exact integrate h p a

theorem same_lift (h : Flat c) (a : ∀ p : Route x x, along h p = 1)
    (p q : _root_.Path x y) (L M : C(I,Fibre c)) (u : L 0 = M 0)
    (i : Fibre.base ∘ L = p) (j : Fibre.base ∘ M = q) : L 1 = M 1 := by
  have t := transport_unique h a (.mk p) (.mk q)
  rw [lifted h p L i,lifted h q M j,u,mul_left_inj] at t
  have b : (L 1).base = (M 1).base :=
    ((congrFun i 1).trans p.target).trans ((congrFun j 1).trans q.target).symm
  exact (show ∀ l m : Fibre c, l.base = m.base → l.label = m.label → l = m by
    rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl) _ _ b t

theorem flat_zero [PathConnectedSpace X] [LocallyPathConnectedSpace X] (h : Flat c)
    (a : ∀ p : Route x x, along h p = 1) : ∃ f, Primitive c f := by
  let e : Fibre c := ⟨x,1⟩
  let p := Fibre.cover h
  have s : ∃! F : C(X,Fibre c), F x = e ∧ Fibre.base ∘ F = id := by
    apply p.isLocalHomeomorph.existsUnique_continuousMap_lifts (.id X) x e rfl
    · intro g t
      obtain ⟨L,u,b⟩ := p.exists_path_lifts g e t
      exact ⟨L,b,u⟩
    intro g d L M f k i j l r z
    exact same_lift h a (y := g 1) ⟨g,f,rfl⟩ ⟨d,k,z.symm⟩ L M (i.trans j.symm) l r
  obtain ⟨F,⟨_,t⟩,_⟩ := s
  have q := Fibre.primitive h F.continuous
  rw [t] at q
  exact ⟨_,q⟩

theorem Flat.move (h : Flat c) (F : C(I × Y,X)) {f : Y → G}
    (a : Primitive (pull c (fun y => F (0,y))) f) :
    ∃ g, Primitive (pull c (fun y => F (1,y))) g := by
  let s : C(Y,Fibre c) := ⟨fun y => ⟨F (0,y),f y⟩,
    Fibre.continuous (F.continuous.comp (continuous_const.prodMk continuous_id)) a⟩
  let H := (Fibre.cover h).liftHomotopy F s (fun _ => rfl)
  have t := Fibre.primitive h H.continuous
  rw [(Fibre.cover h).liftHomotopy_lifts F s (fun _ => rfl)] at t
  exact ⟨_,t.pullback (show Continuous (fun y : Y => ((1:I),y)) from
    continuous_const.prodMk continuous_id)⟩

end Jones.Arborescent.Pillow.Geometry.Holonomy
