import ArborescentTopology.Transport

/-!
# Recovering path transport from its local values
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G] {x y z : X}

namespace System

variable (w : System X G) (s : Periods.Small X)
open _root_.Path.Homotopic.Quotient

theorem cast (p : _root_.Path x y) {u v : X} (a : u = x) (b : v = y) :
    w.val (.mk (p.cast a b)) = w.val (.mk p) := by
  subst u v
  rfl

def increment (x y : X) : G := by
  classical
  exact if h : JoinedIn (s.patch x) x y then w.val (.mk h.choose) else 1

theorem read_path (p : _root_.Path x y) (a : ∀ t, p t ∈ s.patch x) :
    w.increment s x y = w.val (.mk p) := by
  have j : JoinedIn (s.patch x) x y := ⟨p,a⟩
  rw [increment,dite_eq_left j]
  have t := s.vanish x (j.choose.trans p.symm) (by
    intro u
    rw [_root_.Path.trans_apply]
    split
    · exact j.choose_spec _
    exact a _)
  rw [mk_trans,mk_symm] at t
  have e := w.trans (.mk j.choose) (_root_.Path.Homotopic.Quotient.mk p).symm
  rw [t,w.refl,w.inv,eq_comm,inv_mul_eq_one] at e
  exact e.symm

theorem read_tail (h : JoinedIn (s.patch x) x y) (p : _root_.Path y z)
    (a : ∀ t, p t ∈ s.patch x) :
    w.val (.mk p) * w.increment s x y = w.increment s x z := by
  obtain ⟨q,b⟩ := h
  have t := w.read_path s (q.trans p) (by
    intro u
    rw [_root_.Path.trans_apply]
    split
    · exact b _
    exact a _)
  rw [t,w.read_path s q b,mk_trans,w.trans]

theorem flat [LocallyPathConnectedSpace X] : Flat (w.increment s) := by
  intro x
  refine ⟨w.increment s x,?_⟩
  filter_upwards [pathComponentIn_mem_nhds (s.near x),eventually_eventually_nhds.mpr
    (show ∀ᶠ y in 𝓝 x, y ∈ s.patch x from s.near x)] with y h v
  filter_upwards [pathComponentIn_mem_nhds (inter_mem (s.near y) v)] with z k
  obtain ⟨p,a⟩ := k
  rw [w.read_path s p (fun t => (a t).1)]
  exact w.read_tail s h p (fun t => (a t).2)

theorem accumulated {c : Cochain Y G} (f : C(X,Y)) (e : Agree (w.increment s) (pull c f))
    (p : _root_.Path x y) :
    Primitive (pull c (p.map f.continuous)) (fun u => w.val (.mk (p.subpath 0 u))) := by
  intro t
  filter_upwards [short_paths p t (s.near _),p.continuous.continuousAt.eventually (e (p t))]
    with u h j
  have k := w.trans (.mk (p.subpath 0 t)) (.mk (p.subpath t u))
  rw [_root_.Path.Homotopic.mk_subpath_trans_mk_subpath] at k
  change pull c f (p t) (p u) * _ = _
  rw [← j,w.read_path s (p.subpath t u) h,k]

theorem restrict {c : Cochain Y G} (h : Flat c) (f : C(X,Y))
    (e : Agree (w.increment s) (pull c f)) (p : Route x y) :
    (parallel h).val (p.map f) = w.val p := by
  induction p using _root_.Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [← mk_map]
    change along h _ = _
    rw [integrate h _ (w.accumulated s f e p),_root_.Path.subpath_self,mk_refl,w.refl,
      inv_one,mul_one,_root_.Path.subpath_zero_one,w.cast]

end System

theorem compatible {Z : Type} [TopologicalSpace Z] [LocallyPathConnectedSpace Z]
    {a : System X G} {b : System Y G} (i : C(Z,X)) (j : C(Z,Y))
    (h : ∀ {s t : Z} (p : Route s t), a.val (p.map i) = b.val (p.map j))
    (u : Periods.Small X) (v : Periods.Small Y) :
    Agree (pull (a.increment u) i) (pull (b.increment v) j) := by
  intro z
  have k : i ⁻¹' u.patch (i z) ∩ j ⁻¹' v.patch (j z) ∈ 𝓝 z :=
    inter_mem (i.continuous.continuousAt (x := z) (u.near _))
      (j.continuous.continuousAt (x := z) (v.near _))
  filter_upwards [pathComponentIn_mem_nhds k] with w t
  obtain ⟨p,f⟩ := t
  rw [pull,pull,a.read_path u (p.map i.continuous) (fun r => (f r).1),
    b.read_path v (p.map j.continuous) (fun r => (f r).2),
    _root_.Path.Homotopic.Quotient.mk_map,_root_.Path.Homotopic.Quotient.mk_map,h]

end Jones.Arborescent.Pillow.Geometry.Holonomy
