import ArborescentTopology.SubgroupLabel

/-!
# All periods on a fundamental-group injective subspace die on its intersection with a simply connected side
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods

variable {X Y W Z A G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [TopologicalSpace Z] [AddCommGroup A] [Group G] {c : Cochain X A}

theorem local_integral (j : Closed c) (x : X) :
    ∃ U ∈ 𝓝 x, ∀ {y} (p : _root_.Path x y), (∀ t, p t ∈ U) → integral j (.mk p) = c x y := by
  obtain ⟨f,g⟩ := j x
  let U := {z | PotentialAt c f z} ∩ {y | c x y = f y - f x}
  refine ⟨U,inter_mem g g.self_of_nhds,?_⟩
  intro y p a
  have b : Potential (pull c p) (f ∘ p) :=
    fun t => (show PotentialAt c f (p t) from (a t).1).pullback p.continuous.continuousAt rfl
  have e : y ∈ U := p.target ▸ a 1
  rw [Periods.integrate j p b,Function.comp_apply,Function.comp_apply,p.target,p.source]
  exact e.2.symm

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

theorem projected_labels (w : System W G) (s : Periods.Small W) (i : C(X,W))
    (o : X) (a : Function.Injective ((w.pullback i).loops o)) (j : Closed c) :
    ∃ F : X → G → A, ∀ x, ∀ᶠ y in 𝓝 x, ∀ g,
      F y (w.increment s (i x) (i y) * g) = c x y + F x g := by
  let u := w.pullback i
  obtain ⟨p,_⟩ := routes o
  obtain ⟨l,b⟩ := label_cosets a (character j o)
  let F (x : X) (g : G) := l ((u.val (p x))⁻¹ * g) + integral j (p x)
  refine ⟨F,?_⟩
  intro x
  obtain ⟨U,t,d⟩ := local_integral j x
  have v := i.continuous.continuousAt (x := x) (s.near (i x))
  filter_upwards [pathComponentIn_mem_nhds (inter_mem v t)] with y h
  obtain ⟨r,k⟩ := h
  intro g
  let q : Route o o := ((p x).trans (.mk r)).trans (p y).symm
  have e : l (u.val q * ((u.val (p x))⁻¹ * g)) =
      integral j q + l ((u.val (p x))⁻¹ * g) := b (.of q) _
  unfold q at e
  rw [u.trans,u.trans,u.inv,integral_trans,integral_trans,
    integral_symm,d r (fun t => (k t).2)] at e
  simp only [mul_assoc,mul_inv_cancel_left] at e
  rw [w.read_path s (r.map i.continuous) (fun t => (k t).1),_root_.Path.Homotopic.Quotient.mk_map]
  change l ((u.val (p y))⁻¹ * (u.val (.mk r) * g)) + integral j (p y) = _
  rw [e]
  unfold F
  abel

theorem restrict_periods [PathConnectedSpace W] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (s : Periods.Small W) (i : C(X,W)) (v : Injects i.continuous)
    (u : C(Y,W)) (f : C(Z,X)) (g : C(Z,Y)) (d : ∀ z, i (f z) = u (g z))
    (j : Closed c) : Exact (pull c f) := by
  obtain ⟨o⟩ := (inferInstance : Nonempty X)
  obtain ⟨w,k⟩ := of_representation (MonoidHom.id (FundamentalGroup W (i o)))
  have a : Function.Injective ((w.pullback i).loops o) := by
    intro x y e
    change w.val (x.toPath.map i) = w.val (y.toPath.map i) at e
    rw [k,k] at e
    exact v _ e
  obtain ⟨F,t⟩ := projected_labels w s i o a j
  obtain ⟨b,h⟩ := simple_primitive w s u
  refine ⟨fun z => F (f z) (b (g z)),?_⟩
  intro x
  filter_upwards [f.continuous.continuousAt.eventually (t (f x)),
    g.continuous.continuousAt.eventually (h (g x))] with y m e
  have p := m (b (g x))
  rw [d,d,e] at p
  exact (sub_eq_iff_eq_add.mpr p).symm

end Jones.Arborescent.Pillow.Geometry.Holonomy
