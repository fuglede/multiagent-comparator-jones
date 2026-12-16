import ArborescentTopology.SmallLoops

/-!
# Every character of the fundamental group is an additive period
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

variable {X G : Type} [TopologicalSpace X] [AddCommGroup G] {x y : X}

theorem short_paths (p : _root_.Path x y) (t : I) {U : Set X} (h : U ∈ 𝓝 (p t)) :
    ∀ᶠ u in 𝓝 t, ∀ v, p.subpath t u v ∈ U := by
  obtain ⟨V,l,o,a⟩ := mem_nhds_iff.mp h
  have b : Continuous (fun z : I × I => p.subpath t z.1 z.2) :=
    p.subpath_continuous_family.comp (continuous_const.prodMk continuous_id)
  have e : ({t} : Set I) ×ˢ (Set.univ : Set I) ⊆
      (fun z : I × I => p.subpath t z.1 z.2) ⁻¹' V := by
    rintro ⟨u,v⟩ ⟨k,_⟩
    change u = t at k
    subst u
    change p.subpath t t v ∈ V
    rw [_root_.Path.subpath_self]
    exact a
  obtain ⟨W,R,m,_,s,r,d⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (o.preimage b) e
  filter_upwards [m.mem_nhds (s (Set.mem_singleton t))] with u hu
  exact fun v => l (d (show (u,v) ∈ W ×ˢ R from ⟨hu,r trivial⟩))

namespace Small

variable (s : Small X) (w : Weight X G)

theorem accumulated (p : _root_.Path x y) :
    Potential (pull (s.increment w) p) (fun u => w.val (.mk (p.subpath 0 u))) := by
  intro t
  filter_upwards [short_paths p t (s.near _)] with u h
  have e := w.trans (.mk (p.subpath 0 t)) (.mk (p.subpath t u))
  rw [_root_.Path.Homotopic.mk_subpath_trans_mk_subpath] at e
  rw [pull,s.read_path w (p.subpath t u) h,e,add_sub_cancel_left]

variable [LocallyPathConnectedSpace X]

theorem recover (p : Route x y) : integral (s.closed w) p = w.val p := by
  induction p using _root_.Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [integrate (s.closed w) p (s.accumulated w p),_root_.Path.subpath_self,
      _root_.Path.Homotopic.Quotient.mk_refl,w.refl,sub_zero,_root_.Path.subpath_zero_one,w.cast]

include s in
theorem all_characters [PathConnectedSpace X] (φ : FundamentalGroup X x →* Multiplicative G) :
    ∃ c : Cochain X G, ∃ h : Closed c, character h x = φ := by
  let r (z : X) : Route x z := .mk (PathConnectedSpace.somePath x z)
  let a := Weight.ofPaths φ r
  refine ⟨_,s.closed a,MonoidHom.ext fun p => ?_⟩
  change Multiplicative.ofAdd (integral (s.closed a) p.toPath) = _
  rw [s.recover]
  exact congrArg Multiplicative.ofAdd (Weight.ofPaths_loop φ r p.toPath)

end Small

end Jones.Arborescent.Pillow.Geometry.Periods
