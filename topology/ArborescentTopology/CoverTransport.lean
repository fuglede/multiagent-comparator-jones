import ArborescentTopology.UnitObstruction

/-!
# First groups and the unit determinant under changes of presentation
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

attribute [local instance] Branched.two_pos

open Raw.Laurent Three Charts

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {i : Torus → X} {v : V} {n : ℤ}

theorem pull_inverse {G : Type} (f : X ≃ₜ Y) (c : Cochain Y G) :
    pull (pull c f) f.symm = c := by funext a b;simp [pull]

theorem Vanishes.transfer (u : Vanishes X) (f : X ≃ₜ Y) : Vanishes Y := by
  intro G _ c h
  have t := (u (h.pullback f.continuous)).pullback f.symm.continuous
  simpa only [pull_inverse] using t

theorem Cyclic.transfer (p : Cyclic i v n) (f : X ≃ₜ Y) : Cyclic (f ∘ i) v n where
  primitive := p.primitive
  restrict t := by
    obtain ⟨a,u,w,z⟩ := p.restrict (t.pullback f.continuous)
    refine ⟨a,u,w,fun e => ?_⟩
    simpa only [pull_inverse] using (z e).pullback f.symm.continuous
  extend a e := by
    obtain ⟨c,h,t⟩ := p.extend a e
    refine ⟨_,h.pullback f.symm.continuous,?_⟩
    unfold Traces
    rw [show pull (pull c f.symm) (f ∘ i) = pull c i by funext _ _;simp [pull]]
    exact t

variable {K L : Set RoundThree} (P : Diagram.Presentation K)
variable [CompactSpace X] [T2Space X]

theorem total_first (h : IsConnected K) (l : Primitive P.left.raw.vec)
    (r : Primitive P.right.raw.vec) (f : (Branched.closure P).Space ≃ₜ X) (x : X) :
    Nonempty (First X x ≃+ ZMod (value P.coefficients).natAbs) := by
  have := closure_connected P
  have := f.surjective.connectedSpace f.continuous
  have a := (closure_extension P).retract f.continuous f.symm.continuous f.apply_symm_apply
  exact ((diagram_cyclic P h l r).transfer f).first
    (f.continuous.comp (splitting_continuous P)) a x

theorem total_unit_iff (h : IsConnected K) (f : (Branched.closure P).Space ≃ₜ X) (x : X) :
    V.UnitVal (value P.coefficients) ↔ Subsingleton (First X x) := by
  constructor
  · intro u
    obtain ⟨l,r⟩ := unit_columns P h u
    obtain ⟨e⟩ := total_first P h l r f x
    have := ZMod.subsingleton_iff.mpr (show (value P.coefficients).natAbs = 1 by
      rcases u with t|t <;> rw [t] <;> rfl)
    exact e.injective.subsingleton
  intro a
  obtain ⟨_,u,v⟩ := cover_local P
  have := f.locallyPathConnectedSpace
  have := f.pathConnectedSpace
  exact (unit_iff_vanishes P h).mpr (Vanishes.transfer (of_trivial_first x a) f.symm)

theorem standard_unit_iff (h : IsConnected K) {q : X → RoundThree} {τ : X → X}
    (j : BranchMap q τ K) (a : Standard τ) (x : X) :
    V.UnitVal (value P.coefficients) ↔
      Subsingleton (Group.Abelianization (FundamentalGroup X x)) := by
  obtain ⟨e⟩ := Comparison.presented P j a (Screen.ambient_refl _)
  rw [total_unit_iff P h e.symm x]
  exact ⟨fun s => ⟨fun y z => congrArg Additive.toMul (s.elim (.ofMul y) (.ofMul z))⟩,
    fun s => ⟨fun y z => congrArg Additive.ofMul (s.elim y.toMul z.toMul)⟩⟩

theorem unit_invariant (Q : Diagram.Presentation L) (h : IsConnected K) (k : IsConnected L)
    (e : (Branched.closure P).Space ≃ₜ (Branched.closure Q).Space) :
    V.UnitVal (value P.coefficients) ↔ V.UnitVal (value Q.coefficients) := by
  rw [unit_iff_vanishes P h,unit_iff_vanishes Q k]
  exact ⟨fun u => u.transfer e,fun u => u.transfer e.symm⟩

theorem determinant_invariant (Q : Diagram.Presentation L) (h : IsConnected K) (k : IsConnected L)
    (e : (Branched.closure P).Space ≃ₜ (Branched.closure Q).Space)
    (a : Primitive P.left.raw.vec) (b : Primitive P.right.raw.vec)
    (c : Primitive Q.left.raw.vec) (d : Primitive Q.right.raw.vec) :
    (value P.coefficients).natAbs = (value Q.coefficients).natAbs := by
  obtain ⟨x⟩ := (closure_connected Q).toNonempty
  obtain ⟨f⟩ := total_first P h a b e x
  obtain ⟨g⟩ := cover_first Q k c d x
  simpa only [Nat.card_zmod] using Nat.card_congr (f.symm.trans g).toEquiv

theorem unit_isotopic (Q : Diagram.Presentation L) (h : IsConnected K) (t : Ambient K L) :
    V.UnitVal (value P.coefficients) ↔ V.UnitVal (value Q.coefficients) := by
  obtain ⟨e⟩ := Comparison.isotopic P Q t
  obtain ⟨H,_,rfl⟩ := t
  exact unit_invariant P Q h (h.image _ (H.atTime 1).continuous.continuousOn) e

end Jones.Arborescent.Pillow.Geometry.Periods
