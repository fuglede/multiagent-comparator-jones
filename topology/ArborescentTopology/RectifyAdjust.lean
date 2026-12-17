import ArborescentTopology.RectifyShrink

/-!
# Continuous descent of the scaled displacement to the torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Sampling.Cabling
open scoped Classical

namespace Rectify

variable {e h : Torus ≃ₜ Torus} {f g : Torus → Torus} {A B : M}

variable {H K : Plane ≃ₜ Plane} {x y : Plane} {t : I}

structure Adjust (H : Plane ≃ₜ Plane) (d : I × Torus → Plane) : Prop where
  cont : Continuous d
  fixed : ∀ p ∈ fixedPart, d p = 0
  patch : ∀ t : I, ∀ x ∈ cell, d (t,wrap (t.val • x)) = correction H t x

theorem Framed.adjust (p : Framed H) : ∃ d, Adjust H d := by
  let : CompactSpace cell := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let : CompactSpace fixedPart := isCompact_iff_compactSpace.mp fixed_closed.isCompact
  let Y := fixedPart ⊕ (I × cell)
  let a : Y → I × Torus := Sum.elim Subtype.val (fun y => (y.1,wrap (y.1.val • y.2.val)))
  let b : Y → Plane := Sum.elim (fun _ => 0) (fun y => correction H y.1 y.2.val)
  have l : Function.Surjective a := by
    rintro ⟨t,z⟩
    by_cases h : z ∈ patchAt t
    · obtain ⟨x,g,rfl⟩ := h
      obtain ⟨v,j,rfl⟩ := unscale g
      exact ⟨.inr (t,⟨v,core_cell j⟩),rfl⟩
    exact ⟨.inl ⟨(t,z),h⟩,rfl⟩
  have c : Continuous a := continuous_sum_dom.mpr ⟨continuous_subtype_val,
    continuous_fst.prodMk (wrap_quotient.continuous.comp (by fun_prop))⟩
  have q : Continuous b := continuous_sum_dom.mpr ⟨continuous_const,by
    change Continuous (fun z : I × cell => correction H z.1 z.2.val)
    unfold correction
    fun_prop⟩
  have v : ∀ i j, a i = a j → b i = b j := by
    rintro (x|⟨t,y⟩) (k|⟨s,w⟩) g
    · rfl
    · exact (correction_zero p w.prop (t:=s) (show a (.inr (s,w)) ∈ fixedPart from
        g ▸ (show a (.inl x) ∈ fixedPart from x.prop))).symm
    · exact correction_zero p y.prop (t:=t) (show a (.inr (t,y)) ∈ fixedPart from
        g.symm ▸ (show a (.inl k) ∈ fixedPart from k.prop))
    have r : t = s := congrArg Prod.fst g
    subst s
    exact correction_match p y.prop w.prop (t:=t) (congrArg Prod.snd g)
  obtain ⟨d,u,k⟩ := Graph.factor (IsQuotientMap.of_surjective_continuous l c) q v
  exact ⟨d,u,fun _ h => k (.inl ⟨_,h⟩),fun t _ h => k (.inr (t,⟨_,h⟩))⟩

end Rectify

end Jones.Arborescent.Pillow.Geometry.Screen
