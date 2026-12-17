import ArborescentTopology.BridgeLayer

/-!
# Continuous transport of both sheets from the middle graph up to the branch values
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball Graph Patch
attribute [local irreducible] Ball.pt hem

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
    {r : W → RoundThree} {τ : W → W}

namespace Layer

variable (L : Layer K) (h : BranchMap r τ K)

variable [CompactSpace W] [T2Space W]

structure Travel (L : Layer K) (r : W → RoundThree) where
  go : I × L.Mid r → W
  cont : Continuous go
  over : ∀ t u, r (go (t,u)) = L.run (t,u.val.1)
  mid : ∀ u, go (half,u) = u.val.2

omit [CompactSpace W] [T2Space W] in
theorem branch_unique (h : BranchMap r τ K) {x y : W} (a : r x ∈ K) (e : r y = r x) :
    y = x := by
  have t := (h.orbit _ _).mp e
  rwa [(h.fixed x).mp a,or_self] at t

include h in
theorem travel : Nonempty (Travel L r) := by
  let f (z : I × L.Mid r) := L.run (z.1,z.2.val.1)
  have c : Continuous f := L.cont.comp (continuous_fst.prodMk continuous_snd.subtype_val.fst)
  let U := f ⁻¹' Kᶜ
  let point (z : I × U) := L.run (toward z.1 z.2.val.1,z.2.val.2.val.1)
  have v : Continuous point :=
    L.cont.comp ((toward_cont.comp (continuous_fst.prodMk continuous_snd.subtype_val.fst)).prodMk
      continuous_snd.subtype_val.snd.subtype_val.fst)
  have n (z : I × U) : point z ∈ Kᶜ := L.toward_away z.2.prop _
  let H : C(I × U,↥(Kᶜ)) := ⟨_,v.subtype_mk n⟩
  have e (z : U) : point (0,z) = r z.val.2.val.2 := by
    unfold point
    rw [toward_start]
    exact z.val.2.prop.symm
  let start : C(U,↥(r ⁻¹' Kᶜ)) :=
    ⟨_,continuous_subtype_val.snd.subtype_val.snd.subtype_mk
      (fun z => show r z.val.2.val.2 ∈ Kᶜ from e z ▸ n (0,z))⟩
  have j (z) : H (0,z) = Kᶜ.restrictPreimage r (start z) := Subtype.ext (e z)
  let G := h.complement.liftHomotopy H start j
  have g : Kᶜ.restrictPreimage r ∘ G = H := h.complement.liftHomotopy_lifts H start j
  let m (z : U) := (G (1,z)).val
  have b : Continuous m := (G.continuous.comp (continuous_const.prodMk continuous_id)).subtype_val
  have k (z : U) : r (m z) = f z.val := by
    have q : r (m z) = point (1,z) := congrArg Subtype.val (congrFun g (1,z))
    rw [q]
    unfold point
    rw [toward_end]
  obtain ⟨q,a,w,d⟩ := prescribed_lift h c b k
  refine ⟨q,a,fun t z => w (t,z),fun u => ?_⟩
  by_cases t : f (half,u) ∈ K
  · exact branch_unique h (u.prop.symm ▸ t) ((w _).trans u.prop.symm)
  let z : U := ⟨(half,u),t⟩
  have eq : (fun s : I => G (s,z)) = fun _ => start z := by
    apply h.complement.eq_of_comp_eq
      (G.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const _ (0:I)
      (h.complement.liftHomotopy_zero H start j z)
    funext s
    apply Subtype.ext
    have l := congrArg Subtype.val (congrFun g (s,z))
    change r (G (s,z)).val = point (s,z) at l
    change r (G (s,z)).val = r u.val.2
    rw [l,u.prop]
    change L.run (toward s half,_) = _
    rw [toward_mid]
  exact (d z).trans (congrArg Subtype.val (congrFun eq 1))

end Layer

end Jones.Arborescent.Pillow.Geometry.Comparison
