import ArborescentTopology.AffineLoops

/-!
# Applying the affine obstruction to a fundamental group representation
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Holonomy
open Periods (pull Cochain Route)

variable {K : Set RoundThree} {n : ℕ}

namespace Vertical

open Module Patch

variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]

theorem based_system (o : X) (m : FundamentalGroup X o →* G) :
    ∃ w : System X G, ∀ p : Route o o, w.val p = m (.of p) := by
  classical
  let f (z : X) (h : Joined o z) : Route o z := .mk h.somePath
  let s (z : X) (h : Joined o z) := (f o (Joined.refl o)).symm.trans (f z h)
  let d {x y : X} (p : Route x y) (a : Joined o x) (b : Joined o y) :
      FundamentalGroup X o := .of (((s x a).trans p).trans (s y b).symm)
  let w {x y : X} (p : Route x y) : G :=
    if a : Joined o x then if b : Joined o y then m (d p a b) else 1 else 1
  refine ⟨⟨w,?_⟩,?_⟩
  · intro x y z p q
    have r {i j : X} (u : Route i j) : Joined o i ↔ Joined o j := by
      induction u using _root_.Path.Homotopic.Quotient.ind with
      | mk u => exact ⟨fun h => h.trans ⟨u⟩,fun h => h.trans ⟨u.symm⟩⟩
    by_cases h : Joined o x
    · have a := (r p).mp h
      have b := (r q).mp a
      simp only [w,dite_eq_left h,dite_eq_left a,dite_eq_left b,← map_mul]
      apply congrArg m
      change FundamentalGroup.fromPath _ = FundamentalGroup.fromPath _
      apply congrArg FundamentalGroup.fromPath
      change _ = (((s x h).trans p).trans (s y a).symm).trans
        (((s y a).trans q).trans (s z b).symm)
      simp only [_root_.Path.Homotopic.Quotient.trans_assoc]
      rw [← _root_.Path.Homotopic.Quotient.trans_assoc (s y a).symm (s y a),
        _root_.Path.Homotopic.Quotient.symm_trans,_root_.Path.Homotopic.Quotient.refl_trans]
    have a := (r p).not.mp h
    simp [w,h,a]
  intro p
  have t : s o (Joined.refl o) = .refl o := _root_.Path.Homotopic.Quotient.symm_trans _
  change w p = _
  simp only [w,dite_eq_left (Joined.refl o),d,t,_root_.Path.Homotopic.Quotient.refl_trans,
    show (_root_.Path.Homotopic.Quotient.refl o).symm = .refl o by rfl,
    _root_.Path.Homotopic.Quotient.trans_refl]

abbrev Outside (K : Set RoundThree) := ↥(Kᶜ : Set RoundThree)

theorem complement_contracts (h : IsClosed K) : Alexander.Contracts (Outside K) := by
  have := round_manifold.compact
  exact Alexander.lift_contracts h.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    round_manifold.extension.shrink

theorem of_system (h : IsClosed K) (w : System (Outside K) (Motion T)) (x : Outside K)
    (b : Motion.Full (Set.range (fun p : Route x x => w.val p))) : Represents K T := by
  have a := complement_contracts h
  have := a.local_paths
  obtain ⟨s⟩ := a.small_loops
  obtain ⟨d,r,t⟩ := extend_flat h.isOpen_compl.isOpenEmbedding_subtypeVal (w.flat s)
  refine ⟨d,fun y l => t ⟨y,l⟩,?_⟩
  rintro H ⟨f,u⟩
  apply full_conjugate b (f x.val)⁻¹
  rintro _ ⟨p,rfl⟩
  rw [inv_inv,mul_assoc]
  apply contains_loops H w s (f ∘ Subtype.val) _ x p
  intro y
  filter_upwards [continuous_subtype_val.continuousAt.eventually (u y.val y.prop)] with z k
  rw [← r]
  exact k

theorem of_group (h : IsClosed K) {x : Outside K}
    (m : FundamentalGroup (Outside K) x →* Motion T) (b : Motion.Full (Set.range m)) :
    Represents K T := by
  obtain ⟨w,u⟩ := based_system x m
  apply of_system h w x
  apply b.mono
  rintro _ ⟨p,rfl⟩
  exact ⟨p.toPath,u _⟩

end Vertical

end Jones.Arborescent.Pillow.Geometry.Screen
