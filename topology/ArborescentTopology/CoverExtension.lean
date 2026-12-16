import ArborescentTopology.ExtendSewn

/-!
# Local extension on the solid tori, intermediate covers and closed covers
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Patch
attribute [local instance] Branched.two_pos

theorem interval_extension : LocalExtension I :=
  real_extension.retract (p := Set.projIcc 0 1 zero_le_one) continuous_projIcc
    continuous_subtype_val (fun t => Set.projIcc_of_mem _ t.prop)

theorem angle_extension : LocalExtension Angle := by
  intro a
  obtain ⟨t,rfl⟩ := phase_quotient.surjective a
  let h := circle_cover.isLocalHomeomorph
  let q := h.localInverseAt t
  exact real_extension.section_at phase_quotient.continuous
    (q.open_source.mem_nhds h.apply_self_mem_localInverseAt_source)
    q.continuousOn (fun _ z => h.apply_localInverseAt_of_mem z)

theorem diamond_extension : LocalExtension Diamond := by
  let d (z : Plane) := max 1 (SumBall.norm z)
  have a (z) : 0 < d z := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have c : Continuous d := by unfold d SumBall.norm; fun_prop
  let p (z : Plane) : Diamond := ⟨(z.1/d z,z.2/d z),by
    simp only [abs_div,abs_of_pos (a z),← mul_div_assoc,← add_div]
    rw [div_le_iff₀ (a z)]
    have t : SumBall.norm z ≤ d z := le_max_right _ _
    unfold SumBall.norm at t
    linarith⟩
  have b : Continuous p := by
    apply Continuous.subtype_mk
    exact (continuous_fst.div c (fun z => (a z).ne')).prodMk
      (continuous_snd.div c (fun z => (a z).ne'))
  apply (real_extension.prod real_extension).retract b continuous_subtype_val
  intro z
  exact Subtype.ext (by simp [p,d,max_eq_left (SumBall.norm_bounds z).2])

theorem solid_extension : LocalExtension Solid := diamond_extension.prod angle_extension
theorem torus_extension : LocalExtension Torus := angle_extension.prod angle_extension
theorem tube_extension : LocalExtension Tube := interval_extension.prod angle_extension

variable {A B : Set Ball} {U : Piece A} {Q : Piece B}

theorem extend_mark (m : M) (k : V) (t : m.det = 1) (p : LocalExtension U.X) :
    LocalExtension (U.mark m k t).X := p

theorem extend_move (h : Ball.Relative A B) (p : LocalExtension U.X) :
    LocalExtension (U.move h).X := p

theorem extend_sum (p : LocalExtension U.X) (q : LocalExtension Q.X) :
    LocalExtension (U.sum Q).X :=
  cover_extension (attach_match U.cover Q.cover) p q tube_extension

theorem diagram_extension (d : Diagram) : LocalExtension (Piece.diagram d).X := by
  induction d with
  | horizontal | vertical | tile _ => exact solid_extension
  | turn _ i | translate _ _ i => exact i
  | sum d e i j => exact extend_sum (U := Piece.diagram d) (Q := Piece.diagram e) i j

theorem closure_extension {K : Set Three.RoundThree} (P : Diagram.Presentation K) :
    LocalExtension (closure P).Space :=
  cover_extension (filling_match _ _) (diagram_extension P.left)
    (diagram_extension P.right) torus_extension

end Jones.Arborescent.Pillow.Geometry.Periods
