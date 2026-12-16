import ArborescentTopology.Reassociate
import ArborescentTopology.Placed

/-!
# Realize every change of root by an ambient isotopy, keeping the offsets
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open Raw Raw.Moves Ball SumBall

variable {x y z u v : Expr} {A B C : Set Ball}

theorem putTogether (a : Placed join x A) (b : Placed join y B) :
    Placed join (.sum x y) (join A B) :=
  ⟨⟨0, 0⟩, A, B, a, b, (action_id _).symm⟩

theorem expose_sum (a : Placed join (.sum x y) A) (b : Placed join z B) :
    ∃ D E F, Placed join x D ∧ Placed join y E ∧ Placed join z F ∧
      Ambient (numerator A B) (numerator (join D E) F) := by
  obtain ⟨k, D, E, d, e, rfl⟩ := a
  let g := opposite ⟨M.one, k⟩
  have p : g.linearPart = M.one := (opposite_part _).trans (by rfl)
  refine ⟨D, E, applyMap (onSphere g) B, d, e, ?_, transfer _ _ ⟨M.one, k⟩ (by rfl)⟩
  have t := b.translate g.offset
  rw [action, ← p] at t
  exact t

theorem root_motion (p : Root x y u v) (a : Placed join x A) (b : Placed join y B) :
    ∃ D E, Placed join u D ∧ Placed join v E ∧ Ambient (numerator A B) (numerator D E) := by
  induction p generalizing A B with
  | same =>
    exact ⟨A, B, a, b, ⟨⟨fun _ => Homeomorph.refl _, continuous_snd, continuous_snd⟩,
      fun _ => rfl, Set.image_id _⟩⟩
  | swap => exact ⟨B, A, b, a, numerator_swap A B⟩
  | cycle =>
    obtain ⟨D, E, F, d, e, f, h⟩ := expose_sum a b
    exact ⟨_, D, putTogether e f, d, h.trans (SumBall.cycle D E F)⟩
  | turn =>
    obtain ⟨k, D, d, rfl⟩ := a
    let g := opposite ⟨M.turn, k⟩
    have e : g.linearPart = M.turn := (opposite_part _).trans (by rfl)
    refine ⟨D, applyMap (onSphere g) B, d, ⟨g.offset, B, b, ?_⟩,
      transfer _ _ ⟨M.turn, k⟩ (by rfl)⟩
    rw [action, ← e]
  | down =>
    obtain ⟨k, D, d, rfl⟩ := a
    let g := opposite ⟨M.twist 1, k⟩
    have e : g.linearPart = M.twist 1 := (opposite_part _).trans (by rfl)
    refine ⟨D, applyMap (onSphere g) B, d, ⟨g.offset, B, b, ?_⟩,
      transfer _ _ ⟨M.twist 1, k⟩ (by rfl)⟩
    rw [action, ← e]
  | back =>
    obtain ⟨k, D, d, rfl⟩ := a
    let g := opposite ⟨M.twist (-1), k⟩
    have e : g.linearPart = M.twist (-1) := (opposite_part _).trans (by rfl)
    refine ⟨D, applyMap (onSphere g) B, d, ⟨g.offset, B, b, ?_⟩,
      transfer _ _ ⟨M.twist (-1), k⟩ (by rfl)⟩
    rw [action, ← e]
  | thenDo _ _ i j =>
    obtain ⟨D, E, d, e, h⟩ := i a b
    obtain ⟨F, G, f, g, k⟩ := j d e
    exact ⟨F, G, f, g, h.trans k⟩

theorem AllClosures.root (p : Root x y u v) (h : AllClosures join u v) :
    AllClosures join x y := by
  intro A B a b
  obtain ⟨D, E, d, e, k⟩ := root_motion p a b
  exact (k.transport round).trans (h D E d e)

theorem AllClosures.of_sum
    (h : ∀ D E F, Placed join x D → Placed join y E → Placed join z F →
      Unknotted (round '' numerator (join D E) F)) :
    AllClosures join (.sum x y) z := by
  intro A B a b
  obtain ⟨D, E, F, d, e, f, k⟩ := expose_sum a b
  exact (k.transport round).trans (h D E F d e f)

end Jones.Arborescent.Pillow.Geometry.Three
