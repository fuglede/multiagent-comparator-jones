import ArborescentTopology.Crossing
import ArborescentTopology.FromJones

/-!
# Each shear in the shortening theorem has a one-crossing collar

The vertical arcs of the cylinder are carried to the tracks computed
in `Crossing`. A word is composed out of these collars, quarter turns
and the compensating half turns. This measures the local contributions
of the displayed boxes, before projecting the rest of the diagram.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open Topology unitInterval

namespace Patch

attribute [local irreducible] motion

private theorem signed_continuous (inv : Bool) :
    Continuous (fun t : I => Disk.side inv (t : ℝ)) := by
  cases inv <;> simp only [Disk.side, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

def braid (inv : Bool) : (I × Boundary) ≃ₜ (I × Boundary) where
  toFun z := (z.1, motion (Disk.side inv (z.1 : ℝ)) z.2)
  invFun z := (z.1, motion (-Disk.side inv (z.1 : ℝ)) z.2)
  left_inv z := by simp only [motion_add, neg_add_cancel, motion_zero]
  right_inv z := by simp only [motion_add, add_neg_cancel, motion_zero]
  continuous_toFun := continuous_fst.prodMk (motion_continuous (signed_continuous inv))
  continuous_invFun := continuous_fst.prodMk (motion_continuous (signed_continuous inv).neg)

/-- A single collar including its marked tracks, the unique projected
double point, and the two distinct affine branches there. -/
def Single (f : Boundary → Boundary) : Prop :=
  ∃ (inv : Bool) (e : (I × Boundary) ≃ₜ (I × Boundary)),
    (∀ p, e (0, p) = (0, p) ∧ e (1, p) = (1, f p)) ∧
    (∀ t p, p ∉ region → e (t, p) = (t, p)) ∧
    (∀ t b, e (t, mark (false, b)) = (t, mark (false, b)) ∧
      e (t, mark (true, b)) = (t, embed (track inv b t))) ∧
    (∀ b, IsEmbedding (arc inv b)) ∧
    (∀ t s, arc inv false t ≠ arc inv true s) ∧
    (∀ t s, diagram (arc inv false t) = diagram (arc inv true s) ↔ t = half ∧ s = half) ∧
    ∀ t : I, 1/4 < (t : ℝ) → (t : ℝ) < 3/4 →
      arc inv false t = (((2/3 : ℝ) * (1 - 2 * (t : ℝ)), Disk.side inv (1/3 : ℝ)), (t : ℝ)) ∧
      arc inv true t = (((2/3 : ℝ) * (2 * (t : ℝ) - 1), -Disk.side inv (1/3 : ℝ)), (t : ℝ))

theorem single (inv : Bool) : Single (Strip.twist periods inv 1) := by
  refine ⟨inv, braid inv, ?_, ?_, ?_, arc_embedding inv, disjoint_arcs inv,
    crossing_unique inv, linear_crossing inv⟩
  · intro p
    have z : Disk.side inv ((0 : I) : ℝ) = 0 := by cases inv <;> simp [Disk.side]
    refine ⟨Prod.ext rfl (show motion _ p = p by rw [z, motion_zero]), ?_⟩
    cases inv
    · exact Prod.ext rfl (ambient_ends p).2.1
    · exact Prod.ext rfl (ambient_ends p).2.2
  · exact fun _ _ h => Prod.ext rfl (motion_outside _ h)
  · intro t b
    have h : mark (false, b) ∉ region := by
      change proj ((0 : ℝ), (bit b : ℝ)) ∉ region
      rw [region_iff ⟨le_rfl, zero_le_one⟩]
      norm_num
    exact ⟨Prod.ext rfl (motion_outside _ h), Prod.ext rfl (track_motion inv b t).symm⟩

end Patch

/-- Only the twist constructor incurs a cost. Its premise demands the
geometric crossing certificate, including the attaching map. -/
inductive Steps : (Boundary → Boundary) → ℕ → Prop
  | start : Steps id 0
  | quarter : Steps (Path.aff .S) 0
  | reverseQuarter : Steps (Path.aff (.rev .S)) 0
  | flip (k : Bool × Bool) : Steps (Path.flip (M.translation k)) 0
  | twist {f} (h : Patch.Single f) : Steps f 1
  | compose {f g m n} (u : Steps f m) (v : Steps g n) : Steps (f ∘ g) (m + n)

theorem word_steps (w : M.Word) (inv : Bool) :
    Steps (Path.act periods 1 w inv) w.cost := by
  induction w generalizing inv with
  | empty => exact .start
  | S => cases inv; exact .quarter; exact .reverseQuarter
  | T => exact .twist (Patch.single inv)
  | rev w ih => exact ih (!inv)
  | cat u v x y =>
    cases inv
    · exact .compose (x false) (y false)
    · rw [M.Word.cost, Nat.add_comm]
      exact .compose (y true) (x true)

theorem drawing_steps (d : M.Drawing) : Steps (Path.drawing periods 1 d) d.word.cost := by
  have h := Steps.compose (.flip d.halfTurn) (word_steps d.word false)
  rw [Nat.zero_add] at h
  exact h

def Drawn (l : List Box) :=
  ∀ i : Fin l.length, Steps (fun p => (Box.after l.get (i, p)).2) (l.get i).replacement.word.cost

theorem drawn_all (l : List Box) : Drawn l := fun i => drawing_steps (l.get i).replacement

open Jones.Arborescent.Tree Assembly Raw Raw.Laurent

theorem marked_bound {x y : Expr} {v : Poly} {w : ℤ} (r : Represents x y w v)
    (u : V.UnitVal (value v)) (ρ : Marks) :
    ∃ b, ∃ p : Picture b, Trace ρ x y p ∧ b.score.curvature = curvature v ∧
      LMO.connected b = (b.score.level : Rat) ∧
      ∃ l, Attached p l ∧ Preserved l ∧ Drawn l ∧ 0 ≤ cost l ∧ cost l ≤ b.score.cost ∧
        2 * cost l ≤ 63 * b.score.level ∧ 24 * cost l ≤ 5 * curvature v ∧
        (24 * cost l = 5 * curvature v → Connector.sharp b) ∧
        ∃ m, Attached (Stability.reduce p) m ∧ Preserved m ∧ Drawn m ∧
          4 * cost m ≤ 5 * (curvature v - 48 * b.score.level) ∧
          4 * cost m ≤ 5 * curvature v - 24 * cost l := by
  obtain ⟨b, p, h, k, f, _, _, l, a, g, z, t, i, j, s, m, e, q, _, v₁, v₂⟩ :=
    from_jones r u ρ
  exact ⟨b, p, h, k, f, l, a, g, drawn_all l, z, t, i, j, s,
    m, e, q, drawn_all m, v₁, v₂⟩

end Jones.Arborescent.Pillow.Geometry
