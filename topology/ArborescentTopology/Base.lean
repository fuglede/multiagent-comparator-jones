import ArborescentTopology.Foundations
import Proofs.ConwayContinuity

/-!
# The real pillowcase

Use Mathlib's quotient topology on the *same* quotient as the word calculation.
The open projection and the closed orbit relation give a Hausdorff space.
No continuity of a choice of representatives is needed.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open Topology Set

abbrev Plane := Pt ℝ
abbrev Boundary := Sphere ℝ

theorem periods : Strip.Periods ℝ := by
  intro u
  refine ⟨⌊u / 2⌋, ?_, ?_⟩
  · linarith [Int.floor_le (u / 2)]
  · linarith [Int.lt_floor_add_one (u / 2)]

private def orbit : Setoid Plane where
  r := Deck
  iseqv := ⟨fun x => ⟨⟨0, 0⟩, Or.inl (by simp [period])⟩,
    Strip.symm, Strip.trans⟩

theorem proj_eq {x y : Plane} : proj x = proj y ↔ Deck x y :=
  ⟨fun e => Quotient.exact (s := orbit) (a := x) (b := y) e, Quot.sound⟩

theorem projection : IsOpenQuotientMap (proj (R := ℝ)) := by
  have q : IsQuotientMap (proj (R := ℝ)) := isQuotientMap_quot_mk
  refine .of_isOpenMap_isQuotientMap ?_ q
  intro U hU
  apply q.isOpen_preimage.mp
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨x, hx, e⟩
  rcases proj_eq.mp e with ⟨k, rfl | rfl⟩
  · have c : Continuous (fun w : Plane => period w k) := by
      unfold period
      fun_prop
    exact ⟨_, fun y h => ⟨period y k, h, proj_eq.mpr ⟨k, Or.inl rfl⟩⟩,
      hU.preimage c, hx⟩
  · have c : Continuous (fun w : Plane => period (neg w) k) := by
      unfold period neg
      fun_prop
    exact ⟨_, fun y h => ⟨period (neg y) k, h, proj_eq.mpr ⟨k, Or.inr rfl⟩⟩,
      hU.preimage c, hx⟩

private def Lattice (x : Plane) : Prop :=
  x.1 / 2 ∈ range ((↑) : ℤ → ℝ) ∧ x.2 / 2 ∈ range ((↑) : ℤ → ℝ)

private theorem lattice_closed : IsClosed {x | Lattice x} := by
  have h := Int.isClosedEmbedding_coe_real.isClosed_range
  exact (h.preimage (show Continuous (fun x : Plane => x.1 / 2) by fun_prop)).inter
    (h.preimage (show Continuous (fun x : Plane => x.2 / 2) by fun_prop))

private theorem lattice_iff (x y : Plane) :
    Lattice (x - y) ↔ ∃ k, x = period y k := by
  change ((∃ a : ℤ, (a : ℝ) = (x.1 - y.1) / 2) ∧
    (∃ b : ℤ, (b : ℝ) = (x.2 - y.2) / 2)) ↔ _
  constructor
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    refine ⟨⟨a, b⟩, Prod.ext ?_ ?_⟩ <;> simp only [period] <;> linarith
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k.q, by simp only [period]; ring⟩, ⟨k.p, by simp only [period]; ring⟩⟩

theorem closed_orbit : IsClosed {z : Plane × Plane | proj z.1 = proj z.2} := by
  have e : {z : Plane × Plane | proj z.1 = proj z.2} =
      {z : Plane × Plane | Lattice (z.1 - z.2)} ∪
      {z : Plane × Plane | Lattice (z.1 - neg z.2)} := by
    ext z
    simp only [mem_ofPred_eq, mem_union, proj_eq, lattice_iff, Deck, exists_or]
  rw [e]
  exact (lattice_closed.preimage (show Continuous (fun z : Plane × Plane => z.1 - z.2)
    by fun_prop)).union (lattice_closed.preimage
      (show Continuous (fun z : Plane × Plane => z.1 - neg z.2) by unfold neg; fun_prop))

instance boundaryT2 : T2Space Boundary :=
  (t2Space_iff_of_isOpenQuotientMap projection).mpr closed_orbit

end Jones.Arborescent.Pillow.Geometry
