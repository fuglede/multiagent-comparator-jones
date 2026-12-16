import ArborescentTopology.CommonDivisor

/-!
# Every nonunit determinant yields a nonzero cyclic-coefficient class
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Raw Ball SumBall Raw.Laurent Three

theorem diagram_kernel (d : Diagram) (h : ¬ Primitive d.raw.vec) :
    HasKernel (Piece.diagram d).cover.port := by
  induction d with
  | horizontal => exact (h horizontal_profile.primitive).elim
  | vertical =>
    exact (h (horizontal_profile.marked M.turn ⟨0,0⟩ (by decide)).primitive).elim
  | tile b =>
    have t := (horizontal_profile.marked _ ⟨0,0⟩ (Redraw.twist_det (exponent b))).primitive
    cases b <;> exact (h t).elim
  | turn d ih =>
    have u : ¬ Primitive d.raw.vec :=
      fun z => h ((diagram_profile d z).marked M.turn ⟨0,1⟩ (by decide)).primitive
    exact (ih u).mark (undoMark ⟨M.turn,⟨0,1⟩⟩)
  | translate k d ih =>
    exact (ih h).mark (undoMark ⟨M.one,k⟩)
  | sum d e ih jh =>
    by_cases a : Primitive d.raw.vec
    · by_cases b : Primitive e.raw.vec
      · exact common_kernel (diagram_profile d a) (diagram_profile e b) h
      exact kernel_right (Piece.diagram d).cover (jh b)
    exact kernel_left (Piece.diagram e).cover (ih a)

variable {X : Type} [TopologicalSpace X]
variable {i : Torus → X} {x : V} {n : ℤ}

theorem Cyclic.obstruction (p : Cyclic i x n) (k : Continuous i) (t : ¬ V.UnitVal n) :
    ∃ c : Cochain X (ZMod n.natAbs), Closed c ∧ ¬ Exact c := by
  have v : n.natAbs ≠ 1 := by
    intro e
    apply t
    rcases Int.natAbs_eq n with a|a
    · exact .inl (by rwa [e,Int.natCast_one] at a)
    exact .inr (by rwa [e,Int.natCast_one] at a)
  have := ZMod.nontrivial_iff.mpr v
  obtain ⟨c,h,u⟩ := p.extend (1 : ZMod n.natAbs)
    (by rw [zsmul_eq_mul,mul_one,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natAbs_dvd])
  exact ⟨c,h,u.nonexact k p.primitive one_ne_zero⟩

variable {K : Set RoundThree} (P : Diagram.Presentation K)

theorem pairing_obstruction (t : ¬ V.UnitVal (P.left.raw.vec.pair P.right.raw.vec)) :
    ∃ (n : ℕ) (c : Cochain (Branched.closure P).Space (ZMod n)), Closed c ∧ ¬ Exact c := by
  by_cases a : Primitive P.left.raw.vec
  · by_cases b : Primitive P.right.raw.vec
    · exact ⟨_,(filling_cyclic (diagram_profile P.left a)
        (diagram_profile P.right b)).obstruction (splitting_continuous P) t⟩
    exact filling_kernel (C := (Piece.diagram P.left).cover) (D := (Piece.diagram P.right).cover)
      (.inr (diagram_kernel P.right b))
  exact filling_kernel (C := (Piece.diagram P.left).cover) (D := (Piece.diagram P.right).cover)
    (.inl (diagram_kernel P.left a))

theorem pairing_unit (h : IsConnected K) :
    V.UnitVal (P.left.raw.vec.pair P.right.raw.vec) ↔ V.UnitVal (value P.coefficients) := by
  rcases pairing_value (Diagram.oriented_represents _ _ (P.single h)) with e|e
  · rw [e];rfl
  change _ = -value P.coefficients at e
  rw [e]
  unfold V.UnitVal
  omega

theorem obstruction (h : IsConnected K) (t : ¬ V.UnitVal (value P.coefficients)) :
    ∃ (n : ℕ) (c : Cochain (Branched.closure P).Space (ZMod n)), Closed c ∧ ¬ Exact c :=
  pairing_obstruction P (fun k => t ((pairing_unit P h).mp k))

/-- Absence of additive monodromy. -/
def Vanishes (Y : Type) [TopologicalSpace Y] :=
  ∀ {A : Type} [AddCommGroup A] {c : Cochain Y A}, Closed c → Exact c

theorem unit_iff_vanishes (h : IsConnected K) :
    V.UnitVal (value P.coefficients) ↔ Vanishes (Branched.closure P).Space := by
  refine ⟨fun u => @unit_exact _ P h u,?_⟩
  intro j
  by_contra t
  obtain ⟨_,_,a,b⟩ := obstruction P h t
  exact b (j a)

theorem of_trivial_first [PathConnectedSpace X] [LocallyPathConnectedSpace X] (z : X)
    (h : Subsingleton (First X z)) : Vanishes X := by
  intro G _ c k
  have e : evaluate k z = evaluate (zero_exact (G := G)).closed z :=
    AddMonoidHom.ext fun x => by rw [h.elim x 0,map_zero,map_zero]
  simpa using (same_evaluation k _ z).mpr e

theorem unit_iff_first (h : IsConnected K) (z : (Branched.closure P).Space) :
    V.UnitVal (value P.coefficients) ↔ Subsingleton (First (Branched.closure P).Space z) := by
  obtain ⟨_,u,v⟩ := cover_local P
  exact ⟨fun t => cover_unit P h t z,fun t =>
    (unit_iff_vanishes P h).mpr (of_trivial_first z t)⟩

end Jones.Arborescent.Pillow.Geometry.Periods
