import ArborescentTopology.Companions

/-!
# Vanishing of the first derivative for every oriented single cycle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram.AtOne

open Raw Raw.Moves Raw.Laurent Resolution Flow

theorem constant_wiring (d : Diagram) (f : Flow) (k : d.wires.fits f) :
    constant (bracket d.raw) (d.signedCount f) = signature d.wires := by
  induction d generalizing f with
  | horizontal | vertical => rfl
  | tile i =>
    obtain ⟨⟨a,b⟩,s⟩ := f
    cases i <;> cases a <;> cases b <;> rfl
  | turn d ih =>
    rw [wires,signature_rotate,← ih (pullTurn f) (d.wires.turn_fit _ k).1]
    rfl
  | translate k d ih =>
    exact ih _ (d.wires.translate_fit _ _ _ ‹d.wires.fits f›).1
  | sum d e ih jh =>
    obtain ⟨l,r,_⟩ := d.wires.sum_fit e.wires f k
    rw [raw,bracket,signedCount,compose_constant,ih _ l,jh _ r,wires]
    exact (signature_join _ _ f k).symm

theorem crossing_tangent (i : Bool) (q : Wiring) :
    ∀ f, Companion .x q f →
      closeValue (tangent (bracket (tile i).raw) (crossingSign i f)) (signature q) = 0 := by
  cases i <;> cases q <;> decide

theorem tangent_wiring (d : Diagram) (q : Wiring) (f : Flow) (k : Companion d.wires q f) :
    closeValue (tangent (bracket d.raw) (d.signedCount f)) (signature q) = 0 := by
  induction d generalizing q f with
  | horizontal | vertical => cases q <;> rfl
  | tile i => exact crossing_tangent _ _ _ k
  | turn d ih =>
    change closeValue (tangent (bracket d.raw) (d.signedCount (pullTurn f))).swap _ = 0
    rw [exchange_turn,← signature_rotate]
    exact ih _ _ (rotate_companion _ _ _ k)
  | translate k d ih => exact ih _ _ (translate_companion _ _ _ _ _ ‹Companion d.wires q f›)
  | sum d e ih jh =>
    obtain ⟨l,r⟩ := join_companion d.wires e.wires q f k
    rw [raw,bracket,signedCount,compose_tangent,constant_wiring _ _ l.2.1,
      constant_wiring _ _ r.2.1,distribute,transfer_left,transfer_right,
      ← signature_join _ _ _ l.2.2,← signature_join _ _ _ r.2.2,ih _ _ l,jh _ _ r,add_zero]

theorem normalized_first (d e : Diagram) (h : SingleCycle d e) :
    let p := jones d.raw e.raw (writhe d e)
    total p = 1 ∧ slope p = 0 := by
  let f := d.wires.arrows e.wires
  have k : Companion d.wires e.wires f := ⟨h,Wiring.oriented _ _ h⟩
  have t := reverse_companion _ _ _ k
  dsimp only [writhe]
  rw [close_constant,close_tangent,constant_wiring _ _ k.2.1,constant_wiring _ _ k.2.2,
    signature_close _ _ h,tangent_wiring _ _ _ k,exchange,tangent_wiring _ _ _ t]
  exact ⟨rfl,rfl⟩

theorem polynomial_first (d e : Diagram) (h : SingleCycle d e) :
    total (d.polynomial e) = 1 ∧ slope (d.polynomial e) = 0 := by
  have e' (p : Poly) : total (substitute p) = total p ∧ slope (substitute p) = -4 * slope p := by
    induction p with
    | nil => exact ⟨rfl,rfl⟩
    | cons v p ih =>
      obtain ⟨b,n⟩ := v
      unfold total slope at *
      simp only [substitute,weight,id,ih.1,ih.2]
      exact ⟨True.intro,by ring⟩
  have t := e' (d.polynomial e)
  rw [oriented_expansion d e h] at t
  obtain ⟨u,v⟩ := normalized_first d e h
  exact ⟨t.1.symm.trans u,by omega⟩

end Jones.Arborescent.Pillow.Geometry.Diagram.AtOne
