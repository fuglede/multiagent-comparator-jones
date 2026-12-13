import Proofs.FourStrandColorSpecialization
import Proofs.FourStrandEndPowers

/-!
Coloring equations for a three-braid, a last-generator power and
a second three-braid. The factorization works at singular parameters.
-/

namespace Jones.TL₄.ColorSpecialization

open Lean.Grind Exchange MiddlePowers

variable {K : Type} [CommRing K]

theorem append (t ti : K) (g h : BraidWord 3) (u : Fin 4 → K) :
    linearColorWord t ti (g ++ h) u = linearColorWord t ti h (linearColorWord t ti g u) := by
  induction g generalizing u with
  | nil => rfl
  | cons c g ih => rw [List.cons_append, linearColorWord, linearColorWord, ih]

theorem same_action (t ti : K) (g h : BraidWord 3)
    (eq : ∀ u, linearColorWord t ti g u = linearColorWord t ti h u) :
    linearColorFixedDeterminant t ti g = linearColorFixedDeterminant t ti h := by
  have a : linearColorFixedMatrix t ti g = linearColorFixedMatrix t ti h := by
    funext j k
    simp only [linearColorFixedMatrix, eq]
  exact congrArg det a

private structure State (R : Type) where
  x : R
  y : R
  z : R
  last : R

private def diffs (u : Fin 4 → K) : State K :=
  ⟨u 0-u 1,u 1-u 2,u 2-u 3,u 3⟩

private def advance (b : Block K) (s : State K) : State K :=
  ⟨b.a*s.x+b.c*s.y, b.b*s.x+b.d*s.y, b.x*s.x+b.y*s.y+s.z, s.last⟩

private def twist (t k : K) (s : State K) : State K :=
  ⟨s.x, s.y+t*k*s.z, s.z-(1+t)*k*s.z, s.last+k*s.z⟩

private theorem pieces (t ti : K) (g : BraidWord 2) (u : Fin 4 → K) :
    diffs (linearColorWord t ti (g.map Crossing.widen) u) = advance (block t ti g) (diffs u) := by
  induction g generalizing u with
  | nil => simp only [List.map_nil, linearColorWord, block, advance, diffs, State.mk.injEq]; grind only
  | cons c g ih =>
    rw [List.map_cons, linearColorWord, ih, block]
    obtain ⟨i,s⟩ := c
    have idx : i = 0 ∨ i = 1 := by omega
    rcases idx with rfl | rfl <;> cases s <;>
      simp [advance, step, diffs, linearColorCrossing, Crossing.widen,
        Fin.castSucc, Fin.succ, Fin.castAdd] <;> grind only

private theorem twist_action (t ti : K) (inv : t*ti = 1) (l : List Sign) (u : Fin 4 → K) :
    diffs (linearColorWord t ti (run 2 l) u) = twist t (coeff t ti l) (diffs u) := by
  induction l generalizing u with
  | nil => simp only [run, List.map_nil, linearColorWord, twist, coeff, diffs, State.mk.injEq]; grind only
  | cons s l ih =>
    rw [show run 2 (s::l) = ⟨2,s⟩ :: run 2 l from rfl, linearColorWord, ih]
    cases s <;>
      simp [twist, coeff, diffs, linearColorCrossing, Fin.castSucc, Fin.succ, Fin.castAdd] <;>
      grind only

theorem silent_run (t ti : K) (inv : t*ti = 1) (l : List Sign) (z : coeff t ti l = 0)
    (u : Fin 4 → K) : linearColorWord t ti (run 2 l) u = u := by
  have eq := twist_action t ti inv l u
  rw [z] at eq
  simp only [twist, diffs, State.mk.injEq] at eq
  funext j
  have idx : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases idx with rfl | rfl | rfl | rfl <;> grind only

def single (g h : BraidWord 2) (n : List Sign) : BraidWord 3 :=
  g.map Crossing.widen ++ (run 2 n ++ h.map Crossing.widen)

private def entries (m : Block K) (t k d e x y : K) (i j : Fin 3) :=
  let v := supported j (1 : K)
  let r := k*(x*v 0+y*v 1+v 2)
  if i = 0 then r else if i = 1 then v 1-(m.b*v 0+m.d*v 1)-t*d*r else
  -(m.x*v 0+m.y*v 1)+(1+t-t*e)*r

private theorem entry_single (t ti : K) (inv : t*ti = 1) (g h : BraidWord 2) (l : List Sign) :
    linearColorFixedMatrix t ti (single g h l) =
      entries (block t ti (g ++ h)) t (coeff t ti l) (block t ti h).d (block t ti h).y
        (block t ti g).x (block t ti g).y := by
  funext i j
  let u := colorsFromDifferences (supported j (1 : K))
  let v := supported j (1 : K)
  have init : diffs u = ⟨v 0,v 1,v 2,0⟩ := by
    simp [diffs,u,v,colorsFromDifferences]
    grind only
  have orig := pieces t ti (g ++ h) u
  rw [List.map_append, append, pieces, pieces, init] at orig
  have out : diffs (linearColorWord t ti (single g h l) u) =
      advance (block t ti h) (twist t (coeff t ti l)
        (advance (block t ti g) ⟨v 0,v 1,v 2,0⟩)) := by
    rw [single, append, append, pieces, twist_action t ti inv, pieces, init]
  have result := congrArg State.last out
  have second := congrArg State.y out
  have third := congrArg State.z out
  have sy := congrArg State.y orig
  have sz := congrArg State.z orig
  dsimp only [diffs,advance,twist,u,v] at sy sz result second third
  clear orig out inv init
  rcases fin_three i with rfl | rfl | rfl
  · simp [linearColorFixedMatrix, entries, result]
    grind only
  · clear sz result third
    simp [linearColorFixedMatrix, entries, colorDifferences, Fin.castSucc, Fin.succ, Fin.castAdd]
    rw [second, ← sy]
    grind only
  · clear sy result second
    simp [linearColorFixedMatrix, entries, colorDifferences, Fin.castSucc, Fin.succ, Fin.castAdd]
    rw [third]
    grind only

private theorem cancel_rows (m : Block K) (t k d e x y : K) :
    det (entries m t k d e x y) = k*(m.b*m.y+(1-m.d)*m.x) := by
  simp [entries,det,supported]
  grind only

/-- The factor 1+t+t² is kept on the left. No division in the coefficient ring is needed. -/
theorem single_det (t ti : K) (inv : t*ti = 1) (g h : BraidWord 2) (l : List Sign) :
    let m := block t ti (g ++ h)
    (1+t+t*t)*linearColorFixedDeterminant t ti (single g h l) =
      coeff t ti l * (1-m.trace+(m.a*m.d-m.b*m.c)) := by
  change (1+t+t*t)*det (linearColorFixedMatrix t ti (single g h l)) = _
  rw [entry_single t ti inv, cancel_rows]
  obtain ⟨a,c⟩ := fixed t ti inv (g ++ h)
  dsimp only [Block.trace]
  grind only

end Jones.TL₄.ColorSpecialization
