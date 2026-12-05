import Proofs.BarNatanDifferential
import Proofs.StabilizationSmoothing

/-! Right Markov stabilization in the idempotent coloring basis. -/

namespace Jones.Khovanov.StabilizationColors

open ComponentGraph ConcreteCube ResolutionComponents ChainBasis BarNatanColoring
open CutPermutation (Coloring)
open BarNatan Pivot
open Linearization (sum sum_append sum_cons sum_nil sum_and_left sum_congr)

variable {n : Nat}

/-- The word in the defining right Markov stabilization. -/
def rightWord (w : BraidWord n) (sign : Sign) : BraidWord (n+1) :=
  w.map Crossing.widen ++ [⟨Fin.last n, sign⟩]

@[simp] theorem rightWord_length (w : BraidWord n) (sign : Sign) :
    (rightWord w sign).length = w.length + 1 := by simp [rightWord]

def oldIndex (w : BraidWord n) (sign : Sign) (i : Fin w.length) : Fin (rightWord w sign).length :=
  ⟨i.val, by simp; omega⟩

def lastIndex (w : BraidWord n) (sign : Sign) : Fin (rightWord w sign).length :=
  ⟨w.length, by simp⟩

private theorem newIndex_cases (w : BraidWord n) (sign : Sign) (j : Fin (rightWord w sign).length) :
    j = lastIndex w sign ∨ ∃ i, j = oldIndex w sign i := by
  have hj : j.val < w.length + 1 := by simpa using j.isLt
  by_cases eq : j.val = w.length
  · exact .inl (Fin.ext eq)
  · exact .inr ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩

private theorem rightWord_old (w : BraidWord n) (sign : Sign) (i : Fin w.length) :
    (rightWord w sign)[(oldIndex w sign i).val] = w[i.val].widen := by
  simp [rightWord, oldIndex, List.getElem_append_left, i.isLt]

private theorem rightWord_last (w : BraidWord n) (sign : Sign) :
    (rightWord w sign)[(lastIndex w sign).val] = ⟨Fin.last n, sign⟩ := by
  simp [rightWord, lastIndex, List.getElem_append_right]

def cupBit (sign : Sign) (cup : Bool) : Bool :=
  match sign with | .positive => cup | .negative => !cup

@[simp] private theorem cupBit_twice (sign : Sign) (cup : Bool) :
    cupBit sign (cupBit sign cup) = cup := by cases sign <;> simp [cupBit]

private def extendBits (w : BraidWord n) (sign : Sign) (bits : Fin w.length → Bool) (cup : Bool) :
    Fin (rightWord w sign).length → Bool := fun i =>
  if h : i.val < w.length then bits ⟨i.val,h⟩ else cupBit sign cup

@[simp] private theorem extendBits_old (w : BraidWord n) (sign : Sign) (bits : Fin w.length → Bool)
    (cup : Bool) (i : Fin w.length) : extendBits w sign bits cup (oldIndex w sign i) = bits i := by
  unfold extendBits
  exact dite_eq_left i.isLt

@[simp] private theorem extendBits_last (w : BraidWord n) (sign : Sign) (bits : Fin w.length → Bool)
    (cup : Bool) : extendBits w sign bits cup (lastIndex w sign) = cupBit sign cup := by
  unfold extendBits
  exact dite_eq_right (Nat.lt_irrefl _)

/-- Extend the coloring on the old columns and choose a color for the new strand. -/
def extendColor (w : BraidWord n) (u : Color) (extra : Bool) (x : Vertex) : Bool :=
  if x ∈ closedVertices (n+1) (w.length+1) then
    if x.2 = n+1 then extra else if x.1 ≤ w.length then u x else u (0,x.2)
  else false

private theorem extendColor_old (w : BraidWord n) (u : Color) (extra : Bool) {x : Vertex}
    (hx : x ∈ closedVertices n w.length) : extendColor w u extra x = u x := by
  obtain ⟨r,c⟩ := mem_closedVertices.mp hx
  simp [extendColor, mem_closedVertices, r, show x.2 ≠ n+1 by omega, show x.2 ≤ n+1 by omega,
    show x.1 ≤ w.length+1 by omega]

private theorem extendColor_extra (w : BraidWord n) (u : Color) (extra : Bool) {r : Nat}
    (hr : r ≤ w.length+1) : extendColor w u extra (r,n+1) = extra := by
  simp [extendColor, mem_closedVertices, hr]

private theorem extendColor_bottom (w : BraidWord n) (u : Color) (extra : Bool) {c : Nat}
    (hc : c ≤ n) : extendColor w u extra (w.length+1,c) = u (0,c) := by
  simp [extendColor, mem_closedVertices, show c ≠ n+1 by omega, show c ≤ n+1 by omega,
    show ¬w.length+1 ≤ w.length by omega]

private def restrictColor (w : BraidWord n) (u : Color) : Color :=
  fun x => if x ∈ closedVertices n w.length then u x else false

private theorem restrictColor_old (w : BraidWord n) (u : Color) {x : Vertex}
    (hx : x ∈ closedVertices n w.length) : restrictColor w u x = u x := by simp [restrictColor, hx]

private theorem restrict_extend (w : BraidWord n) (s : State w) (extra : Bool) :
    restrictColor w (extendColor w s.color extra) = s.color := by
  funext x
  by_cases hx : x ∈ closedVertices n w.length
  · rw [restrictColor_old w _ hx, extendColor_old w _ _ hx]
  · simp [restrictColor, hx, s.padding x hx]

private theorem accepts_old (w : BraidWord n) (sign : Sign) (u : Color) (i : Fin w.length) (bit : Bool) :
    accepts (rightWord w sign) u (oldIndex w sign i) bit =
      (accepts w (restrictColor w u) i bit && (u (i.val,n+1) == u (i.val+1,n+1))) := by
  unfold accepts
  rw [rightWord_old]
  change (rowEdges i.val w[i.val].index.castSucc (route w[i.val].sign bit)).all _ = _
  rw [StabilizationSmoothing.rowEdges_widen, List.all_append]
  have front : (rowEdges i.val w[i.val].index (route w[i.val].sign bit)).all
      (fun e => u e.1 == u e.2) = accepts w (restrictColor w u) i bit := by
    apply Bool.eq_iff_iff.mpr
    unfold accepts
    simp only [List.all_eq_true, beq_iff_eq]
    have same e (he : e ∈ rowEdges i.val w[i.val].index (route w[i.val].sign bit)) :
        (u e.1 = u e.2) ↔ restrictColor w u e.1 = restrictColor w u e.2 := by
      obtain ⟨h₁,h₂⟩ := rowEdge_bounds i.isLt he
      rw [restrictColor_old w u h₁, restrictColor_old w u h₂]
    exact ⟨fun h e he => (same e he).mp (h e he), fun h e he => (same e he).mpr (h e he)⟩
  simp only [front, List.all_cons, List.all_nil, Bool.and_true]
  rfl

private theorem accepts_last_iff (w : BraidWord n) (sign : Sign) (u : Color) (cup : Bool) :
    accepts (rightWord w sign) u (lastIndex w sign) (cupBit sign cup) = true ↔
      (∀ j < n, u (w.length,j) = u (w.length+1,j)) ∧
      if cup then u (w.length,n) = u (w.length,n+1) ∧ u (w.length+1,n) = u (w.length+1,n+1)
      else u (w.length,n) = u (w.length+1,n) ∧ u (w.length,n+1) = u (w.length+1,n+1) := by
  unfold accepts
  rw [rightWord_last]
  have choice : route sign (cupBit sign cup) = if cup then .capCup else .vertical := by
    cases sign <;> cases cup <;> rfl
  rw [choice]
  cases cup <;>
    simp [rowEdges, List.all_eq_true, Fin.val_last, lastIndex] <;> grind

private theorem accepts_extended_last (w : BraidWord n) (sign : Sign) (s : State w) (extra cup : Bool) :
    accepts (rightWord w sign) (extendColor w s.color extra) (lastIndex w sign) (cupBit sign cup) = true ↔
      (cup = true → extra = s.color (0,n)) := by
  rw [accepts_last_iff]
  have old (c : Nat) (hc : c ≤ n) :
      extendColor w s.color extra (w.length,c) = s.color (0,c) := by
    have hm : (w.length,c) ∈ closedVertices n w.length := mem_closedVertices.mpr ⟨Nat.le_refl _,hc⟩
    rw [extendColor_old w _ _ hm]
    exact ((coloring_iff_rows w s.bits s.color).mp s.colored).1 c hc
  have through : ∀ c < n, extendColor w s.color extra (w.length,c) =
      extendColor w s.color extra (w.length+1,c) := by
    intro c hc
    rw [old c (Nat.le_of_lt hc), extendColor_bottom w _ _ (Nat.le_of_lt hc)]
  rw [and_iff_right through, old n (Nat.le_refl _), extendColor_bottom w _ _ (Nat.le_refl _),
    extendColor_extra w _ _ (by omega), extendColor_extra w _ _ (Nat.le_refl _)]
  cases cup <;> simp [eq_comm]

private theorem extended_accepts (w : BraidWord n) (sign : Sign) (s : State w) (extra cup : Bool)
    (admissible : cup = true → extra = s.color (0,n)) :
    Coloring (closedEdges (rows (rightWord w sign) (extendBits w sign s.bits cup))) (extendColor w s.color extra) := by
  have each := ((coloring_iff_rows w s.bits s.color).mp s.colored).2
  refine (coloring_iff_rows _ _ _).mpr ⟨?_,?_⟩
  · intro j hj
    by_cases h : j ≤ n
    · rw [rightWord_length, extendColor_bottom w _ _ h, extendColor_old w _ _ (mem_closedVertices.mpr ⟨by omega,h⟩)]
    · have eq : j = n+1 := by omega
      subst j
      rw [rightWord_length, extendColor_extra w _ _ (Nat.le_refl _), extendColor_extra w _ _ (Nat.zero_le _)]
  · intro j
    rcases newIndex_cases w sign j with rfl | ⟨i,rfl⟩
    · rw [extendBits_last, accepts_extended_last]
      exact admissible
    · rw [extendBits_old, accepts_old, extendColor_extra w _ _ (by have := i.isLt; omega),
        extendColor_extra w _ _ (by have := i.isLt; omega)]
      rw [restrict_extend, each i]
      simp

/-- The extra smoothing and color. The cap-cup smoothing requires the
new strand to have the color of the rightmost old strand. -/
structure Data (w : BraidWord n) where
  source : State w
  extra : Bool
  cup : Bool
  admissible : cup = true → extra = source.color (0,n)

private theorem data_ext {w : BraidWord n} (a b : Data w) (hs : a.source = b.source)
    (he : a.extra = b.extra) (hc : a.cup = b.cup) : a = b := by
  cases a
  cases b
  simp_all

/-- Read the extended vertex coloring in the concrete reduced basis. -/
def stabilize (w : BraidWord n) (sign : Sign) (data : Data w) : State (rightWord w sign) := by
  let bits := extendBits w sign data.source.bits data.cup
  let color := extendColor w data.source.color data.extra
  have colored := extended_accepts w sign data.source data.extra data.cup data.admissible
  have marked : color mark = true :=
    (extendColor_old w _ _ (mem_closedVertices.mpr ⟨Nat.zero_le _,Nat.zero_le _⟩)).trans data.source.marked
  exact ⟨bits, readColor (closedComponents (rows (rightWord w sign) bits)) color,
    readColor_mem _ (fun h => colored h) marked⟩

@[simp] theorem stabilize_old_bit (w : BraidWord n) (sign : Sign) (d : Data w) (i : Fin w.length) :
    (stabilize w sign d).bits (oldIndex w sign i) = d.source.bits i := extendBits_old w sign _ _ i

@[simp] theorem stabilize_last_bit (w : BraidWord n) (sign : Sign) (d : Data w) :
    (stabilize w sign d).bits (lastIndex w sign) = cupBit sign d.cup := extendBits_last w sign _ _

@[simp] theorem stabilize_color (w : BraidWord n) (sign : Sign) (d : Data w) :
    (stabilize w sign d).color = extendColor w d.source.color d.extra := by
  unfold stabilize State.color
  apply vertexColor_readColor
  · intro x y path
    exact extended_accepts w sign d.source d.extra d.cup d.admissible path
  · exact (extendColor_old w _ _ (mem_closedVertices.mpr ⟨Nat.zero_le _,Nat.zero_le _⟩)).trans d.source.marked
  · intro x hx
    have no : x ∉ closedVertices (n+1) (w.length+1) := by simpa [rows] using hx
    simp [extendColor, no]

private def stateCup {w : BraidWord n} {sign : Sign} (s : State (rightWord w sign)) : Bool :=
  cupBit sign (s.bits (lastIndex w sign))

private theorem closed_at_bottom {w : BraidWord n} {sign : Sign} (s : State (rightWord w sign))
    {c : Nat} (hc : c ≤ n+1) : s.color (w.length+1,c) = s.color (0,c) := by
  have clos := ((coloring_iff_rows _ _ _).mp s.colored).1 c hc
  simpa only [rightWord_length] using clos

private theorem extra_consistent {w : BraidWord n} {sign : Sign} (s : State (rightWord w sign))
    {r : Nat} (hr : r ≤ w.length+1) : s.color (r,n+1) = s.color (0,n+1) := by
  by_cases bottom : r = w.length+1
  · subst r
    exact closed_at_bottom s (Nat.le_refl _)
  have le : r ≤ w.length := by omega
  clear bottom hr
  induction r with
  | zero => rfl
  | succ r ih =>
    have step := ((coloring_iff_rows _ _ _).mp s.colored).2 (oldIndex w sign ⟨r,by omega⟩)
    rw [accepts_old, Bool.and_eq_true] at step
    exact (beq_iff_eq.mp step.2).symm.trans (ih (by omega))

private theorem last_constraints {w : BraidWord n} {sign : Sign} (s : State (rightWord w sign)) :
    (∀ j < n, s.color (w.length,j) = s.color (w.length+1,j)) ∧
      if stateCup s then
        s.color (w.length,n) = s.color (w.length,n+1) ∧ s.color (w.length+1,n) = s.color (w.length+1,n+1)
      else s.color (w.length,n) = s.color (w.length+1,n) ∧ s.color (w.length,n+1) = s.color (w.length+1,n+1) := by
  apply (accepts_last_iff w sign s.color (stateCup s)).mp
  simpa only [stateCup, cupBit_twice] using ((coloring_iff_rows _ _ _).mp s.colored).2 (lastIndex w sign)

private theorem right_closed {w : BraidWord n} {sign : Sign} (s : State (rightWord w sign))
    {c : Nat} (hc : c ≤ n) : s.color (w.length,c) = s.color (0,c) := by
  obtain ⟨through,last⟩ := last_constraints s
  by_cases h : c < n
  · exact (through c h).trans (closed_at_bottom s (by omega))
  have eq : c = n := by omega
  subst c
  by_cases cup : stateCup s = true
  · rw [ite_eq_left cup] at last
    exact last.1.trans ((extra_consistent s (by omega)).trans
      ((closed_at_bottom s (Nat.le_refl _)).symm.trans (last.2.symm.trans (closed_at_bottom s (by omega)))))
  · rw [ite_eq_right cup] at last
    exact last.1.trans (closed_at_bottom s (by omega))

private theorem restricted_accepts {w : BraidWord n} {sign : Sign} (s : State (rightWord w sign)) :
    Coloring (closedEdges (rows w (fun i => s.bits (oldIndex w sign i)))) (restrictColor w s.color) := by
  apply (coloring_iff_rows _ _ _).mpr
  refine ⟨?_,?_⟩
  · intro c hc
    have first : (w.length,c) ∈ closedVertices n w.length := mem_closedVertices.mpr ⟨Nat.le_refl _,hc⟩
    have last : (0,c) ∈ closedVertices n w.length := mem_closedVertices.mpr ⟨Nat.zero_le _,hc⟩
    rw [restrictColor_old w _ first, restrictColor_old w _ last]
    exact right_closed s hc
  · intro i
    have h := ((coloring_iff_rows _ _ _).mp s.colored).2 (oldIndex w sign i)
    rw [accepts_old, Bool.and_eq_true] at h
    exact h.1

/-- Restrict to the original braid and recollect the two choices at the final crossing. -/
def recover (w : BraidWord n) (sign : Sign) (s : State (rightWord w sign)) : Data w := by
  let bits i := s.bits (oldIndex w sign i)
  let color := restrictColor w s.color
  have marked : color mark = true :=
    (restrictColor_old w _ (mem_closedVertices.mpr ⟨Nat.zero_le _,Nat.zero_le _⟩)).trans s.marked
  have constant : ∀ {x y}, Connected (closedEdges (rows w bits)) x y → color x = color y :=
    fun path => restricted_accepts s path
  let old : State w := ⟨bits, readColor (closedComponents (rows w bits)) color,
    readColor_mem _ constant marked⟩
  have outside : ∀ x ∉ closedVertices n (rows w bits).length, color x = false := by
    intro x hx
    have off : x ∉ closedVertices n w.length := by simpa [rows] using hx
    simp [color, restrictColor, off]
  have oldColor : old.color = color := vertexColor_readColor _ constant marked outside
  refine ⟨old,s.color (0,n+1),stateCup s,?_⟩
  intro cup
  have constraints := (last_constraints s).2
  rw [ite_eq_left cup] at constraints
  have oldTop : (0,n) ∈ closedVertices n w.length := mem_closedVertices.mpr ⟨Nat.zero_le _,Nat.le_refl _⟩
  rw [oldColor]
  change s.color (0,n+1) = restrictColor w s.color (0,n)
  rw [restrictColor_old w _ oldTop]
  exact (closed_at_bottom s (Nat.le_refl _)).symm.trans
    (constraints.2.symm.trans (closed_at_bottom s (by omega)))

@[simp] theorem recover_bits (w : BraidWord n) (sign : Sign) (s : State (rightWord w sign))
    (i : Fin w.length) : (recover w sign s).source.bits i = s.bits (oldIndex w sign i) := rfl

@[simp] theorem recover_color (w : BraidWord n) (sign : Sign) (s : State (rightWord w sign)) :
    (recover w sign s).source.color = restrictColor w s.color := by
  unfold recover State.color
  apply vertexColor_readColor
  · intro x y path
    exact restricted_accepts s path
  · exact (restrictColor_old w _ (mem_closedVertices.mpr ⟨Nat.zero_le _,Nat.zero_le _⟩)).trans s.marked
  · intro x hx
    have no : x ∉ closedVertices n w.length := by simpa [rows] using hx
    simp [restrictColor, no]

@[simp] theorem recover_extra (w : BraidWord n) (sign : Sign) (s : State (rightWord w sign)) :
    (recover w sign s).extra = s.color (0,n+1) := rfl

@[simp] theorem recover_cup (w : BraidWord n) (sign : Sign) (s : State (rightWord w sign)) :
    (recover w sign s).cup = cupBit sign (s.bits (lastIndex w sign)) := rfl

/-- No reduced idempotent state is lost by restricting and extending. -/
@[simp] theorem stabilize_recover (w : BraidWord n) (sign : Sign) (s : State (rightWord w sign)) :
    stabilize w sign (recover w sign s) = s := by
  apply State.ext_by_bits_color
  · funext j
    rcases newIndex_cases w sign j with rfl | ⟨i,rfl⟩ <;> simp
  · rw [stabilize_color, recover_color, recover_extra]
    funext x
    by_cases grid : x ∈ closedVertices (n+1) (w.length+1)
    · obtain ⟨r,c⟩ := mem_closedVertices.mp grid
      by_cases last : x.2 = n+1
      · have eq : x = (x.1,n+1) := Prod.ext rfl last
        rw [eq, extendColor_extra w _ _ r, extra_consistent s r]
      · by_cases old : x.1 ≤ w.length
        · have hx : x ∈ closedVertices n w.length := mem_closedVertices.mpr ⟨old,by omega⟩
          exact (extendColor_old w _ _ hx).trans (restrictColor_old w _ hx)
        · have row : x.1 = w.length+1 := by omega
          have eq : x = (w.length+1,x.2) := Prod.ext row rfl
          have hc : x.2 ≤ n := by omega
          have first : (0,x.2) ∈ closedVertices n w.length := mem_closedVertices.mpr ⟨Nat.zero_le _,hc⟩
          have hit : s.color x = s.color (0,x.2) := (congrArg s.color eq).trans (closed_at_bottom s (by omega))
          calc
            _ = restrictColor w s.color (0,x.2) := by rw [eq, extendColor_bottom w _ _ hc]
            _ = s.color x := (restrictColor_old w _ first).trans hit.symm
    · have bg : x ∉ closedVertices (n+1) (rightWord w sign).length := by simpa using grid
      simp [extendColor, grid, s.padding x bg]

/-- Restricting an extended state recovers its original state and both final choices. -/
@[simp] theorem recover_stabilize (w : BraidWord n) (sign : Sign) (d : Data w) :
    recover w sign (stabilize w sign d) = d := by
  have ho : (recover w sign (stabilize w sign d)).source = d.source := by
    apply State.ext_by_bits_color
    · funext i
      simp
    · rw [recover_color, stabilize_color]
      funext x
      by_cases hx : x ∈ closedVertices n w.length
      · rw [restrictColor_old w _ hx, extendColor_old w _ _ hx]
      · simp [restrictColor, hx, d.source.padding x hx]
  have extra : (recover w sign (stabilize w sign d)).extra = d.extra := by
    rw [recover_extra, stabilize_color, extendColor_extra w _ _ (Nat.zero_le _)]
  have cup : (recover w sign (stabilize w sign d)).cup = d.cup := by simp
  exact data_ext _ _ ho extra cup

/-- The extra through strand leaves the free test on old crossings unchanged. -/
@[simp] theorem free_old (w : BraidWord n) (sign : Sign) (d : Data w) (i : Fin w.length) :
    free (rightWord w sign) (stabilize w sign d).color (oldIndex w sign i) = free w d.source.color i := by
  have atOld (bit : Bool) :
      accepts (rightWord w sign) (stabilize w sign d).color (oldIndex w sign i) bit =
        accepts w d.source.color i bit := by
    rw [stabilize_color, accepts_old, restrict_extend, extendColor_extra w _ _ (by have := i.isLt; omega),
      extendColor_extra w _ _ (by have := i.isLt; omega)]
    simp
  simp only [free, atOld]

/-- The final crossing is free exactly when its two strands have the same color. -/
@[simp] theorem free_last (w : BraidWord n) (sign : Sign) (d : Data w) :
    free (rightWord w sign) (stabilize w sign d).color (lastIndex w sign) =
      (d.extra == d.source.color (0,n)) := by
  rw [stabilize_color]
  have cap := accepts_extended_last w sign d.source d.extra true
  have vert := (accepts_extended_last w sign d.source d.extra false).mpr (by simp)
  apply Bool.eq_iff_iff.mpr
  cases sign <;> simp [free, cupBit] at cap vert ⊢ <;> simp [vert,cap]

private def setOld {w : BraidWord n} (d : Data w) (i : Fin w.length) (b : Bool) : Data w :=
  ⟨setState d.source i b, d.extra, d.cup, by simpa only [setState_color] using d.admissible⟩

private def setLast {w : BraidWord n} (d : Data w) (cup : Bool)
    (ok : d.extra = d.source.color (0,n)) : Data w :=
  ⟨d.source,d.extra,cup,fun _ => ok⟩

private theorem oldIndex_ne_last (w : BraidWord n) (sign : Sign) (i : Fin w.length) :
    oldIndex w sign i ≠ lastIndex w sign := by
  intro h
  have h := congrArg (fun j : Fin (rightWord w sign).length => j.val) h
  change i.val = w.length at h
  have := i.isLt
  omega

private theorem oldIndex_inj (w : BraidWord n) (sign : Sign) : Function.Injective (oldIndex w sign) :=
  fun _ _ h => Fin.ext (congrArg (fun j : Fin (rightWord w sign).length => j.val) h)

/-- Updating an old free coordinate acts on the old enhanced state alone. -/
theorem setState_old (w : BraidWord n) (sign : Sign) (d : Data w) (i : Fin w.length) (b : Bool) :
    setState (stabilize w sign d) (oldIndex w sign i) b = stabilize w sign (setOld d i b) := by
  apply State.ext_by_bits_color
  · funext j
    by_cases freeAt : free w d.source.color i = true
    · have h : free (rightWord w sign) (stabilize w sign d).color (oldIndex w sign i) = true := by
        rw [free_old]; exact freeAt
      rcases newIndex_cases w sign j with rfl | ⟨k,rfl⟩
      · rw [setState_bits_other _ _ (oldIndex_ne_last w sign i).symm, stabilize_last_bit, stabilize_last_bit]
        rfl
      · by_cases eq : k = i
        · subst k
          rw [setState_bits_at _ _ _ h, stabilize_old_bit]
          exact (setState_bits_at _ _ _ freeAt).symm
        · have ne : oldIndex w sign k ≠ oldIndex w sign i := fun e => eq (oldIndex_inj w sign e)
          rw [setState_bits_other _ _ ne, stabilize_old_bit, stabilize_old_bit]
          exact (setState_bits_other d.source b eq).symm
    · have initial : setState d.source i b = d.source := by simp [setState,freeAt]
      have stable : setState (stabilize w sign d) (oldIndex w sign i) b = stabilize w sign d := by
        have off : ¬free (rightWord w sign) (stabilize w sign d).color (oldIndex w sign i) = true := by
          rw [free_old]; exact freeAt
        unfold setState
        rw [dite_eq_right off]
      rw [stable]
      have oldEq : setOld d i b = d := by cases d; simp_all [setOld]
      rw [oldEq]
  · simp [setOld]

/-- Updating the rightmost free coordinate changes only the final smoothing. -/
theorem setState_last (w : BraidWord n) (sign : Sign) (d : Data w) (cup : Bool)
    (ok : d.extra = d.source.color (0,n)) :
    setState (stabilize w sign d) (lastIndex w sign) (cupBit sign cup) = stabilize w sign (setLast d cup ok) := by
  apply State.ext_by_bits_color
  · funext j
    rcases newIndex_cases w sign j with rfl | ⟨i,rfl⟩
    · have h : free (rightWord w sign) (stabilize w sign d).color (lastIndex w sign) = true := by
        rw [free_last, beq_iff_eq]; exact ok
      rw [setState_bits_at _ _ _ h, stabilize_last_bit]
      rfl
    · rw [setState_bits_other _ _ (oldIndex_ne_last w sign i), stabilize_old_bit, stabilize_old_bit]
      rfl
  · simp [setLast]

private theorem finRange_extension (w : BraidWord n) (sign : Sign) :
    List.finRange (rightWord w sign).length = (List.finRange w.length).map (oldIndex w sign) ++ [lastIndex w sign] := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  by_cases old : i < w.length
  · rw [List.getElem_append_left (by simpa using old), List.getElem_map,
      List.getElem_finRange, List.getElem_finRange]
    exact Fin.ext rfl
  · have bound : i < w.length + 1 := by simpa using hi
    have eq : i = w.length := by omega
    subst i
    rw [List.getElem_append_right (by simp), List.getElem_finRange]
    simp [lastIndex]

/-- Split the stabilized differential into its original crossings and its final crossing. -/
theorem differential_stabilize (w : BraidWord n) (sign : Sign) (d : Data w)
    (v : Vector (State (rightWord w sign))) :
    differential v (stabilize w sign d) =
      ((sum (List.finRange w.length) (fun i =>
        downFlag d.source i && v (stabilize w sign (setOld d i false)))) ^^
        (downFlag (stabilize w sign d) (lastIndex w sign) &&
          v (setState (stabilize w sign d) (lastIndex w sign) false))) := by
  unfold differential
  rw [finRange_extension, sum_append]
  have sumMap (xs : List (Fin w.length)) (f : Fin (rightWord w sign).length → Bool) :
      sum (xs.map (oldIndex w sign)) f = sum xs (fun x => f (oldIndex w sign x)) := by
    induction xs <;> simp_all
  rw [sumMap]
  simp only [sum_cons, sum_nil, Bool.xor_false, setState_old, downFlag, stabilize_old_bit, free_old]

/-- The extra vertical coloring with the new crossing forced. -/
def forcedData {w : BraidWord n} (s : State w) : Data w :=
  ⟨s, !s.color (0,n), false, fun eq => (Bool.false_ne_true eq).elim⟩

private theorem canonicalColor_on {k : Nat} (w : BraidWord k) {x : Vertex}
    (hx : x ∈ closedVertices k w.length) : canonicalColor w x = (!decide (x.2 % 2 = 1)) := by
  unfold canonicalColor
  rw [ite_eq_left hx]
  rfl

/-- The isolated generator on the stabilized cube is the forced extension
of the isolated generator on the original cube. -/
theorem canonical_stabilize (w : BraidWord n) (sign : Sign) :
    canonical (rightWord w sign) = stabilize w sign (forcedData (canonical w)) := by
  apply State.ext_by_bits_color
  · funext j
    rcases newIndex_cases w sign j with rfl | ⟨i,rfl⟩
    · rw [stabilize_last_bit]
      change canonicalBits (rightWord w sign) (lastIndex w sign) = cupBit sign false
      unfold canonicalBits
      rw [rightWord_last]
      cases sign <;> rfl
    · rw [stabilize_old_bit]
      change canonicalBits (rightWord w sign) (oldIndex w sign i) = canonicalBits w i
      unfold canonicalBits
      rw [rightWord_old]
      rfl
  · rw [canonical_color, stabilize_color]
    change canonicalColor (rightWord w sign) = extendColor w (canonical w).color (!(canonical w).color (0,n))
    rw [canonical_color]
    funext x
    by_cases inGrid : x ∈ closedVertices (n+1) (w.length+1)
    · have grid : x ∈ closedVertices (n+1) (rightWord w sign).length := by simpa using inGrid
      rw [canonicalColor_on _ grid]
      obtain ⟨r,c⟩ := mem_closedVertices.mp inGrid
      by_cases last : x.2 = n+1
      · have hx : x = (x.1,n+1) := Prod.ext rfl last
        rw [hx, extendColor_extra w _ _ r, canonicalColor_on w (x := (0,n)) (mem_closedVertices.mpr ⟨Nat.zero_le _,Nat.le_refl _⟩)]
        simp only [Bool.not_not]
        by_cases parity : n % 2 = 1
        · have next : (n+1) % 2 ≠ 1 := by omega
          simp [parity,next]
        · have next : (n+1) % 2 = 1 := by omega
          simp [parity,next]
      · by_cases old : x.1 ≤ w.length
        · have oldGrid : x ∈ closedVertices n w.length := mem_closedVertices.mpr ⟨old,by omega⟩
          rw [extendColor_old w _ _ oldGrid, canonicalColor_on w oldGrid]
        · have row : x.1 = w.length+1 := by omega
          have hx : x = (w.length+1,x.2) := Prod.ext row rfl
          have hc : x.2 ≤ n := by omega
          rw [hx, extendColor_bottom w _ _ hc, canonicalColor_on w (x := (0,x.2))
            (mem_closedVertices.mpr ⟨Nat.zero_le _,hc⟩)]
    · simp [extendColor, canonicalColor, inGrid]

private def selected {w : BraidWord n} (d : Data w) : Bool :=
  !d.cup && (d.extra == !d.source.color (0,n))

private theorem selected_old {w : BraidWord n} (d : Data w) (i : Fin w.length) (b : Bool) :
    selected (setOld d i b) = selected d := by simp [selected,setOld]

private theorem selected_last {w : BraidWord n} (d : Data w) (cup : Bool)
    (same : d.extra = d.source.color (0,n)) : selected (setLast d cup same) = false := by
  simp [selected,setLast,same]

/-- Extend cochains to the sector where the final crossing is forced. -/
def extendVector (w : BraidWord n) (sign : Sign) (v : Vector (State w)) : Vector (State (rightWord w sign)) :=
  fun t => let d := recover w sign t; selected d && v d.source

/-- Read cochains on the forced extensions. -/
def restrictVector (w : BraidWord n) (sign : Sign) (v : Vector (State (rightWord w sign))) : Vector (State w) :=
  fun t => v (stabilize w sign (forcedData t))

@[simp] theorem restrict_extendVector (w : BraidWord n) (sign : Sign) (v : Vector (State w)) :
    restrictVector w sign (extendVector w sign v) = v := by
  funext t
  simp [restrictVector,extendVector,selected,forcedData]

private theorem forced_last_term (w : BraidWord n) (sign : Sign) (d : Data w) (v : Vector (State w)) :
    (downFlag (stabilize w sign d) (lastIndex w sign) &&
      extendVector w sign v (setState (stabilize w sign d) (lastIndex w sign) false)) = false := by
  by_cases same : d.extra = d.source.color (0,n)
  · have update : setState (stabilize w sign d) (lastIndex w sign) false =
        stabilize w sign (setLast d (cupBit sign false) same) := by
      simpa only [cupBit_twice] using setState_last w sign d (cupBit sign false) same
    rw [update]
    unfold extendVector
    simp only [recover_stabilize, selected_last _ _ same, Bool.false_and, Bool.and_false]
  · have h : free (rightWord w sign) (stabilize w sign d).color (lastIndex w sign) = false := by
      rw [free_last]
      exact Bool.eq_false_iff.mpr (fun h => same (beq_iff_eq.mp h))
    simp only [downFlag,h,Bool.and_false,Bool.false_and]

/-- Extending to the forced sector commutes with the idempotent differential. -/
theorem extendVector_chain (w : BraidWord n) (sign : Sign) (v : Vector (State w)) :
    differential (extendVector w sign v) = extendVector w sign (differential v) := by
  funext s
  rw [← stabilize_recover w sign s]
  let d := recover w sign s
  rw [differential_stabilize, forced_last_term, Bool.xor_false]
  unfold extendVector
  simp only [recover_stabilize, selected_old]
  rw [differential, ← sum_and_left]
  apply sum_congr
  intro i _
  exact Bool.and_left_comm _ _ _

/-- Restricting to the forced sector commutes with the idempotent differential. -/
theorem restrictVector_chain (w : BraidWord n) (sign : Sign) (v : Vector (State (rightWord w sign))) :
    restrictVector w sign (differential v) = differential (restrictVector w sign v) := by
  funext s
  unfold restrictVector
  rw [differential_stabilize]
  have stop : free (rightWord w sign) (stabilize w sign (forcedData s)).color (lastIndex w sign) = false := by
    rw [free_last]
    cases h : s.color (0,n) <;> simp [forcedData,h]
  simp only [downFlag, stop, Bool.and_false, Bool.false_and, Bool.xor_false, differential]
  apply sum_congr
  intro i _
  have same : setOld (forcedData s) i false = forcedData (setState s i false) := by
    exact data_ext _ _ rfl (by simp only [setOld, forcedData, setState_color]) rfl
  change ((s.bits i && free w s.color i) && v (stabilize w sign (setOld (forcedData s) i false))) = _
  rw [same]

private def selectLast (w : BraidWord n) (sign : Sign) (s : State (rightWord w sign)) :
    Option (Fin (rightWord w sign).length) :=
  if free (rightWord w sign) s.color (lastIndex w sign) then some (lastIndex w sign) else none

/-- The extra free coordinate contracts independently of all old crossings. -/
def extensionHomotopy (w : BraidWord n) (sign : Sign) (v : Vector (State (rightWord w sign))) :
    Vector (State (rightWord w sign)) := contractSelected (selectLast w sign) v

private theorem extensionHomotopy_zero (w : BraidWord n) (sign : Sign) :
    extensionHomotopy w sign zero = zero := by
  funext t
  unfold extensionHomotopy contractSelected
  split <;> simp [zero]

private theorem forcedProjection (w : BraidWord n) (sign : Sign) (v : Vector (State (rightWord w sign))) :
    projectSelected (selectLast w sign) v = extendVector w sign (restrictVector w sign v) := by
  funext t
  rw [← stabilize_recover w sign t]
  let d := recover w sign t
  unfold projectSelected selectLast extendVector restrictVector
  rw [free_last, recover_stabilize]
  change (if (if (d.extra == d.source.color (0,n)) then some (lastIndex w sign) else none) = none
      then v (stabilize w sign d) else false) =
    (selected d && v (stabilize w sign (forcedData d.source)))
  by_cases same : d.extra = d.source.color (0,n)
  · have opposite : (d.extra == !d.source.color (0,n)) = false := by
      rw [same]
      cases d.source.color (0,n) <;> rfl
    have off : selected d = false := by simp only [selected, opposite, Bool.and_false]
    rw [beq_iff_eq.mpr same, off]
    rfl
  · have forced : d.cup = false := by
      cases eq : d.cup
      · rfl
      · exact (same (d.admissible eq)).elim
    have opposite : d.extra = !d.source.color (0,n) := by
      cases ht : d.source.color (0,n) <;> cases he : d.extra <;> simp_all
    have eq : forcedData d.source = d := data_ext _ _ rfl opposite.symm forced.symm
    have on : selected d = true := by simp [selected,forced,opposite]
    have no : (d.extra == d.source.color (0,n)) = false :=
      Bool.eq_false_iff.mpr (fun h => same (beq_iff_eq.mp h))
    rw [eq, on, no]
    rfl

/-- The forced-sector inclusion and restriction are chain-homotopy inverses. -/
theorem extension_contraction_identity (w : BraidWord n) (sign : Sign) (v : Vector (State (rightWord w sign))) :
    add (differential (extensionHomotopy w sign v)) (extensionHomotopy w sign (differential v)) =
      add v (extendVector w sign (restrictVector w sign v)) := by
  rw [← forcedProjection]
  apply contractSelected_identity
  · intro s j a
    unfold selectLast
    rw [setState_color]
  · intro s i choice
    unfold selectLast at choice
    split at choice
    · have eq := Option.some.inj choice
      subst i
      assumption
    · contradiction

private theorem extendVector_zero (w : BraidWord n) (sign : Sign) : extendVector w sign zero = zero := by
  funext t
  simp [extendVector,zero]

private theorem extendVector_add (w : BraidWord n) (sign : Sign) (u v : Vector (State w)) :
    extendVector w sign (add u v) = add (extendVector w sign u) (extendVector w sign v) := by
  funext t
  exact Bool.and_xor_distrib_left _ _ _

private def extendCycle (w : BraidWord n) (sign : Sign) (u : (complex w).Cycle) :
    (complex (rightWord w sign)).Cycle :=
  ⟨extendVector w sign u.val, by
    change differential (extendVector w sign u.val) = zero
    rw [extendVector_chain]
    exact (congrArg (extendVector w sign) u.property).trans (extendVector_zero w sign)⟩

private def restrictCycle (w : BraidWord n) (sign : Sign) (u : (complex (rightWord w sign)).Cycle) :
    (complex w).Cycle :=
  ⟨restrictVector w sign u.val, by
    change differential (restrictVector w sign u.val) = zero
    rw [← restrictVector_chain]
    exact congrArg (restrictVector w sign) u.property⟩

/-- The map to stabilized idempotent homology. -/
def extendHomology (w : BraidWord n) (sign : Sign) (h : (complex w).Homology) :
    (complex (rightWord w sign)).Homology := Quotient.lift
      (fun u => Quotient.mk _ (extendCycle w sign u)) (by
        rintro u v ⟨a,boundary⟩
        apply Quotient.sound
        refine ⟨extendVector w sign a, ?_⟩
        change differential (extendVector w sign a) = add (extendVector w sign u.val) (extendVector w sign v.val)
        rw [extendVector_chain]
        exact (congrArg (extendVector w sign) boundary).trans (extendVector_add w sign _ _)) h

/-- The map back to the original idempotent homology. -/
def restrictHomology (w : BraidWord n) (sign : Sign) (h : (complex (rightWord w sign)).Homology) :
    (complex w).Homology := Quotient.lift
      (fun u => Quotient.mk _ (restrictCycle w sign u)) (by
        rintro u v ⟨a,boundary⟩
        apply Quotient.sound
        refine ⟨restrictVector w sign a, ?_⟩
        change differential (restrictVector w sign a) = add (restrictVector w sign u.val) (restrictVector w sign v.val)
        rw [← restrictVector_chain]
        exact congrArg (restrictVector w sign) boundary) h

theorem restrict_extendHomology (w : BraidWord n) (sign : Sign) (h : (complex w).Homology) :
    restrictHomology w sign (extendHomology w sign h) = h := by
  refine Quotient.inductionOn h fun u => ?_
  change Quotient.mk _ (restrictCycle w sign (extendCycle w sign u)) = Quotient.mk _ u
  exact congrArg (Quotient.mk _) (Subtype.ext (restrict_extendVector w sign u.val))

theorem extend_restrictHomology (w : BraidWord n) (sign : Sign) (h : (complex (rightWord w sign)).Homology) :
    extendHomology w sign (restrictHomology w sign h) = h := by
  refine Quotient.inductionOn h fun u => ?_
  apply Quotient.sound
  refine ⟨extensionHomotopy w sign u.val, ?_⟩
  change differential (extensionHomotopy w sign u.val) = add (extendVector w sign (restrictVector w sign u.val)) u.val
  have homotopy := extension_contraction_identity w sign u.val
  have cycle : differential u.val = zero := u.property
  rw [cycle, extensionHomotopy_zero, add_zero] at homotopy
  exact homotopy.trans (add_comm _ _)

/-- Destabilization transports the canonical homology coefficient. -/
theorem restrict_canonicalCoefficient (b : Braid) (sign : Sign)
    (h : (complex (rightWord b.word sign)).Homology) :
    canonicalCoefficient b (restrictHomology b.word sign h) =
      canonicalCoefficient ⟨b.gaps+1, rightWord b.word sign⟩ h := by
  refine Quotient.inductionOn h fun v => ?_
  change v.val (stabilize b.word sign (forcedData (canonical b.word))) = v.val (canonical (rightWord b.word sign))
  exact congrArg v.val (canonical_stabilize b.word sign).symm

end Jones.Khovanov.StabilizationColors
