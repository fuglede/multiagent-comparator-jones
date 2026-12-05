import Proofs.SignedBraidStairs

/-!
# Removing the extra strand at a singleton cut

A signed singleton crossing between disjoint intervals gives the
same Markov class as the product of those intervals on one shared
strand. Descending chains move the seam crossing to the end of the
braid, where the defining right destabilization removes it.
-/

namespace Jones.SingletonCut

open SignedArtin SignedBraidStairs

local infix:50 " ≈ₐ " => Equivalent
local infix:50 " ≈ₘ " => MarkovEquivalent

local instance : Trans MarkovEquivalent MarkovEquivalent MarkovEquivalent := ⟨MarkovEquivalent.trans⟩

/-- Place the two braid words in adjacent intervals with one shared strand. -/
def overlap (low : BraidWord left) (high : BraidWord right) : Braid :=
  ⟨left+right, low.map (liftCrossing 0 (by omega)) ++ high.map (liftCrossing left (by omega))⟩

private theorem conjugate_cancel (p w : BraidWord n) :
    (⟨n,p ++ w ++ inverse p⟩ : Braid) ≈ₘ ⟨n,w⟩ := by
  calc
    (⟨n,p ++ w ++ inverse p⟩ : Braid) ≈ₘ ⟨n,w ++ (inverse p ++ p)⟩ := by
      simpa only [List.append_assoc] using MarkovEquivalent.step (.cycle p (w ++ inverse p))
    _ ≈ₘ ⟨n,w⟩ := by simpa only [List.append_nil] using ((inverse_append_cancel p).context w []).markov

private theorem stair_suffix (e d t : BraidWord n) (shift : e ++ d ≈ₐ t ++ e) :
    e ++ inverse d ≈ₐ inverse t ++ e := by
  calc
    e ++ inverse d ≈ₐ inverse t ++ (t ++ e) ++ inverse d := by
      simpa only [List.append_assoc, List.nil_append] using
        (inverse_append_cancel t).symm.context [] (e ++ inverse d)
    _ ≈ₐ inverse t ++ (e ++ d) ++ inverse d := shift.symm.context (inverse t) (inverse d)
    _ ≈ₐ inverse t ++ e := by
      simpa only [List.append_assoc, List.append_nil] using
        (append_inverse_cancel d).context (inverse t ++ e) []

private theorem map_widen (offset : Nat) (fits : offset+k ≤ n) (w : BraidWord k) :
    (w.map (liftCrossing offset fits)).map Crossing.widen =
      w.map (liftCrossing offset (by omega : offset+k ≤ n+1)) := by
  simp only [List.map_map]
  rfl

private theorem inverse_widen (w : BraidWord n) :
    (inverse w).map Crossing.widen = inverse (w.map Crossing.widen) := by
  induction w with
  | nil => rfl
  | cons c v ih =>
    simp only [inverse, List.map_append, List.map_cons, List.map_nil, ih]
    rfl

/-- The cut crossing can be placed between the lower and upper words by
cycling and commuting the two disjoint intervals. -/
theorem word_markov_after_low (s : Sign) (low : BraidWord left) (high : BraidWord right) :
    (⟨left+right+1,word s low high⟩ : Braid) ≈ₘ
      ⟨left+right+1,low.map (liftCrossing 0 (by omega)) ++ [⟨seam left right,s⟩] ++
        high.map (liftCrossing (left+1) (by omega))⟩ := by
  let L : BraidWord (left+right+1) := low.map (liftCrossing 0 (by omega))
  let R : BraidWord (left+right+1) := high.map (liftCrossing (left+1) (by omega))
  let c : Crossing (left+right+1) := ⟨seam left right,s⟩
  have move : L ++ R ≈ₐ R ++ L := commute_words L R (by
    intro x hx y hy
    obtain ⟨x₀, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y₀, _, rfl⟩ := List.mem_map.mp hy
    have b₁ := x₀.index.isLt
    have b₂ := y₀.index.isLt
    exact .inl (by dsimp [liftCrossing, ResolutionColumnInterval.liftRow]; omega))
  change (⟨left+right+1,c :: (L++R)⟩ : Braid) ≈ₘ ⟨left+right+1,L ++ [c] ++ R⟩
  calc
    (⟨left+right+1,c :: (L++R)⟩ : Braid) ≈ₘ ⟨left+right+1,c :: (R++L)⟩ := by
      simpa only [List.cons_append, List.nil_append, List.append_nil] using (move.context [c] []).markov
    _ ≈ₘ ⟨left+right+1,L ++ [c] ++ R⟩ := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        MarkovEquivalent.step (.cycle ([c] ++ R) L)

/-- The extra strand between the separated intervals can be removed by
Markov moves for either sign of the singleton crossing. -/
theorem word_markov_overlap (s : Sign) (low : BraidWord left) (high : BraidWord right) :
    (⟨left+right+1,word s low high⟩ : Braid) ≈ₘ overlap low high := by
  let wide := left+right+1
  let L : BraidWord wide := low.map (liftCrossing 0 (by dsimp [wide]; omega))
  let R : BraidWord wide := high.map (liftCrossing (left+1) (by dsimp [wide]; omega))
  let R' : BraidWord wide := high.map (liftCrossing left (by dsimp [wide]; omega))
  let c : Crossing wide := ⟨seam left right,s⟩
  let last : Crossing wide := ⟨Fin.last (left+right),s⟩
  let E : BraidWord wide := stair left (right+1) (by dsimp [wide]; omega) s
  let D : BraidWord wide := stair (left+1) right (by dsimp [wide]; omega) s
  let T : BraidWord wide := stair left right (by dsimp [wide]; omega) s
  let T' : BraidWord (left+right) := stair left right (by omega) s
  have E_start : E = last :: T := rfl
  have E_end : E = D ++ [c] := by
    have split := stair_split (n := wide) left 1 right (by dsimp [wide]; omega) s
    simpa only [Nat.one_add, Nat.add_zero, E,D,c,seam, stair] using split
  have move_DL : D ++ L ≈ₐ L ++ D := commute_words D L (by
    intro x hx y hy
    obtain ⟨y₀, _, rfl⟩ := List.mem_map.mp hy
    have lower := (mem_bounds hx).1
    change left+1 ≤ x.index.val at lower
    have bound := y₀.index.isLt
    exact .inr (by dsimp [liftCrossing, ResolutionColumnInterval.liftRow]; omega))
  have move_ER : E ++ R ≈ₐ R' ++ E := shift_word left (right+1) _ s high (by omega)
  let code : BraidWord right := stair 0 right (by omega) s
  have D_image : code.map (liftCrossing (left+1) (by dsimp [wide]; omega)) = D := by
    simpa only [code,D,Nat.zero_add] using stair_map 0 right _ s (left+1) (by dsimp [wide]; omega)
  have T_image : code.map (liftCrossing left (by dsimp [wide]; omega)) = T := by
    simpa only [code,T,Nat.zero_add] using stair_map 0 right _ s left (by dsimp [wide]; omega)
  have move_ED : E ++ D ≈ₐ T ++ E := by
    rw [← D_image, ← T_image]
    exact shift_word left (right+1) _ s code (by omega)
  have T_widen : T'.map Crossing.widen = T := by
    change T'.map (liftCrossing 0 (by dsimp [wide]; omega)) = T
    simpa only [T',T,Nat.add_zero] using stair_map left right _ s 0 (by dsimp [wide]; omega)
  let body : BraidWord (left+right) := (overlap low high).word
  have body_widen : body.map Crossing.widen = L ++ R' := by
    simp only [body, overlap, List.map_append, map_widen, L, R']
  change (⟨wide,c :: (L ++ R)⟩ : Braid) ≈ₘ overlap low high
  calc
    (⟨wide,c :: (L ++ R)⟩ : Braid) ≈ₘ ⟨wide,L ++ [c] ++ R⟩ := word_markov_after_low s low high
    _ ≈ₘ ⟨wide,D ++ (L ++ [c] ++ R) ++ inverse D⟩ := (conjugate_cancel D _).symm
    _ ≈ₘ ⟨wide,L ++ E ++ R ++ inverse D⟩ := by
      rw [E_end]
      simpa only [List.append_assoc, List.nil_append] using
        (move_DL.context [] ([c] ++ R ++ inverse D)).markov
    _ ≈ₘ ⟨wide,L ++ R' ++ E ++ inverse D⟩ := by
      simpa only [List.append_assoc] using (move_ER.context L (inverse D)).markov
    _ ≈ₘ ⟨wide,L ++ R' ++ inverse T ++ E⟩ := by
      simpa only [List.append_assoc, List.append_nil] using ((stair_suffix E D T move_ED).context (L ++ R') []).markov
    _ ≈ₘ ⟨wide,(T ++ (L ++ R') ++ inverse T) ++ [last]⟩ := by
      rw [E_start]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        MarkovEquivalent.step (.cycle (L ++ R' ++ inverse T ++ [last]) T)
    _ ≈ₘ ⟨left+right,T' ++ body ++ inverse T'⟩ := by
      have step := (MarkovEquivalent.step (.stabilize (T' ++ body ++ inverse T') s)).symm
      simpa only [List.map_append, inverse_widen, T_widen, body_widen, last] using step
    _ ≈ₘ overlap low high := conjugate_cancel T' body

end Jones.SingletonCut
