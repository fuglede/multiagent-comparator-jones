import Proofs.SingletonCutMarkov

/-!
# Lifting braid moves to a product on one shared strand

The interval embeddings preserve Artin moves. Right stabilization
lifts on either side, using the singleton-cut reduction when it
adds a strand at the shared boundary. Cycling lifts when the
cycled block uses no generator adjacent to the other interval.
-/

namespace Jones.SingletonCut

open SignedArtin SignedBraidStairs

local infix:50 " ≈ₐ " => Equivalent
local infix:50 " ≈ₘ " => MarkovEquivalent
local instance : Trans MarkovEquivalent MarkovEquivalent MarkovEquivalent := ⟨MarkovEquivalent.trans⟩

private theorem lift_step (offset : Nat) (fits : offset+k ≤ n) {u v : BraidWord k}
    (move : BraidStep u v) : BraidStep (u.map (liftCrossing offset fits)) (v.map (liftCrossing offset fits)) := by
  induction move with
  | cancel i s =>
    exact .cancel (liftCrossing offset fits ⟨i,s⟩).index s
  | commute i j sep =>
    apply BraidStep.commute
    dsimp [liftCrossing, ResolutionColumnInterval.liftRow]
    omega
  | braid i j adj =>
    apply BraidStep.braid
    dsimp [liftCrossing, ResolutionColumnInterval.liftRow]
    omega
  | context front back move ih =>
    simpa only [List.map_append] using ih.context (front.map (liftCrossing offset fits)) (back.map (liftCrossing offset fits))

private theorem lift_artin (offset : Nat) (fits : offset+k ≤ n) {u v : BraidWord k}
    (move : u ≈ₐ v) : u.map (liftCrossing offset fits) ≈ₐ v.map (liftCrossing offset fits) := by
  induction move with
  | step move => exact .step (lift_step offset fits move)
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

/-- Artin moves in the lower factor lift to the product. -/
theorem overlap_artin_low {u v : BraidWord left} (move : u ≈ₐ v) (high : BraidWord right) :
    overlap u high ≈ₘ overlap v high := by
  simpa only [overlap, List.nil_append] using
    ((lift_artin 0 (by omega : 0+left ≤ left+right) move).context []
      (high.map (liftCrossing left (by omega : left+right ≤ left+right)))).markov

/-- Artin moves in the upper factor lift to the product. -/
theorem overlap_artin_high (low : BraidWord left) {u v : BraidWord right} (move : u ≈ₐ v) :
    overlap low u ≈ₘ overlap low v := by
  simpa only [overlap, List.append_nil] using
    ((lift_artin left (by omega : left+right ≤ left+right) move).context
      (low.map (liftCrossing 0 (by omega : 0+left ≤ left+right))) []).markov

private def wordData (b : Braid) : List (Nat × Sign) := b.word.map fun c => (c.index.val,c.sign)

private theorem eq_of_wordData (a b : Braid) (gaps : a.gaps = b.gaps) (data : wordData a = wordData b) :
    a = b := by
  obtain ⟨n,u⟩ := a
  obtain ⟨m,v⟩ := b
  change n = m at gaps
  subst m
  have inj (c d : Crossing n) (eq : (c.index.val,c.sign) = (d.index.val,d.sign)) : c = d := by
    obtain ⟨i,s⟩ := c
    obtain ⟨j,t⟩ := d
    have sameIndex : i = j := Fin.ext (congrArg Prod.fst eq)
    have sameSign : s = t := congrArg Prod.snd eq
    subst j
    subst t
    rfl
  have same := (List.map_inj_right inj).mp data
  change u = v at same
  subst v
  rfl

/-- A right stabilization of the upper factor is a right stabilization
of the product. -/
theorem overlap_stabilize_high (low : BraidWord left) (high : BraidWord right) (s : Sign) :
    overlap low high ≈ₘ overlap low (high.map Crossing.widen ++ [⟨Fin.last right,s⟩]) := by
  let body : BraidWord (left+right) := (overlap low high).word
  have eq : overlap low (high.map Crossing.widen ++ [⟨Fin.last right,s⟩]) =
      ⟨left+right+1,body.map Crossing.widen ++ [⟨Fin.last (left+right),s⟩]⟩ := by
    apply eq_of_wordData
    · simp only [overlap]; omega
    · simp only [wordData, overlap, body, List.map_append, List.map_cons, List.map_nil, List.map_map,
        Function.comp_def, liftCrossing, ResolutionColumnInterval.liftRow, Crossing.widen,
        Fin.val_castSucc, Fin.val_last, Nat.add_zero, Nat.add_comm left right, List.append_assoc]
  rw [eq]
  exact .step (.stabilize body s)

/-- At the shared boundary, a right stabilization of the lower factor
produces the separated intervals and their one signed seam crossing. -/
theorem overlap_stabilize_low (low : BraidWord left) (high : BraidWord right) (s : Sign) :
    overlap low high ≈ₘ overlap (low.map Crossing.widen ++ [⟨Fin.last left,s⟩]) high := by
  have eq : overlap (low.map Crossing.widen ++ [⟨Fin.last left,s⟩]) high =
      ⟨left+right+1,low.map (liftCrossing 0 (by omega)) ++ [⟨seam left right,s⟩] ++
        high.map (liftCrossing (left+1) (by omega))⟩ := by
    apply eq_of_wordData
    · simp only [overlap]; omega
    · simp only [wordData, overlap, seam, List.map_append, List.map_cons, List.map_nil, List.map_map,
        Function.comp_def, liftCrossing, ResolutionColumnInterval.liftRow, Crossing.widen,
        Fin.val_castSucc, Fin.val_last, Nat.add_zero, List.append_assoc]
  rw [eq]
  exact (word_markov_overlap s low high).symm.trans (word_markov_after_low s low high)

/-- A cycle in the lower factor lifts when the cycled prefix stays away
from the shared strand. -/
theorem overlap_cycle_low (u v : BraidWord left) (high : BraidWord right)
    (away : ∀ c ∈ u, c.index.val+1 < left) : overlap (u ++ v) high ≈ₘ overlap (v ++ u) high := by
  let U := u.map (liftCrossing 0 (by omega : 0+left ≤ left+right))
  let V := v.map (liftCrossing 0 (by omega : 0+left ≤ left+right))
  let R := high.map (liftCrossing left (by omega : left+right ≤ left+right))
  have move : R ++ U ≈ₐ U ++ R := commute_words R U (by
    intro x hx y hy
    obtain ⟨x₀, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    have h := away y₀ hy₀
    exact .inr (by dsimp [liftCrossing, ResolutionColumnInterval.liftRow]; omega))
  have rotate := MarkovEquivalent.step (.cycle U (V ++ R))
  have finish := (move.context V []).markov
  simpa only [overlap,List.map_append,List.append_assoc,List.append_nil,U,V,R] using
    rotate.trans (by simpa only [List.append_assoc,List.append_nil] using finish)

/-- A cycle in the upper factor lifts when the cycled prefix stays away
from the shared strand. -/
theorem overlap_cycle_high (low : BraidWord left) (u v : BraidWord right)
    (away : ∀ c ∈ u, 0 < c.index.val) : overlap low (u ++ v) ≈ₘ overlap low (v ++ u) := by
  let L := low.map (liftCrossing 0 (by omega : 0+left ≤ left+right))
  let U := u.map (liftCrossing left (by omega : left+right ≤ left+right))
  let V := v.map (liftCrossing left (by omega : left+right ≤ left+right))
  have move : L ++ U ≈ₐ U ++ L := commute_words L U (by
    intro x hx y hy
    obtain ⟨x₀, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    have h := away y₀ hy₀
    have limit := x₀.index.isLt
    exact .inl (by dsimp [liftCrossing, ResolutionColumnInterval.liftRow]; omega))
  have start := (move.context [] V).markov
  have rotate := MarkovEquivalent.step (.cycle U (L ++ V))
  simpa only [overlap,List.map_append,List.append_assoc,L,U,V] using
    (by simpa only [List.nil_append,List.append_assoc] using start :
      (⟨left+right,L ++ (U++V)⟩ : Braid) ≈ₘ ⟨left+right,U ++ (L++V)⟩).trans rotate

theorem overlap_empty_low (high : BraidWord right) : overlap ([] : BraidWord 0) high = ⟨right,high⟩ := by
  apply eq_of_wordData
  · simp [overlap]
  · simp only [wordData, overlap, List.map_nil, List.nil_append, List.map_map, Function.comp_def,
      liftCrossing, ResolutionColumnInterval.liftRow, Nat.add_zero]

theorem overlap_empty_high (low : BraidWord left) : overlap low ([] : BraidWord 0) = ⟨left,low⟩ := by
  apply eq_of_wordData
  · simp [overlap]
  · simp only [wordData, overlap, List.map_nil, List.append_nil, List.map_map, Function.comp_def,
      liftCrossing, ResolutionColumnInterval.liftRow, Nat.add_zero]

end Jones.SingletonCut
