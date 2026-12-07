import Proofs.RankTwoConflictDeterminant
import Proofs.TwelveCrossingDetection
import Init.Grind

/-! Use the rank-two determinant to bound arbitrarily many repeated types. -/

namespace Jones.Khovanov.Adequacy

private theorem typeLength (b : Braid) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (row column : Fin b.word.length → Bool × Bool) :
    ((cornerLoopSide b base side).map row).length + ((cornerLoopSide b base (!side)).map column).length =
      b.word.length := by
  simpa only [List.length_map, List.length_append, List.length_finRange] using
    (all_loops_side_partition b base side allLoops).length_eq

private theorem disjoint_sizes (a b c d : Int) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (unit : (a*c-1)*(b*d-1) = 1 ∨ (a*c-1)*(b*d-1) = -1) :
    a + b + c + d ≤ 8 := by
  have ac := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ c by omega)
  have bd := Int.mul_le_mul_of_nonneg_right hb (show 0 ≤ d by omega)
  rw [Int.one_mul] at ac bd
  have pos := Int.mul_nonneg (show 0 ≤ a*c-1 by omega) (show 0 ≤ b*d-1 by omega)
  have prod : (a*c-1)*(b*d-1) = 1 := by omega
  have whole (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (p : x*y = 1) : x ≤ 1 := by
    have yOne : 1 ≤ y := by
      by_cases zero : y = 0
      · simp [zero] at p
      · omega
    have lower := Int.mul_le_mul_of_nonneg_left yOne hx
    rw [Int.mul_one, p] at lower
    exact lower
  have acTwo := whole (a*c-1) (b*d-1) (by omega) (by omega) prod
  have bdTwo := whole (b*d-1) (a*c-1) (by omega) (by omega) (by rw [Int.mul_comm]; exact prod)
  have ac' := Int.mul_le_mul_of_nonneg_left hc (show 0 ≤ a by omega)
  have bd' := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ b by omega)
  rw [Int.mul_one] at ac' bd'
  omega

private theorem inner_size (b d : Int) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (bound : (2*d-1)*(2*b-1) ≤ b*d+1) : b ≤ 2 := by
  have expand : (2*d-1)*(2*b-1) = b*d + ((d-1)*(3*b-2)+(b-1)) := by grind
  have nonneg := Int.mul_nonneg (show 0 ≤ d-1 by omega) (show 0 ≤ 3*b-2 by omega)
  omega

private theorem endpoint_size (a b c d : Int)
    (hb : 1 ≤ b) (hc : 2 ≤ c) (hd : 1 ≤ d)
    (bound : (a*d-1)*(b*c-1) ≤ b*d+1) : a ≤ 3 := by
  apply Classical.byContradiction
  intro large
  have ad := Int.mul_le_mul_of_nonneg_right (show 4 ≤ a by omega) (show 0 ≤ d by omega)
  have bc := Int.mul_le_mul_of_nonneg_left hc (show 0 ≤ b by omega)
  rw [Int.mul_comm b 2] at bc
  have lower := Int.le_trans
    (Int.mul_le_mul_of_nonneg_right (show 3*d ≤ a*d-1 by omega) (show 0 ≤ b by omega))
    (Int.mul_le_mul_of_nonneg_left (show b ≤ b*c-1 by omega) (show 0 ≤ a*d-1 by omega))
  have pos := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ b by omega)
  rw [Int.mul_one] at pos
  rw [show 3*d*b = 3*(b*d) by ac_rfl] at lower
  omega

private theorem path_sizes_of_equal_endpoints (a b c d : Int)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (same : a = 1 ↔ c = 1)
    (unit : (a*d-1)*(b*c-1)-b*d = 1 ∨ (a*d-1)*(b*c-1)-b*d = -1) :
    a + b + c + d ≤ 10 := by
  by_cases one : a = 1
  · have rightOne := same.mp one
    subst a c
    simp only [Int.one_mul, Int.mul_one, Int.sub_mul, Int.mul_sub] at unit
    rw [Int.mul_comm d b] at unit
    omega
  · have far : c ≠ 1 := fun h => one (same.mpr h)
    have bound : (a*d-1)*(b*c-1) ≤ b*d+1 := by omega
    have opposite : (c*b-1)*(d*a-1) ≤ d*b+1 := by
      simpa only [Int.mul_comm c b, Int.mul_comm d a, Int.mul_comm d b,
        Int.mul_comm (b*c-1) (a*d-1)] using bound
    have ad := Int.mul_le_mul_of_nonneg_right (show 2 ≤ a by omega) (show 0 ≤ d by omega)
    have bc := Int.mul_le_mul_of_nonneg_left (show 2 ≤ c by omega) (show 0 ≤ b by omega)
    rw [Int.mul_comm b 2] at bc
    have smaller := Int.le_trans
      (Int.mul_le_mul_of_nonneg_right (show 2*d-1 ≤ a*d-1 by omega) (show 0 ≤ 2*b-1 by omega))
      (Int.mul_le_mul_of_nonneg_left (show 2*b-1 ≤ b*c-1 by omega) (show 0 ≤ a*d-1 by omega))
    have reduced : (2*d-1)*(2*b-1) ≤ b*d+1 := Int.le_trans smaller bound
    have bBound := inner_size b d hb hd reduced
    have dBound := inner_size d b hd hb (by simpa only [Int.mul_comm d b, Int.mul_comm (2*b-1) (2*d-1)] using reduced)
    have aBound := endpoint_size a b c d hb (by omega) hd bound
    have cBound := endpoint_size c d a b hd (by omega) hb opposite
    omega

/-- Two disjoint complete bipartite components with these binary labels
and no other crossings cannot occur at a counterexample's all-loop corner. -/
theorem detects_of_all_loop_disjoint_two_types (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (unit : jonesCoefficient b = oneCoefficient)
    (row column : Fin b.word.length → Bool × Bool)
    (entries : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      cornerConflictEntry b base i j = binaryPairDot (row i) (column j))
    (a b₁ c d : Nat) (ha : 0 < a) (hb : 0 < b₁) (hc : 0 < c) (hd : 0 < d)
    (left : ((cornerLoopSide b base side).map row).Perm
      (List.replicate a (true,false) ++ List.replicate b₁ (false,true)))
    (right : ((cornerLoopSide b base (!side)).map column).Perm
      (List.replicate c (true,false) ++ List.replicate d (false,true))) :
    IsUnknot b := by
  have determinant := unit_binaryConflictDeterminant b knot base side allLoops unit row column entries
  dsimp only at determinant
  rw [binaryConflictDeterminant_perm left right, binaryConflictDeterminant_disjoint] at determinant
  have bound := disjoint_sizes a b₁ c d (by omega) (by omega) (by omega) (by omega) determinant
  have length := typeLength b base side allLoops row column
  rw [left.length_eq, right.length_eq] at length
  simp only [List.length_append, List.length_replicate] at length
  exact TwelveCrossing.detects_for_word_length_le_twelve b (by omega) knot unit

/-- In a four-type path with matching singleton status at the endpoints,
the determinant bounds the entire word by ten crossings. -/
theorem detects_of_all_loop_four_type_path_equal_endpoints (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (unit : jonesCoefficient b = oneCoefficient)
    (row column : Fin b.word.length → Bool × Bool)
    (entries : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      cornerConflictEntry b base i j = binaryPairDot (row i) (column j))
    (a b₁ c d : Nat) (ha : 0 < a) (hb : 0 < b₁) (hc : 0 < c) (hd : 0 < d)
    (left : ((cornerLoopSide b base side).map row).Perm
      (List.replicate a (true,false) ++ List.replicate b₁ (false,true)))
    (right : ((cornerLoopSide b base (!side)).map column).Perm
      (List.replicate c (false,true) ++ List.replicate d (true,true)))
    (same : a = 1 ↔ c = 1) :
    IsUnknot b := by
  have determinant := unit_binaryConflictDeterminant b knot base side allLoops unit row column entries
  dsimp only at determinant
  rw [binaryConflictDeterminant_perm left right, binaryConflictDeterminant_four_type_path] at determinant
  have bound := path_sizes_of_equal_endpoints a b₁ c d (by omega) (by omega) (by omega) (by omega)
    (by
      constructor
      · intro eq
        have h := same.mp (by omega)
        omega
      · intro eq
        have h := same.mpr (by omega)
        omega)
    determinant
  have length := typeLength b base side allLoops row column
  rw [left.length_eq, right.length_eq] at length
  simp only [List.length_append, List.length_replicate] at length
  exact TwelveCrossing.detects_for_word_length_le_twelve b (by omega) knot unit

private theorem five_type_sizes (a b c d e : Int)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (unit : let det := (a*c-1)*(b*d-1) + e*(a*(b*c-1)+b*(a*d-1))
      det = 1 ∨ det = -1) :
    a + b + c + d + e ≤ 9 := by
  dsimp only at unit
  have lower {x y : Int} (hx : 1 ≤ x) (hy : 0 ≤ y) : y ≤ x*y := by
    simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right hx hy
  have ac := lower ha (show 0 ≤ c by omega)
  have bd := lower hb (show 0 ≤ d by omega)
  have bc := lower hb (show 0 ≤ c by omega)
  have ad := lower ha (show 0 ≤ d by omega)
  have cb : b ≤ b*c := by
    simpa only [Int.mul_comm b c] using lower hc (show 0 ≤ b by omega)
  have da : a ≤ a*d := by
    simpa only [Int.mul_comm a d] using lower hd (show 0 ≤ a by omega)
  have first := lower ha (show 0 ≤ b*c-1 by omega)
  have second := lower hb (show 0 ≤ a*d-1 by omega)
  let increment := a*(b*c-1)+b*(a*d-1)
  have nonneg : 0 ≤ increment := by dsimp [increment]; omega
  have positive : 1 ≤ increment := by
    apply Classical.byContradiction
    intro small
    dsimp [increment] at small
    have aOne : a = 1 := by omega
    have bOne : b = 1 := by omega
    have cOne : c = 1 := by omega
    have dOne : d = 1 := by omega
    simp [aOne, bOne, cOne, dOne] at unit
  have baseNonneg := Int.mul_nonneg (show 0 ≤ a*c-1 by omega) (show 0 ≤ b*d-1 by omega)
  have incLe := lower he nonneg
  have eLe : e ≤ e*increment := by
    simpa only [Int.mul_comm e increment] using lower positive (show 0 ≤ e by omega)
  change (a*c-1)*(b*d-1)+e*increment = 1 ∨ (a*c-1)*(b*d-1)+e*increment = -1 at unit
  have incOne : increment ≤ 1 := by omega
  dsimp [increment] at incOne
  omega

/-- An all-loop corner with the two-by-three rank-two type assignment
has at most nine crossings when its Jones polynomial is a unit. -/
theorem detects_of_all_loop_five_types (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (unit : jonesCoefficient b = oneCoefficient)
    (row column : Fin b.word.length → Bool × Bool)
    (entries : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      cornerConflictEntry b base i j = binaryPairDot (row i) (column j))
    (a b₁ c d e : Nat) (ha : 0 < a) (hb : 0 < b₁) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (left : ((cornerLoopSide b base side).map row).Perm
      (List.replicate a (true,false) ++ List.replicate b₁ (false,true)))
    (right : ((cornerLoopSide b base (!side)).map column).Perm
      ((List.replicate c (true,false) ++ List.replicate d (false,true)) ++ List.replicate e (true,true))) :
    IsUnknot b := by
  have determinant := unit_binaryConflictDeterminant b knot base side allLoops unit row column entries
  dsimp only at determinant
  rw [binaryConflictDeterminant_perm left right, binaryConflictDeterminant_five_types] at determinant
  have bound := five_type_sizes a b₁ c d e (by omega) (by omega) (by omega) (by omega) (by omega) determinant
  have length := typeLength b base side allLoops row column
  rw [left.length_eq, right.length_eq] at length
  simp only [List.length_append, List.length_replicate] at length
  exact TwelveCrossing.detects_for_word_length_le_twelve b (by omega) knot unit

private theorem long_path_with_left_singleton (b c d : Int)
    (hb : 1 ≤ b) (hc : 2 ≤ c) (hd : 1 ≤ d) (long : 12 < 1+b+c+d)
    (unit : (d-1)*(b*c-1)-b*d = 1 ∨ (d-1)*(b*c-1)-b*d = -1) :
    (b = 1 ∧ d = 1) ∨ (c = 2 ∧ d = 2) ∨ (c = 2 ∧ b = 1) := by
  let k := (d-1)*(c-1)-1
  have relation : b*k = d ∨ b*k = d-2 := by
    have expand : (d-1)*(b*c-1)-b*d = b*k-d+1 := by dsimp [k]; grind
    rw [expand] at unit
    omega
  by_cases dOne : d = 1
  · have eval : k = -1 := by simp [k, dOne]
    rw [eval, Int.mul_neg, Int.mul_one] at relation
    exact .inl ⟨by omega, dOne⟩
  by_cases cTwo : c = 2
  · subst c
    by_cases dTwo : d = 2
    · exact .inr (.inl ⟨rfl, dTwo⟩)
    by_cases bOne : b = 1
    · exact .inr (.inr ⟨rfl, bOne⟩)
    have eval : k = d-2 := by simp [k]; omega
    have kPos : 1 ≤ k := by omega
    have lower := Int.mul_le_mul_of_nonneg_right (show 2 ≤ b by omega) (show 0 ≤ k by omega)
    have bLower := Int.mul_le_mul_of_nonneg_left kPos (show 0 ≤ b by omega)
    rw [Int.mul_one] at bLower
    omega
  · have dLower := Int.mul_le_mul_of_nonneg_left (show 2 ≤ c-1 by omega) (show 0 ≤ d-1 by omega)
    have cLower := Int.mul_le_mul_of_nonneg_right (show 1 ≤ d-1 by omega) (show 0 ≤ c-1 by omega)
    rw [Int.mul_comm (d-1) 2] at dLower
    rw [Int.one_mul] at cLower
    have bounds : 2*d-3 ≤ k ∧ c-2 ≤ k := by dsimp [k]; omega
    have kPos : 1 ≤ k := by omega
    have kLower := Int.mul_le_mul_of_nonneg_right hb (show 0 ≤ k by omega)
    have bLower := Int.mul_le_mul_of_nonneg_left kPos (show 0 ≤ b by omega)
    rw [Int.one_mul] at kLower
    rw [Int.mul_one] at bLower
    omega

/-- An endpoint of multiplicity one leaves just these three possibilities
for the other multiplicities in a long four-type path. -/
def fourTypePathSingletonFamilies (inner endpoint otherInner : Nat) : Prop :=
  (inner = 1 ∧ otherInner = 1) ∨ (endpoint = 2 ∧ otherInner = 2) ∨ (endpoint = 2 ∧ inner = 1)

/-- The determinant restricts any all-loop unit-Jones four-type path
longer than twelve crossings to a singleton endpoint and one of three
multiplicity families. The second disjunct reverses the path. -/
theorem long_all_loop_four_type_path_families (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (unit : jonesCoefficient b = oneCoefficient)
    (row column : Fin b.word.length → Bool × Bool)
    (entries : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      cornerConflictEntry b base i j = binaryPairDot (row i) (column j))
    (a b₁ c d : Nat) (ha : 0 < a) (hb : 0 < b₁) (hc : 0 < c) (hd : 0 < d)
    (left : ((cornerLoopSide b base side).map row).Perm
      (List.replicate a (true,false) ++ List.replicate b₁ (false,true)))
    (right : ((cornerLoopSide b base (!side)).map column).Perm
      (List.replicate c (false,true) ++ List.replicate d (true,true)))
    (long : 12 < b.word.length) :
    (a = 1 ∧ 2 ≤ c ∧ fourTypePathSingletonFamilies b₁ c d) ∨
      (c = 1 ∧ 2 ≤ a ∧ fourTypePathSingletonFamilies d a b₁) := by
  have determinant := unit_binaryConflictDeterminant b knot base side allLoops unit row column entries
  dsimp only at determinant
  rw [binaryConflictDeterminant_perm left right, binaryConflictDeterminant_four_type_path] at determinant
  have length := typeLength b base side allLoops row column
  rw [left.length_eq, right.length_eq] at length
  simp only [List.length_append, List.length_replicate] at length
  have unequal : ¬ (a = 1 ↔ c = 1) := by
    intro same
    have lifted : (a : Int) = 1 ↔ (c : Int) = 1 := by
      constructor
      · intro eq
        have h := same.mp (by omega)
        omega
      · intro eq
        have h := same.mpr (by omega)
        omega
    have bound := path_sizes_of_equal_endpoints a b₁ c d (by omega) (by omega) (by omega) (by omega) lifted determinant
    omega
  have lower (x y z : Nat) (hx : 0 < x) (hy : 2 ≤ y) (hz : 0 < z)
      (large : 12 < 1+x+y+z)
      (det : ((z : Int)-1)*((x : Int)*y-1)-(x : Int)*z = 1 ∨
        ((z : Int)-1)*((x : Int)*y-1)-(x : Int)*z = -1) :
      fourTypePathSingletonFamilies x y z := by
    have families := long_path_with_left_singleton x y z (by omega) (by omega) (by omega) (by omega) det
    unfold fourTypePathSingletonFamilies
    omega
  by_cases single : a = 1
  · have far : 2 ≤ c := by
      by_cases cOne : c = 1
      · exact (unequal ⟨fun _ => cOne, fun _ => single⟩).elim
      · omega
    refine .inl ⟨single, far, lower b₁ c d hb far hd (by omega) ?_⟩
    simpa [single] using determinant
  · have cOne : c = 1 := by
      apply Classical.byContradiction
      intro cNot
      exact unequal ⟨fun h => (single h).elim, fun h => (cNot h).elim⟩
    refine .inr ⟨cOne, by omega, lower d a b₁ hd (by omega) hb (by omega) ?_⟩
    simpa only [cOne, Int.natCast_one, Int.mul_one, Int.mul_comm (d : Int) a,
      Int.mul_comm ((b₁ : Int)-1) ((a : Int)*d-1), Int.mul_comm (d : Int) b₁] using determinant

end Jones.Khovanov.Adequacy
