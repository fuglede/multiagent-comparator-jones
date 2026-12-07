import Proofs.KhovanovParity

/-!
# Weighted sums of signed bidegrees

The graded Euler coefficients determine the signed sum against any
weight on quantum degrees, including a cutoff or the quantum degree
itself.
-/

namespace Jones.Khovanov

def weightedEuler (basis : BigradedBasis) (weight : Int → Int) : Int :=
  (basis.map (fun g => paritySign g.1 * weight g.2)).sum

theorem weightedEuler_append (a b : BigradedBasis) (w : Int → Int) :
    weightedEuler (a ++ b) w = weightedEuler a w + weightedEuler b w := by
  simp only [weightedEuler, List.map_append, List.sum_append_int]

theorem weightedEuler_perm {a b : BigradedBasis} (perm : a.Perm b) (w : Int → Int) :
    weightedEuler a w = weightedEuler b w := by
  simp only [weightedEuler, List.sum_eq_foldr]
  exact (perm.map _).foldr_eq' (fun x _ y _ z => by omega) 0

private theorem euler_cons (g : Int × Int) (basis : BigradedBasis) (q : Int) :
    rankEulerCoefficient (g :: basis) q =
      (if q = g.2 then paritySign g.1 else 0) + rankEulerCoefficient basis q := by
  by_cases quantum : g.2 = q
  · subst q
    by_cases even : g.1 % 2 = 0
    · simp [rankEulerCoefficient, parityRank, paritySign, even] <;> omega
    · have odd : g.1 % 2 = 1 := by omega
      simp [rankEulerCoefficient, parityRank, paritySign, odd] <;> omega
  · have ne := Ne.symm quantum
    simp [rankEulerCoefficient, parityRank, quantum, ne]

private theorem sum_add (keys : List Int) (f g : Int → Int) :
    (keys.map (fun k => f k + g k)).sum = (keys.map f).sum + (keys.map g).sum := by
  induction keys with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_delta (keys : List Int) (nodup : keys.Nodup) (x a : Int) :
    (keys.map (fun k => if k = x then a else 0)).sum = if x ∈ keys then a else 0 := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨absent, tailNodup⟩ := List.nodup_cons.mp nodup
    by_cases eq : k = x
    · subst k
      simp [ih tailNodup, absent]
    · simp [ih tailNodup, eq, Ne.symm eq]

private theorem weightedEuler_on_keys (basis : BigradedBasis) (w : Int → Int) (keys : List Int)
    (nodup : keys.Nodup) (cover : ∀ g ∈ basis, g.2 ∈ keys) :
    weightedEuler basis w = (keys.map (fun k => rankEulerCoefficient basis k * w k)).sum := by
  induction basis with
  | nil =>
    simp only [weightedEuler, rankEulerCoefficient, parityRank, List.countP_nil, Int.natCast_zero,
      Int.sub_zero, Int.zero_mul, List.map_nil, List.sum_nil]
    clear nodup cover
    induction keys with
    | nil => rfl
    | cons k ks ih => simpa only [List.map_cons, List.sum_cons, Int.zero_add] using ih
  | cons g basis ih =>
    have member := cover g List.mem_cons_self
    have step (k : Int) : rankEulerCoefficient (g :: basis) k * w k =
        (if k = g.2 then paritySign g.1 * w g.2 else 0) + rankEulerCoefficient basis k * w k := by
      rw [euler_cons, Int.add_mul]
      by_cases eq : k = g.2
      · subst k
        simp
      · simp [eq]
    change paritySign g.1 * w g.2 + weightedEuler basis w = _
    rw [ih (fun a ha => cover a (List.mem_cons_of_mem _ ha))]
    simp only [step, sum_add, sum_delta _ nodup, member, ite_true]

private theorem nodup_cover (xs : List Int) : ∃ keys : List Int, keys.Nodup ∧ xs ⊆ keys := by
  induction xs with
  | nil => exact ⟨[], by simp, fun _ h => (List.not_mem_nil h).elim⟩
  | cons a xs ih =>
    obtain ⟨keys, nd, cover⟩ := ih
    by_cases inKeys : a ∈ keys
    · exact ⟨keys, nd, fun _ h => (List.mem_cons.mp h).elim (fun eq => eq ▸ inKeys) (fun ht => cover ht)⟩
    · refine ⟨a :: keys, List.nodup_cons.mpr ⟨inKeys, nd⟩, ?_⟩
      exact fun _ h => (List.mem_cons.mp h).elim (fun eq => List.mem_cons.mpr (.inl eq))
        (fun h => List.mem_cons_of_mem _ (cover h))

/-- When the graded Euler polynomial is the unit, every signed weighted
sum equals the weight of degree zero. -/
theorem weightedEuler_unit (basis : BigradedBasis) (unit : rankEulerCoefficient basis = oneCoefficient)
    (weight : Int → Int) : weightedEuler basis weight = weight 0 := by
  obtain ⟨keys, nodup, cover⟩ := nodup_cover (0 :: basis.map Prod.snd)
  have covers (g) (hg : g ∈ basis) : g.2 ∈ keys :=
    cover (List.mem_cons_of_mem _ (List.mem_map_of_mem hg))
  have zero_mem : (0 : Int) ∈ keys := cover List.mem_cons_self
  rw [weightedEuler_on_keys basis weight keys nodup covers, unit]
  have term (k : Int) : oneCoefficient k * weight k = if k = 0 then weight 0 else 0 := by
    by_cases eq : k = 0
    · subst k
      simp [oneCoefficient]
    · simp [oneCoefficient, eq]
  simp only [term, sum_delta _ nodup, zero_mem, ite_true]

end Jones.Khovanov
