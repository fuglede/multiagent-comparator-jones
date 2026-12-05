import Proofs.LaurentConvolution
import Init.Data.List.MinMax
import Init.Data.Int.DivMod.Lemmas

/-!
# Units of the Laurent coefficient convolution

For nonzero polynomials, the extremal degrees add under convolution.
This holds for term lists containing duplicate or canceling degrees.
-/

namespace Jones.SparseLaurent

private theorem nodup_eraseDups (ds : List Int) : ds.eraseDups.Nodup := by
  cases ds with
  | nil => simp
  | cons d ds =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, nodup_eraseDups _⟩
termination_by ds.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private def support (p : Polynomial) : List Int :=
  (p.map Prod.fst).eraseDups.filter (fun d => coefficient p d != 0)

private theorem zero_of_degree_absent (p : Polynomial) (e : Int)
    (absent : e ∉ p.map Prod.fst) : coefficient p e = 0 := by
  induction p with
  | nil => rfl
  | cons term tail ih =>
    obtain ⟨d,a⟩ := term
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    change (if e = d then a else 0) + coefficient tail e = 0
    simp [absent.1, ih absent.2]

private theorem mem_support (p : Polynomial) (d : Int) :
    d ∈ support p ↔ coefficient p d ≠ 0 := by
  simp only [support, List.mem_filter, List.mem_eraseDups, bne_iff_ne]
  exact ⟨And.right, fun h => ⟨Classical.byContradiction (fun absent => h (zero_of_degree_absent p d absent)), h⟩⟩

private def collect (p : Polynomial) (ds : List Int) : Polynomial :=
  ds.map fun d => (d, coefficient p d)

private theorem coefficient_collect (p : Polynomial) (ds : List Int) (e : Int) (nd : ds.Nodup) :
    coefficient (collect p ds) e = if e ∈ ds then coefficient p e else 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change (if e = d then coefficient p d else 0) + coefficient (collect p ds) e =
      if e ∈ d :: ds then coefficient p e else 0
    rw [ih (List.nodup_cons.mp nd).2]
    by_cases h : e = d
    · subst e
      simp [(List.nodup_cons.mp nd).1]
    · simp [h]

private theorem collect_support (p : Polynomial) : coefficient (collect p (support p)) = coefficient p := by
  funext e
  have nd : (support p).Nodup := (nodup_eraseDups _).filter _
  rw [coefficient_collect p _ _ nd]
  simp only [mem_support]
  split <;> simp_all

private theorem convolution_at (p q : Polynomial) (e d : Int)
    (off : ∀ a ∈ support p, a ≠ d → coefficient q (e-a) = 0) :
    convolution p q e = coefficient p d * coefficient q (e-d) := by
  have oneTerm (ds : List Int) (off' : ∀ a ∈ ds, a ≠ d → coefficient q (e-a) = 0) :
      convolution (collect p ds) q e = coefficient (collect p ds) d * coefficient q (e-d) := by
    induction ds with
    | nil => simp [collect, coefficient]
    | cons a ds ih =>
      rw [show collect p (a :: ds) = (a, coefficient p a) :: collect p ds from rfl, convolution_cons_left,
        ih (fun x hx => off' x (List.mem_cons_of_mem _ hx))]
      change coefficient p a * coefficient q (e-a) + coefficient (collect p ds) d * coefficient q (e-d) =
        ((if d = a then coefficient p a else 0) + coefficient (collect p ds) d) * coefficient q (e-d)
      by_cases h : a = d
      · subst a
        simp [Int.add_mul]
      · simp [off' a List.mem_cons_self h, Ne.symm h]
  rw [← convolution_congr (collect_support p) rfl]
  exact (oneTerm _ off).trans (by rw [collect_support])

/-- The nonzero coefficient at each end of the product is the product
of the corresponding extremal coefficients of the factors. -/
theorem convolution_at_extreme (p q : Polynomial) (a b : Int)
    (bound : (∀ d, coefficient p d ≠ 0 → a ≤ d) ∧ (∀ d, coefficient q d ≠ 0 → b ≤ d) ∨
      (∀ d, coefficient p d ≠ 0 → d ≤ a) ∧ (∀ d, coefficient q d ≠ 0 → d ≤ b)) :
    convolution p q (a+b) = coefficient p a * coefficient q b := by
  rw [convolution_at p q (a+b) a, show a+b-a = b by omega]
  intro d hd different
  apply Classical.byContradiction
  intro nonzero
  have hp := (mem_support p d).mp hd
  rcases bound with ⟨left, right⟩ | ⟨left, right⟩
  · have := left d hp
    have := right (a+b-d) nonzero
    omega
  · have := left d hp
    have := right (a+b-d) nonzero
    omega

private theorem support_nonempty_left (p q : Polynomial) (unit : convolution p q = oneCoefficient) :
    support p ≠ [] := by
  intro empty
  have eq := collect_support p
  rw [empty, show collect p [] = [] from rfl] at eq
  have zero := convolution_congr eq rfl 0 (q := q) (q' := q)
  rw [convolution_nil_left, unit] at zero
  contradiction

private theorem unit_int_factors (a b : Int) (h : a*b = 1) :
    (a = 1 ∨ a = -1) ∧ a = b := by
  by_cases hn : 0 ≤ a
  · have ha := Int.eq_one_of_mul_eq_one_right hn h
    subst a
    simp at h
    exact ⟨.inl rfl, h.symm⟩
  · have hpos : 0 ≤ -a := by omega
    have hneg : (-a)*(-b) = 1 := by rw [Int.neg_mul_neg, h]
    have ha := Int.eq_one_of_mul_eq_one_right hpos hneg
    have hb : -b = 1 := by rwa [ha, Int.one_mul] at hneg
    exact ⟨.inr (by omega), by omega⟩

/-- Two integral Laurent polynomials whose convolution is one are
monomials with the same unit coefficient and opposite degrees. -/
theorem monomials_of_convolution_one (p q : Polynomial) (unit : convolution p q = oneCoefficient) :
    ∃ d a : Int, (a = 1 ∨ a = -1) ∧
      (∀ e, coefficient p e = if e = d then a else 0) ∧
      (∀ e, coefficient q e = if e = -d then a else 0) := by
  have pNe := support_nonempty_left p q unit
  have reversed : convolution q p = oneCoefficient :=
    funext fun e => (convolution_comm q p e).trans (congrFun unit e)
  have qNe := support_nonempty_left q p reversed
  obtain ⟨pa, paLeast⟩ := List.min?_eq_some_iff.mp (List.min?_eq_some_min pNe)
  obtain ⟨pb, pbGreatest⟩ := List.max?_eq_some_iff.mp (List.max?_eq_some_max pNe)
  obtain ⟨qa, qaLeast⟩ := List.min?_eq_some_iff.mp (List.min?_eq_some_min qNe)
  obtain ⟨qb, qbGreatest⟩ := List.max?_eq_some_iff.mp (List.max?_eq_some_max qNe)
  have low := convolution_at_extreme p q _ _
    (.inl ⟨fun d h => paLeast d ((mem_support p d).mpr h), fun d h => qaLeast d ((mem_support q d).mpr h)⟩)
  have high := convolution_at_extreme p q _ _
    (.inr ⟨fun d h => pbGreatest d ((mem_support p d).mpr h), fun d h => qbGreatest d ((mem_support q d).mpr h)⟩)
  have atZero {d a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) (h : oneCoefficient d = a*b) : d = 0 := by
    apply Classical.byContradiction
    intro ne
    exact (Int.mul_ne_zero ha hb) (by rwa [oneCoefficient, ite_eq_right ne, eq_comm] at h)
  rw [unit] at low high
  have loZero := atZero ((mem_support p _).mp pa) ((mem_support q _).mp qa) low
  have hiZero := atZero ((mem_support p _).mp pb) ((mem_support q _).mp qb) high
  have pOrder := paLeast _ pb
  have qOrder := qaLeast _ qb
  have sameP : (support p).max pNe = (support p).min pNe := by omega
  have sameQ : (support q).max qNe = (support q).min qNe := by omega
  rw [loZero] at low
  obtain ⟨sign, same⟩ := unit_int_factors _ _ low.symm
  refine ⟨(support p).min pNe, coefficient p ((support p).min pNe), sign, ?_, ?_⟩
  · intro e
    by_cases eq : e = (support p).min pNe
    · simp [eq]
    · rw [ite_eq_right eq]
      apply Classical.byContradiction
      intro other
      have mem := (mem_support p e).mpr other
      have := paLeast e mem
      have := pbGreatest e mem
      omega
  · have deg : -((support p).min pNe) = (support q).min qNe := by omega
    rw [deg, same]
    intro e
    by_cases eq : e = (support q).min qNe
    · simp [eq]
    · rw [ite_eq_right eq]
      apply Classical.byContradiction
      intro other
      have mem := (mem_support q e).mpr other
      have := qaLeast e mem
      have := qbGreatest e mem
      omega

end Jones.SparseLaurent
