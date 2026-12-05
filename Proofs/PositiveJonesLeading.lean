import Proofs.CapSupportBound
import Proofs.CoxeterClosureComponents
import Proofs.JonesCoefficientSupport

/-!
# The first two possible Laurent coefficients of a positive braid

At the second degree, each generator contributes the signed sum
over nonempty cap sets supported on that generator. The all-vertical
state contributes one term per gap.
-/

namespace Jones.PositiveJonesLeading

open CoxeterBraid SmoothingOrientation CapSupportBound CoefficientSupport DisjointCapSwitch

private abbrev State (n : Nat) := List (SmoothRow n)

private def smoothings : List (Fin n) → List (State n)
  | [] => [[]]
  | i::xs => (smoothings xs).flatMap fun rs => [(i,false)::rs,(i,true)::rs]

private theorem states_positive (xs : List (Fin n)) :
    bracketStates (positiveWord xs) =
      (smoothings xs).map fun rs => (rs.map toRouting,(xs.length : Int)-2*(capCount rs : Int)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change bracketStates (⟨i,.positive⟩ :: positiveWord xs) = _
    rw [bracketStates,ih]
    simp only [smoothings,List.flatMap_map,List.map_flatMap]
    apply congrArg ((smoothings xs).flatMap)
    funext rs
    simp only [List.map_cons,List.map_nil,List.length_cons,Int.natCast_succ,Sign.exponent,capCount,
      List.countP_cons,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero,toRouting]
    rw [show ∀ x y : Int, x+1-2*(y+1) = x-2*y-1 by intro x y; omega,
      show ∀ x y : Int, x+1-2*y = x-2*y+1 by intro x y; omega]

private theorem positive_writhe (xs : List (Fin n)) :
    Khovanov.writhe (positiveWord xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change 1 + Khovanov.writhe (positiveWord xs) = ((xs.length+1 : Nat) : Int)
    rw [ih,Int.natCast_succ,Int.add_comm]

/-- The upper possible exponent in the bracket variable for a positive word. -/
def topExponent (gaps length : Nat) : Int := 2*((gaps : Int)-length)

private def weight (offset : Int) (rs : State n) : Int :=
  loopPowerCoefficient (componentCount (rs.map toRouting)-1) (2*((n : Int)+capCount rs)+offset)

private theorem coefficient_positive (xs : List (Fin n)) (offset : Int) :
    jonesCoefficient ⟨n,positiveWord xs⟩ (topExponent n xs.length + offset) =
      Khovanov.paritySign xs.length * ((smoothings xs).map (weight offset)).sum := by
  change Khovanov.paritySign (Khovanov.writhe (positiveWord xs)) *
    ((bracketStates (positiveWord xs)).map fun (rs,e) =>
      loopPowerCoefficient (componentCount rs-1) (topExponent n xs.length + offset +
        3 * Khovanov.writhe (positiveWord xs) - e)).sum = _
  rw [positive_writhe,states_positive]
  simp only [List.map_map,Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro rs _
  unfold weight topExponent
  congr 1
  omega

private theorem loop_top (k : Nat) : loopPowerCoefficient k (2*(k : Int)) = (-1 : Int)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [loopPowerCoefficient,
      show 2*((k+1 : Nat) : Int)-2 = 2*(k : Int) by omega,ih,
      loopPowerCoefficient_outside k _ (.inr (by omega)),Int.pow_succ]
    simp

private theorem loop_next (k : Nat) :
    loopPowerCoefficient k (2*(k : Int)-4) = (-1 : Int)^k * (k : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [loopPowerCoefficient,
      show 2*((k+1 : Nat) : Int)-4-2 = 2*(k : Int)-4 by omega,ih,
      show 2*((k+1 : Nat) : Int)-4+2 = 2*(k : Int) by omega,loop_top,Int.pow_succ,Int.natCast_succ]
    simp [Int.mul_add,Int.neg_mul]
    omega

private theorem count_zero_of_empty_support (rs : State n) (empty : capSupport rs = []) :
    capCount rs = 0 := by
  by_cases zero : capCount rs = 0
  · exact zero
  · have positive : 0 < rs.countP Prod.snd := Nat.pos_of_ne_zero zero
    obtain ⟨⟨i,b⟩,member,flag⟩ := List.countP_pos_iff.mp positive
    change b = true at flag
    subst b
    have := (mem_capSupport rs i).mpr member
    simp [empty] at this

private theorem count_pos_of_support (rs : State n) {i : Fin n} (member : i ∈ capSupport rs) :
    0 < capCount rs :=
  List.countP_pos_iff.mpr ⟨(i,true),(mem_capSupport rs i).mp member,rfl⟩

private theorem disjoint_of_support (rs : State n)
    (same : ∀ i ∈ capSupport rs, ∀ j ∈ capSupport rs, i = j) : DisjointCaps rs := by
  intro i j hi hj different
  exact (different (same i ((mem_capSupport rs i).mpr hi) j ((mem_capSupport rs j).mpr hj))).elim

private theorem circles_no_cap (rs : State n) (empty : capSupport rs = []) :
    componentCount (rs.map toRouting) = n+1 := by
  have disjoint := disjoint_of_support rs (by simp [empty])
  have h := (components_add_support rs).2 disjoint
  simpa [empty,count_zero_of_empty_support rs empty] using h

private theorem weight_top (rs : State n) :
    weight 0 rs = if capSupport rs = [] then (-1 : Int)^n else 0 := by
  cases eq : capSupport rs with
  | nil =>
    simp only [weight,ite_true,circles_no_cap rs eq,count_zero_of_empty_support rs eq,
      Nat.add_sub_cancel,Int.natCast_zero,Int.add_zero,loop_top]
  | cons i tail =>
    have bound := (components_add_support rs).1
    rw [eq,List.length_cons] at bound
    have pos := count_pos_of_support rs (eq ▸ List.mem_cons_self : i ∈ capSupport rs)
    simp only [weight,List.cons_ne_nil,ite_false]
    exact loopPowerCoefficient_outside _ _ (.inr (by omega))

private def allowed (i : Fin n) (rs : State n) : Bool :=
  rs.all fun r => !r.2 || r.1 == i

private theorem allowed_iff (i : Fin n) (rs : State n) :
    allowed i rs = true ↔ ∀ j ∈ capSupport rs, j = i := by
  simp only [allowed,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,mem_capSupport]
  constructor
  · intro h j hj
    have hh := h (j,true) hj
    simp at hh
    exact hh
  · intro h r hr
    obtain ⟨j,b⟩ := r
    cases b
    · exact .inl rfl
    · exact .inr (h j hr)

private def pairWeight (i : Fin n) (rs : State n) : Int :=
  if allowed i rs then (-1 : Int)^capCount rs else 0

private theorem sum_one {α : Type} [DecidableEq α] (choices : List α) (d : α) (value : Int)
    (distinct : choices.Nodup) :
    (choices.map fun x => if x = d then value else 0).sum =
      if d ∈ choices then value else 0 := by
  induction choices with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨absent,tailDistinct⟩ := List.nodup_cons.mp distinct
    by_cases same : c = d
    · subst c
      simp [ih tailDistinct,absent]
    · simp [ih tailDistinct,same,Ne.symm same]

private theorem weight_next (rs : State n) :
    weight (-4) rs = (-1 : Int)^n * ((List.finRange n).map fun i => pairWeight i rs).sum := by
  cases eq : capSupport rs with
  | nil =>
    have one (i : Fin n) : pairWeight i rs = 1 := by
      have all := (allowed_iff i rs).mpr (by simp [eq])
      simp [pairWeight,all,count_zero_of_empty_support rs eq]
    simp only [weight,circles_no_cap rs eq,count_zero_of_empty_support rs eq,Nat.add_sub_cancel,
      Int.natCast_zero,Int.add_zero,show ∀ x : Int, x + -4 = x-4 from fun x => rfl,loop_next]
    simp [one,List.map_const',List.sum_replicate_int]
  | cons j rest =>
    cases rest with
    | nil =>
      have disjoint := disjoint_of_support rs (by simp [eq])
      have circles := (components_add_support rs).2 disjoint
      rw [eq] at circles
      have positive := count_pos_of_support rs (eq ▸ List.mem_cons_self : j ∈ capSupport rs)
      have jBound := j.isLt
      have power : componentCount (rs.map toRouting)-1+2 = n+capCount rs := by dsimp at circles; omega
      have signs : (-1 : Int)^(componentCount (rs.map toRouting)-1) =
          (-1 : Int)^n * (-1 : Int)^capCount rs := by
        calc
          _ = (-1 : Int)^(componentCount (rs.map toRouting)-1+2) := by simp [Int.pow_add]
          _ = _ := by rw [power,Int.pow_add]
      have single (i : Fin n) : pairWeight i rs = if i = j then (-1 : Int)^capCount rs else 0 := by
        have only := allowed_iff i rs
        rw [eq] at only
        by_cases same : i = j
        · have flag := only.mpr (by simp [same])
          subst i
          simp [pairWeight,flag]
        · have flag : allowed i rs ≠ true := fun h => same ((only.mp h j (by simp)).symm)
          simp [pairWeight,flag,same]
      unfold weight
      rw [show 2*((n : Int)+capCount rs)+(-4) = 2*((componentCount (rs.map toRouting)-1 : Nat) : Int) by omega,
        loop_top,signs]
      simp only [single]
      rw [sum_one _ _ _ (List.nodup_finRange n)]
      simp
    | cons k ks =>
      have bound := (components_add_support rs).1
      rw [eq,List.length_cons,List.length_cons] at bound
      have different : j ≠ k := by
        have distinct := capSupport_nodup rs
        rw [eq] at distinct
        exact fun h => (List.nodup_cons.mp distinct).1 (h ▸ List.mem_cons_self)
      have zero (i : Fin n) : pairWeight i rs = 0 := by
        have flag : allowed i rs ≠ true := by
          intro h
          have all := (allowed_iff _ _).mp h
          exact different ((all j (eq ▸ List.mem_cons_self)).trans
            ((all k (eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)).symm))
        simp [pairWeight,flag]
      unfold weight
      rw [loopPowerCoefficient_outside _ _ (.inr (by omega))]
      simp [zero,List.map_const',List.sum_replicate_int]

private theorem sum_flatMap (xs : List α) (f : α → List Int) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons,ih]

private theorem sum_distrib (xs : List α) (f g : α → Int) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_mul (xs : List α) (a : Int) (f : α → Int) :
    (xs.map fun x => a * f x).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

private theorem sum_swap (xs : List α) (ys : List β) (f : α → β → Int) :
    (xs.map fun x => (ys.map (f x)).sum).sum = (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp [List.map_const',List.sum_replicate_int]
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,sum_distrib]

private theorem sum_pairWeight (i : Fin n) (xs : List (Fin n)) :
    ((smoothings xs).map (pairWeight i)).sum = if i ∈ xs then 0 else 1 := by
  induction xs with
  | nil => simp [smoothings,pairWeight,allowed,capCount]
  | cons j xs ih =>
    simp only [smoothings,List.map_flatMap,sum_flatMap,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Int.add_zero]
    have falseWeight (rs : State n) : pairWeight i ((j,false)::rs) = pairWeight i rs := by
      simp [pairWeight,allowed,capCount]
    have trueWeight (rs : State n) :
        pairWeight i ((j,true)::rs) = if j = i then -pairWeight i rs else 0 := by
      by_cases same : j = i <;> simp [same,pairWeight,allowed,capCount,Int.pow_succ] <;> split <;> simp
    simp only [falseWeight,trueWeight]
    by_cases same : j = i
    · subst j
      simp [Int.add_right_neg,List.map_const',List.sum_replicate_int]
    · simpa [same,Ne.symm same] using ih

private theorem sum_top (xs : List (Fin n)) :
    ((smoothings xs).map (weight 0)).sum = (-1 : Int)^n := by
  induction xs with
  | nil => simp [smoothings,weight_top,capSupport]
  | cons j xs ih =>
    simp only [smoothings,List.map_flatMap,sum_flatMap,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Int.add_zero]
    have vertical (rs : State n) : weight 0 ((j,false)::rs) = weight 0 rs := by
      rw [weight_top,weight_top]
      rfl
    have cap (rs : State n) : weight 0 ((j,true)::rs) = 0 := by
      have mem : j ∈ capSupport ((j,true)::rs) := (mem_capSupport _ _).mpr List.mem_cons_self
      have nonempty : capSupport ((j,true)::rs) ≠ [] := List.ne_nil_of_mem mem
      simp [weight_top,nonempty]
    simpa only [vertical,cap,Int.add_zero] using ih

/-- A positive braid has no coefficients above its top possible degree. -/
theorem coefficient_zero_above_top (xs : List (Fin n)) (e : Int)
    (above : topExponent n xs.length < e) : jonesCoefficient ⟨n,positiveWord xs⟩ e = 0 := by
  let offset := e - topExponent n xs.length
  rw [show e = topExponent n xs.length + offset by unfold offset; omega,coefficient_positive]
  have allZero (rs : State n) : weight offset rs = 0 := by
    have bound := (components_add_support rs).1
    have pos : 0 < offset := by unfold offset; omega
    unfold weight
    exact loopPowerCoefficient_outside _ _ (.inr (by omega))
  rw [show weight offset = fun _ => 0 from funext allZero]
  simp [List.map_const',List.sum_replicate_int]

/-- The top coefficient of a positive braid is a sign. -/
theorem top_coefficient (xs : List (Fin n)) :
    jonesCoefficient ⟨n,positiveWord xs⟩ (topExponent n xs.length) =
      Khovanov.paritySign xs.length * (-1 : Int)^n := by
  simpa only [Int.add_zero,sum_top] using coefficient_positive xs 0

/-- The second possible coefficient counts the unused gaps with the
same sign as the top coefficient. -/
theorem next_coefficient (xs : List (Fin n)) :
    jonesCoefficient ⟨n,positiveWord xs⟩ (topExponent n xs.length-4) =
      Khovanov.paritySign xs.length * ((-1 : Int)^n *
        ((List.finRange n).map fun i => if i ∈ xs then 0 else 1).sum) := by
  rw [Int.sub_eq_add_neg,coefficient_positive]
  rw [show weight (-4) = fun rs => (-1 : Int)^n * ((List.finRange n).map fun i => pairWeight i rs).sum from
    funext weight_next,sum_mul,sum_swap]
  simp only [sum_pairWeight]

theorem next_coefficient_zero_of_full_support (xs : List (Fin n)) (full : ∀ i, i ∈ xs) :
    jonesCoefficient ⟨n,positiveWord xs⟩ (topExponent n xs.length-4) = 0 := by
  rw [next_coefficient]
  simp [full,List.map_const',List.sum_replicate_int]

end Jones.PositiveJonesLeading
