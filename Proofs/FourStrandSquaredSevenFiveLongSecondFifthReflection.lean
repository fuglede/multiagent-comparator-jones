import Proofs.FourStrandSquaredSevenFiveLongSecondFifth
import Proofs.FourStrandSquaredSevenFiveLongSecondFifthZeroPrefix

/-! Orient the second-fifth configuration using prefix reflection. -/

namespace Jones.TL₄.FoldKernelTransfer.SecondFifth

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

/-- A seven-run unit-Jones candidate in first-to-first order with five longer runs. -/
structure Candidate where
  word : BraidWord 3
  a : KernelRun
  b : KernelRun
  c : KernelRun
  d : KernelRun
  e : KernelRun
  f : KernelRun
  g : KernelRun
  ha : a.second=false
  hb : b.second=true
  hc : c.second=false
  hd : d.second=true
  he : e.second=false
  hf : f.second=true
  hg : g.second=false
  positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies
  count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length=5
  factor : ArtinWord.ofWord word=ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])
  unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 word).flatten⟩=oneCoefficient

namespace Candidate

variable (q : Candidate)

def sign : Int := q.b.signedCopies

def prefixSum : Int := q.sign*(q.a.signedCopies+q.c.signedCopies)

def fourth : Int := q.sign*q.d.signedCopies

def fourthSixthSum : Int := q.sign*(q.d.signedCopies+q.f.signedCopies)

def fifth : Int := q.sign*q.e.signedCopies

def rawDifference : Int := q.a.signedCopies+q.c.signedCopies+q.e.signedCopies+q.g.signedCopies-
  (q.b.signedCopies+q.d.signedCopies+q.f.signedCopies)

def difference : Int := if q.sign=1 then q.rawDifference else 1-q.rawDifference

theorem bounds : ∀ k : Fin 7, let r := (#v[q.a,q.b,q.c,q.d,q.e,q.f,q.g])[k.val]
    if k=1 ∨ k=4 then r.copies=1 else 3 ≤ r.copies :=
  squared_first_seven_unitJones_fiveLong_remaining_second_fifth q.word q.a q.b q.c q.d q.e q.f q.g
    q.ha q.hb q.hc q.hd q.he q.hf q.hg q.positive q.count q.factor q.unit

theorem short_sign : q.sign=1 ∨ q.sign= -1 := q.b.signedCopies_of_single_square (q.bounds 1)

theorem short_fifth : q.fifth=1 ∨ q.fifth= -1 := by
  have shortE := q.e.signedCopies_of_single_square (q.bounds 4)
  rcases q.short_sign with hs | hs <;> rcases shortE with he | he <;> simp [fifth,hs,he]

theorem sign_square : q.sign*q.sign=1 := by rcases q.short_sign with hs | hs <;> simp [hs]

theorem scale_pair (x y : Int) : (q.sign*x)*(q.sign*y)=x*y := by
  calc
    _ = (q.sign*q.sign)*(x*y) := by ac_rfl
    _ = _ := by rw [q.sign_square,Int.one_mul]

theorem prefix_or_sum :
    (-3 ≤ q.prefixSum ∧ q.prefixSum ≤ 1) ∨
      (if q.fifth=1 then q.fourthSixthSum= -1 ∨ q.fourthSixthSum=1 ∨ q.fourthSixthSum= -3
        else q.fourthSixthSum=1 ∨ (q.fourthSixthSum=2 ∧ q.difference=1 ∧ q.prefixSum ≤ -4)) :=
  squared_first_seven_unitJones_fiveLong_second_fifth_prefix_or_sum q.word q.a q.b q.c q.d q.e q.f q.g
    q.ha q.hb q.hc q.hd q.he q.hf q.hg q.positive q.count q.factor q.unit

theorem nonzero_prefix_through_fifth : q.prefixSum+q.fifth ≠ 0 := by
  have hn := squared_first_seven_unitJones_fiveLong_prefix_nonzero q.word q.a q.b q.c q.d q.e q.f q.g
    q.ha q.hb q.hc q.hd q.he q.hf q.hg q.positive q.count q.factor q.unit
  unfold prefixSum fifth
  rw [← Int.mul_add]
  exact Int.mul_ne_zero (by have := q.short_sign; omega) hn

theorem nonzero_sum : q.fourthSixthSum ≠ 0 := by
  apply Int.mul_ne_zero (by have := q.short_sign; omega)
  exact squared_first_seven_unitJones_fiveLong_fifth_unbalanced q.word q.a q.b q.c q.d q.e q.f q.g
    q.ha q.hb q.hc q.hd q.he q.hf q.hg q.positive q.factor false q.bounds q.unit

/-- Reverse and dualize the first six runs. -/
def reflected : Candidate where
  word := squaredRunsSeed [q.f.dual,q.e.dual,q.d.dual,q.c.dual,q.b.dual,q.a.dual,q.g]
  a := q.f.dual
  b := q.e.dual
  c := q.d.dual
  d := q.c.dual
  e := q.b.dual
  f := q.a.dual
  g := q.g
  ha := by simp [KernelRun.dual,q.hf]
  hb := by simp [KernelRun.dual,q.he]
  hc := by simp [KernelRun.dual,q.hd]
  hd := by simp [KernelRun.dual,q.hc]
  he := by simp [KernelRun.dual,q.hb]
  hf := by simp [KernelRun.dual,q.ha]
  hg := q.hg
  positive := sevenSquaredPrefixReflection_positive q.a q.b q.c q.d q.e q.f q.g q.positive
  count := by
    have same : ([q.f.dual,q.e.dual,q.d.dual,q.c.dual,q.b.dual,q.a.dual,q.g].map KernelRun.copies) =
        ([q.a,q.b,q.c,q.d,q.e,q.f].map KernelRun.copies).reverse++[q.g.copies] := rfl
    have filtered (rs : List KernelRun) : (rs.filter fun r => 2 < r.copies).length =
        ((rs.map KernelRun.copies).filter fun n => 2 < n).length  := by
      simp [List.filter_map,Function.comp_def]
    rw [filtered,same,List.filter_append,List.length_append,List.filter_reverse,List.length_reverse]
    have source := q.count
    have split : [q.a,q.b,q.c,q.d,q.e,q.f,q.g]=[q.a,q.b,q.c,q.d,q.e,q.f]++[q.g] := rfl
    rw [split,filtered,List.map_append,List.filter_append,List.length_append] at source
    exact source
  factor := rfl
  unit := squared_first_seven_unitJones_dual_prefix q.word q.a q.b q.c q.d q.e q.f q.g q.hg q.factor q.unit

@[simp] theorem reflected_fifth : q.reflected.fifth=q.fifth := by
  simp [fifth,sign,reflected,Int.mul_comm,Int.neg_mul_neg]

@[simp] theorem reflected_prefix : q.reflected.prefixSum=q.fifth*q.fourthSixthSum := by
  simp only [prefixSum,sign,reflected,KernelRun.dual_signedCopies]
  rw [show -q.f.signedCopies+ -q.d.signedCopies = -(q.d.signedCopies+q.f.signedCopies) by omega,
    Int.neg_mul_neg]
  exact (q.scale_pair _ _).symm

@[simp] theorem reflected_sum : q.reflected.fourthSixthSum=q.fifth*q.prefixSum := by
  simp only [fourthSixthSum,sign,reflected,KernelRun.dual_signedCopies]
  rw [show -q.c.signedCopies+ -q.a.signedCopies = -(q.a.signedCopies+q.c.signedCopies) by omega,
    Int.neg_mul_neg]
  exact (q.scale_pair _ _).symm

private theorem reflected_sign : q.reflected.sign= -(q.sign*q.fifth) := by
  simp only [sign,reflected,KernelRun.dual_signedCopies]
  change -q.e.signedCopies= -(q.sign*(q.sign*q.e.signedCopies))
  rw [← Int.mul_assoc,q.sign_square,Int.one_mul]

private theorem reflected_rawDifference : q.reflected.rawDifference=q.rawDifference := by
  simp only [rawDifference,reflected,KernelRun.dual_signedCopies]
  omega

theorem reflected_difference_opposite (opposite : q.fifth= -1) :
    q.reflected.difference=q.difference := by
  unfold difference
  rw [q.reflected_sign,opposite,Int.mul_neg_one,Int.neg_neg,q.reflected_rawDifference]

theorem sum_not_neg_one : q.fourthSixthSum ≠ -1 := by
  intro sum
  have nonzero := q.reflected.nonzero_prefix_through_fifth
  rw [q.reflected_prefix,q.reflected_fifth,sum,Int.mul_neg_one] at nonzero
  omega

theorem nonzero_prefix : q.prefixSum ≠ 0 := by
  intro prefixZero
  have nonzero := q.reflected.nonzero_sum
  rw [q.reflected_sum,prefixZero,Int.mul_zero] at nonzero
  exact nonzero rfl

theorem sign_profile :
    q.fourth*(q.sign*q.f.signedCopies)<0 ∧
      ((q.sign*q.a.signedCopies)*q.fourth).sign=q.fifth ∧
      (q.sign*q.a.signedCopies)*(q.sign*q.c.signedCopies)<0 := by
  have ⟨df,fifthSign,ac⟩ := squared_first_seven_unitJones_fiveLong_fifth_profile
    q.word q.a q.b q.c q.d q.e q.f q.g q.ha q.hb q.hc q.hd q.he q.hf q.hg q.positive q.factor false q.bounds q.unit
  have signedUnit (i : Int) (h : i=1 ∨ i= -1) : i.sign=i := by rcases h with rfl | rfl <;> decide
  change q.e.signedCopies.sign=q.a.signedCopies.sign*q.sign.sign*q.d.signedCopies.sign at fifthSign
  rw [signedUnit _ (q.e.signedCopies_of_single_square (q.bounds 4)),signedUnit _ q.short_sign] at fifthSign
  have adSign : ((q.sign*q.a.signedCopies)*q.fourth).sign=q.fifth := by
    change ((q.sign*q.a.signedCopies)*(q.sign*q.d.signedCopies)).sign=q.sign*q.e.signedCopies
    rw [q.scale_pair,Int.sign_mul,fifthSign]
    change _ = q.sign*(q.a.signedCopies.sign*q.sign*q.d.signedCopies.sign)
    rw [show q.sign*(q.a.signedCopies.sign*q.sign*q.d.signedCopies.sign) =
      (q.sign*q.sign)*(q.a.signedCopies.sign*q.d.signedCopies.sign) by ac_rfl,q.sign_square,Int.one_mul]
  exact ⟨by simpa only [fourth,q.scale_pair] using df,adSign,by rwa [q.scale_pair]⟩

theorem reflected_fourth_negative (opposite : q.fifth= -1) (pos : 0 < q.fourth) :
    q.reflected.fourth < 0 := by
  have ⟨_,adSign,ac⟩ := q.sign_profile
  have an := Int.neg_of_mul_neg_left (Int.neg_of_sign_eq_neg_one (adSign.trans opposite)) pos
  have cpos := Int.pos_of_mul_neg_right ac an
  have hs : q.reflected.sign=q.sign := by rw [q.reflected_sign,opposite,Int.mul_neg_one,Int.neg_neg]
  change q.reflected.sign*q.c.dual.signedCopies < 0
  rw [hs,KernelRun.dual_signedCopies,Int.mul_neg]
  exact Int.neg_neg_of_pos cpos

def central : Prop := -3 ≤ q.prefixSum ∧ q.prefixSum ≤ 1

/-- Reflection puts at least one of the two words into the central prefix range. -/
theorem central_or_reflected : q.central ∨ q.reflected.central := by
  rcases q.prefix_or_sum with central | outside
  · exact .inl central
  right
  unfold Candidate.central
  rw [q.reflected_prefix]
  rcases q.short_fifth with hp | hn
  · rw [hp,Int.one_mul]
    rw [ite_eq_left hp] at outside
    omega
  · rw [hn,Int.neg_one_mul]
    rw [ite_eq_right (by omega : q.fifth ≠ 1)] at outside
    omega

/-- For opposite singles and negative prefix at most minus two, a
positive fourth exponent with positive sum can be restricted as shown. -/
def oriented : Prop :=
  q.fifth= -1 → q.prefixSum ≤ -2 → 0 < q.fourth → 1 ≤ q.fourthSixthSum →
    q.prefixSum= -2 ∧ q.difference=1 ∧ 4 ≤ q.fourthSixthSum

private theorem orient_central (central : q.central) :
    ∃ r : Candidate, r.central ∧ r.oriented := by
  by_cases test : q.fifth= -1 ∧ q.prefixSum ≤ -2 ∧ 0 < q.fourth ∧ 1 ≤ q.fourthSixthSum
  · obtain ⟨he,hp,hd,ht⟩ := test
    by_cases dualCentral : q.reflected.central
    · exact ⟨q.reflected,dualCentral,fun _ _ positive _ =>
        False.elim (Int.not_lt_of_ge (Int.le_of_lt (q.reflected_fourth_negative he hd)) positive)⟩
    · refine ⟨q,central,?_⟩
      intro _ _ _ _
      have cases := q.reflected.prefix_or_sum.resolve_left dualCentral
      rw [q.reflected_fifth,he] at cases
      simp only [show (-1:Int) ≠ 1 by decide,ite_false,q.reflected_sum,q.reflected_prefix,
        he,Int.neg_one_mul,q.reflected_difference_opposite he] at cases
      omega
  · exact ⟨q,central,fun he hp hd ht => False.elim (test ⟨he,hp,hd,ht⟩)⟩

include q in
theorem exists_oriented : ∃ r : Candidate, r.central ∧ r.oriented := by
  rcases q.central_or_reflected with central | dual
  · exact q.orient_central central
  · exact q.reflected.orient_central dual

end Candidate
end Jones.TL₄.FoldKernelTransfer.SecondFifth
