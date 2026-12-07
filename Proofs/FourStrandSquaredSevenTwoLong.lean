import Init.Data.Nat.Sqrt.Lemmas
import Proofs.FourStrandModularTrace
import Proofs.FourStrandSquaredSevenRuns
import Proofs.FourStrandSquaredSixRunArithmetic
import Proofs.FourStrandSquaredRunDerivatives

/-!
# Seven squared runs with two longer runs

With five signed exponents fixed, the difference equation determines the
second unknown exponent as an affine function of the first. The area
equation has degree at most two in the remaining unknown. An identically
zero area equation is handled by finding the residue classes that meet
the two linear sign bounds imposed by the capped degree tests.
-/

namespace Jones.TL₄.FoldKernelTransfer

private abbrev Shape := Fin 7 → Int

private theorem fin_seven (i : Fin 7) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  have range := i.isLt
  have values : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
  rcases values with eq | eq | eq | eq | eq | eq | eq
  · exact Or.inl (Fin.ext eq)
  · exact Or.inr (Or.inl (Fin.ext eq))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext eq)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext eq))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext eq)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext eq))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext eq))))))

private def balance (w : Shape) : Int := w 0-w 1+w 2-w 3+w 4-w 5+w 6

private def area (w : Shape) : Int := w 0*w 1+(w 0+w 2)*w 3+(w 0+w 2+w 4)*w 5

private def positionSign (i : Fin 7) : Int := if i=1 ∨ i=3 ∨ i=5 then -1 else 1

private def replace (w : Shape) (i : Fin 7) (x : Int) : Shape := fun k => if k=i then x else w k

private theorem balance_replace (w : Shape) (i : Fin 7) (x : Int) :
    balance (replace w i x) = balance w + positionSign i * (x-w i) := by
  rcases fin_seven i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [balance,replace,positionSign] <;> omega

private def slope (i j : Fin 7) : Int := -(positionSign j*positionSign i)

private theorem slope_sign (i j : Fin 7) : slope i j=1 ∨ slope i j= -1 := by
  unfold slope positionSign
  split <;> split <;> decide

private def offset (i j : Fin 7) (w : Shape) (z : Int) : Int :=
  positionSign j*(z-balance (replace (replace w i 0) j 0))

private def fill (i j : Fin 7) (w : Shape) (z x : Int) : Shape :=
  replace (replace w i x) j (slope i j*x+offset i j w z)

private theorem fill_recovers (w : Shape) (i j : Fin 7) (distinct : i ≠ j) :
    fill i j (replace (replace w i 0) j 0) (balance w) (w i) = w := by
  have ji := Ne.symm distinct
  have y : slope i j*w i + offset i j (replace (replace w i 0) j 0) (balance w) = w j := by
    simp [slope,offset,balance_replace,replace,distinct,ji,positionSign]
    split <;> split <;> grind only
  rw [fill,y]
  funext k
  by_cases kj : k=j
  · simp [replace,kj]
  · simp [replace,kj]
    split <;> simp_all

private def quadratic (i j : Fin 7) : Int := if positionSign i=1 ∧ positionSign j= -1 then 1 else 0

private theorem quadratic_cases (i j : Fin 7) : quadratic i j=0 ∨ quadratic i j=1 := by
  unfold quadratic
  split <;> decide

private theorem area_fill (i j : Fin 7) (ordered : i.val < j.val) (w : Shape) (z x : Int) :
    let A := quadratic i j
    let C := area (fill i j w z 0)
    let B := area (fill i j w z 1)-C-A
    area (fill i j w z x) = A*x*x+B*x+C := by
  rcases fin_seven i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin_seven j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (exfalso; exact (by decide : ¬ _) ordered) |
    (simp [quadratic,fill,area,replace,slope,positionSign]; grind only)

private def roots (A B C : Int) : List Int :=
  if A = 0 then
    if B = 0 ∨ (-C)%B ≠ 0 then [] else [-C/B]
  else
    let disc := B*B-4*C
    if disc < 0 then []
    else
      let s : Int := disc.toNat.sqrt
      if s*s = disc then [(-B+s)/2,(-B-s)/2] else []

private theorem sqrt_square (x : Nat) : (x*x).sqrt=x := by
  have lo := Nat.mul_self_le_mul_self_iff.mp (Nat.sqrt_le (x*x))
  have hi := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_succ_sqrt (x*x))
  omega

private theorem roots_cover {A B C x : Int} (leading : A=0 ∨ A=1)
    (nonzero : ¬ (A=0 ∧ B=0 ∧ C=0)) (root : A*x*x+B*x+C=0) : x ∈ roots A B C := by
  rcases leading with rfl | rfl
  · have bn : B ≠ 0 := by
      intro zero
      apply nonzero
      refine ⟨rfl,zero,?_⟩
      simpa [zero] using root
    have eq : -C = x*B := by grind only
    simp [roots,bn,eq,Int.mul_ediv_cancel _]
  · have eq : B*B-4*C = (2*x+B)*(2*x+B) := by grind only
    have nonneg : 0 ≤ B*B-4*C := by rw [eq,← Int.natAbs_mul_self]; omega
    have abs : ((B*B-4*C).toNat).sqrt = (2*x+B).natAbs := by
      rw [eq,← Int.natAbs_mul_self]
      exact sqrt_square (2*x+B).natAbs
    have dsq : ((2*x+B).natAbs:Int)*(2*x+B).natAbs = B*B-4*C := by
      rw [eq,Int.natAbs_mul_self']
    simp only [roots,Int.reduceEq,ite_false,Int.not_lt.mpr nonneg,abs,dsq,ite_true,List.mem_cons]
    rcases Int.natAbs_eq (2*x+B) with positive | negative
    · left; omega
    · right; omega

/-- Candidate integer roots for a nonzero affine or monic quadratic equation. -/
def sevenSquaredAreaRoots (A B C : Int) : List Int := roots A B C

/-- Every integer root is in the candidate list. -/
theorem mem_sevenSquaredAreaRoots {A B C x : Int} (leading : A=0 ∨ A=1)
    (nonzero : ¬ (A=0 ∧ B=0 ∧ C=0)) (root : A*x*x+B*x+C=0) :
    x ∈ sevenSquaredAreaRoots A B C := roots_cover leading nonzero root

private theorem capped_eq_upper {cap : Nat} {x : Int} (h : (cap:Int) ≤ x) :
    capSquaredExponent cap x = cap := by
  simp [capSquaredExponent,Int.min_eq_right h,Int.max_eq_right (by omega : -(cap:Int) ≤ cap)]

private theorem capped_eq_lower {cap : Nat} {x : Int} (h : x ≤ -(cap:Int)) :
    capSquaredExponent cap x = -(cap:Int) := by
  rw [capSquaredExponent,Int.min_eq_left (by omega : x ≤ cap),Int.max_eq_left h]

private def word {α : Type} (a b c d e f g : α) (i : Fin 7) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

private def entries (i j k : Fin 7) : List Int :=
  if k=i ∨ k=j then [0] else [-2,-1,1,2]

private def templatesWith (choices : Fin 7 → List Int) : List Shape :=
  (choices 0).flatMap fun a => (choices 1).flatMap fun b =>
  (choices 2).flatMap fun c => (choices 3).flatMap fun d =>
  (choices 4).flatMap fun e => (choices 5).flatMap fun f =>
  (choices 6).map fun g => word a b c d e f g

private def templates (i j : Fin 7) : List Shape := templatesWith (entries i j)

private theorem templatesWith_cover (choices : Fin 7 → List Int) (w : Shape)
    (mem : ∀ k, w k ∈ choices k) : w ∈ templatesWith choices := by
  refine List.mem_flatMap.mpr ⟨_,mem 0,List.mem_flatMap.mpr ⟨_,mem 1,List.mem_flatMap.mpr ⟨_,mem 2,
    List.mem_flatMap.mpr ⟨_,mem 3,List.mem_flatMap.mpr ⟨_,mem 4,List.mem_flatMap.mpr ⟨_,mem 5,
      List.mem_map.mpr ⟨_,mem 6,?_⟩⟩⟩⟩⟩⟩⟩
  funext k
  rcases fin_seven k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The seven-entry templates obtained by choosing each exponent from its list. -/
def sevenSquaredExponentTemplates (choices : Fin 7 → List Int) : List (Fin 7 → Int) := templatesWith choices

/-- Every pointwise choice of signed exponents is enumerated. -/
theorem mem_sevenSquaredExponentTemplates (choices : Fin 7 → List Int) (w : Fin 7 → Int)
    (mem : ∀ k, w k ∈ choices k) : w ∈ sevenSquaredExponentTemplates choices :=
  templatesWith_cover choices w mem

private theorem templates_cover (i j : Fin 7) (w : Shape) (mem : ∀ k, w k ∈ entries i j k) :
    w ∈ templates i j := templatesWith_cover _ _ mem

private theorem templatesWith_mem {choices : Fin 7 → List Int} {w : Shape} (mem : w ∈ templatesWith choices)
    (k : Fin 7) : w k ∈ choices k := by
  obtain ⟨a,ma,r₁⟩ := List.mem_flatMap.mp mem
  obtain ⟨b,mb,r₂⟩ := List.mem_flatMap.mp r₁
  obtain ⟨c,mc,r₃⟩ := List.mem_flatMap.mp r₂
  obtain ⟨d,md,r₄⟩ := List.mem_flatMap.mp r₃
  obtain ⟨e,me,r₅⟩ := List.mem_flatMap.mp r₄
  obtain ⟨f,mf,r₆⟩ := List.mem_flatMap.mp r₅
  obtain ⟨g,mg,rfl⟩ := List.mem_map.mp r₆
  rcases fin_seven k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ma
  · exact mb
  · exact mc
  · exact md
  · exact me
  · exact mf
  · exact mg

/-- The entries of an enumerated template come from its choice lists. -/
theorem sevenSquaredExponentTemplates_mem {choices : Fin 7 → List Int} {w : Fin 7 → Int}
    (mem : w ∈ sevenSquaredExponentTemplates choices) (k : Fin 7) : w k ∈ choices k :=
  templatesWith_mem mem k

private def runOf (side : Bool) (n : Int) : KernelRun :=
  ⟨side,if n < 0 then .negative else .positive,n.natAbs⟩

private theorem runOf_signed (side : Bool) (n : Int) : (runOf side n).signedCopies = n := by
  rcases Int.natAbs_eq n with pos | neg
  · have h : ¬ n < 0 := by omega
    simp [runOf,KernelRun.signedCopies,Sign.exponent,h,← pos]
  · by_cases h : n < 0
    · simp [runOf,KernelRun.signedCopies,Sign.exponent,h,← neg]
    · have eq : n = 0 := by omega
      simp [runOf,KernelRun.signedCopies,eq]

private def runs (w : Shape) : List KernelRun :=
  [runOf false (w 0),runOf true (w 1),runOf false (w 2),runOf true (w 3),
    runOf false (w 4),runOf true (w 5),runOf false (w 6)]

@[local simp] private theorem runOf_side (side : Bool) (n : Int) : (runOf side n).second = side := rfl

private theorem same_residue (w v : Shape) (h : ∀ i, w i%16 = v i%16) :
    modularSquaredRunTrace (runs w) = modularSquaredRunTrace (runs v) := by
  apply modularSquaredRunTrace_congr
  simp only [runs,List.map_cons,List.map_nil,runOf_side,runOf_signed,h]

private theorem same_residue17 (w v : Shape) (h : ∀ i, w i%4 = v i%4) :
    modularSquaredRunTrace17 (runs w) = modularSquaredRunTrace17 (runs v) := by
  apply modularSquaredRunTrace17_congr
  simp only [runs,List.map_cons,List.map_nil,runOf_side,runOf_signed,h]

private def passesBands (clipped : List KernelRun) : Bool :=
  match clipped with
  | [] => false
  | first::rest =>
    let upper := squaredForwardRunBandCoefficients first rest 4
    let lower := squaredForwardRunLowerCoefficients first rest 4
    (!decide (16 < squaredForwardRunDegreeBound first rest) || (squaredForwardRunBandCoefficients first rest 1)[0] == 0) &&
      (List.finRange 4).all fun k =>
        (!decide (16 < squaredForwardRunDegreeBound first rest-(k.val:Int)) || upper[k.val] == 0) &&
          (!decide (-2 < squaredForwardRunReciprocalDegreeBound first rest-(k.val:Int)) || lower[k.val] == 0)

private def longAt (i j : Fin 7) (w : Shape) : Bool := 2 < (w i).natAbs && 2 < (w j).natAbs

private def exceptional (i j : Fin 7) (p : Shape) (z : Int) : Bool :=
  i == 1 && j == 4 && p 0 == 1 && p 5 == -1 && p 6 == 1 &&
    ((p 2 == -1 && p 3 == 1 && z == 1) || (p 2 == -1 && p 3 == 2 && z == 0) ||
      (p 2 == -2 && p 3 == 1 && z == 0))

private def traceTest (w : Shape) : Bool := modularSquaredRunTrace (runs w) == 65533

private def traceTest17 (w : Shape) : Bool :=
  modularForwardSevenTrace17 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) == 13

private theorem traceTest17_eq (w : Shape) : traceTest17 w = (modularSquaredRunTrace17 (runs w) == 13) := by
  have traceEq := modularForwardSevenTrace17_eq
    (runOf false (w 0)) (runOf true (w 1)) (runOf false (w 2)) (runOf true (w 3))
    (runOf false (w 4)) (runOf true (w 5)) (runOf false (w 6))
    rfl rfl rfl rfl rfl rfl rfl
  simp only [runOf_signed] at traceEq
  exact congrArg (· == (13 : Fin 17)) traceEq

private def signs : List (Int × Int) := [(-3,-3),(-3,3),(3,-3),(3,3)]

private def capDirection (s : Int) : Int := if 0 < s then 1 else -1

private def residueClasses (m o s t : Int) : List Int :=
  let a := capDirection s
  let b := capDirection t
  if a = b*m then (List.range 16).map Int.ofNat
  else (List.range (b*o-5).toNat).map fun k : Nat => (a*((k:Int)+3))%16

private theorem cap_three_direction {s x : Int} (cap : capSquaredExponent 3 x = s)
    (long : s.natAbs=3) : 3 ≤ capDirection s*x := by
  have s_cases : s=3 ∨ s= -3 := Int.natAbs_eq_iff.mp long
  rcases s_cases with rfl | rfl
  · simp [capDirection]
    unfold capSquaredExponent at cap
    omega
  · simp [capDirection]
    unfold capSquaredExponent at cap
    omega

private theorem residueClasses_cover (x m o s t : Int) (hm : m=1 ∨ m= -1)
    (first : 3 ≤ capDirection s*x) (second : 3 ≤ capDirection t*(m*x+o)) :
    x%16 ∈ residueClasses m o s t := by
  let a := capDirection s
  let b := capDirection t
  have ha : a=1 ∨ a= -1 := by unfold a capDirection; split <;> decide
  have hb : b=1 ∨ b= -1 := by unfold b capDirection; split <;> decide
  by_cases same : a=b*m
  · simp only [residueClasses, show capDirection s=capDirection t*m from same,ite_true]
    exact List.mem_map.mpr ⟨(x%16).toNat,List.mem_range.mpr (by omega),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))⟩
  · change 3 ≤ a*x at first
    change 3 ≤ b*(m*x+o) at second
    have bound : a*x-3 < b*o-5 := by
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hm with hm | hm <;>
        simp [ha,hb,hm] at same first second ⊢ <;> omega
    have key : a*(((a*x-3).toNat:Int)+3)=x := by
      have hx : 0 ≤ a*x-3 := by omega
      rw [Int.toNat_of_nonneg hx]
      rcases ha with ha | ha <;> simp [ha] <;> omega
    simp only [residueClasses,show capDirection s ≠ capDirection t*m from same,ite_false]
    have range : (a*x-3).toNat < (b*o-5).toNat := by omega
    exact List.mem_map.mpr ⟨(a*x-3).toNat,List.mem_range.mpr range,congrArg (·%16) key⟩

private def rejectAffine (i j : Fin 7) (p : Shape) (z : Int) : Bool :=
  (List.range 4).all (fun n => !traceTest17 (fill i j p z n)) ||
    signs.all fun (s,t) =>
      let candidates := residueClasses (slope i j) (offset i j p z) s t
      candidates.isEmpty ||
        !passesBands (runs (replace (replace (fun k => capSquaredExponent 3 (p k)) i s) j t)) ||
          candidates.all fun n => !traceTest (fill i j p z n)

private def reject (i j : Fin 7) (p : Shape) (z : Int) : Bool :=
  let F := fun x => fill i j p z x
  let A := quadratic i j
  let C := area (F 0)
  let B := area (F 1)-C-A
  if exceptional i j p z then true
  else if A=0 ∧ B=0 ∧ C=0 then
    rejectAffine i j p z
  else
    (roots A B C).all fun x => !(longAt i j (F x) && traceTest17 (F x) && traceTest (F x))

private def checked (i j : Fin 7) : Bool := (templates i j).all fun p => reject i j p 0 && reject i j p 1

private def pairRepresentatives : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,6),(2,3),(2,6)]

private theorem runOf_recovers (r : KernelRun) (positive : 0 < r.copies) :
    runOf r.second r.signedCopies = r := by
  obtain ⟨side,sign,n⟩ := r
  change 0 < n at positive
  have pos : 0 ≤ (n:Int) := by omega
  cases sign <;> simp [runOf,KernelRun.signedCopies,Sign.exponent,positive,Int.not_lt_of_ge pos]

private theorem runOf_cap (side : Bool) (n : Int) :
    (runOf side n).capCopies 3 = runOf side (capSquaredExponent 3 n) := by
  by_cases zero : n=0
  · subst n
    rfl
  have pos : 0 < ((runOf side n).capCopies 3).copies := by
    change 0 < min n.natAbs 3
    have := Int.natAbs_ne_zero.mpr zero
    omega
  have recover := runOf_recovers ((runOf side n).capCopies 3) pos
  rw [KernelRun.capCopies_signedCopies,runOf_signed] at recover
  exact recover.symm

private theorem long_iff_cap (x : Int) : 2 < x.natAbs ↔ (capSquaredExponent 3 x).natAbs = 3 := by
  by_cases low : x ≤ -3
  · rw [capped_eq_lower (cap := 3) low]
    omega
  · by_cases high : 3 ≤ x
    · rw [capped_eq_upper (cap := 3) high]
      omega
    · have eq : capSquaredExponent 3 x = x := by
        change max (-3) (min x 3) = x
        rw [Int.min_eq_left (by omega : x ≤ 3),Int.max_eq_right (by omega)]
      rw [eq]
      omega

/-- Capping at three preserves whether a run has more than two squares. -/
theorem longSquaredExponent_iff_cap (x : Int) : 2 < x.natAbs ↔ (capSquaredExponent 3 x).natAbs = 3 :=
  long_iff_cap x

private theorem fill_compare {α : Type} (f : Int → α) (i j : Fin 7) (w : Shape) (z x y : Int)
    (first : f x = f y) (second : f (slope i j*x+offset i j w z) = f (slope i j*y+offset i j w z)) :
    ∀ k, f (fill i j w z x k) = f (fill i j w z y k) := by
  intro k
  by_cases kj : k=j
  · simpa only [fill,replace,kj,ite_true] using second
  · by_cases ki : k=i
    · have ij : i ≠ j := by intro eq; apply kj; exact ki.trans eq
      simpa only [fill,replace,kj,ki,ij,ite_true,ite_false] using first
    · simp [fill,replace,ki,kj]

private theorem reject_exceptions (i j : Fin 7) (ordered : i.val < j.val) (w : Shape) (z x : Int)
    (cert : reject i j w z = true)
    (long : longAt i j (fill i j w z x) = true) (zero : area (fill i j w z x) = 0)
    (traceCorrect : traceTest (fill i j w z x) = true)
    (traceCorrect17 : traceTest17 (fill i j w z x) = true)
    (bands : passesBands ((runs (fill i j w z x)).map (fun r => r.capCopies 3)) = true) :
    exceptional i j w z = true := by
  by_cases ex : exceptional i j w z = true
  · exact ex
  let F := fun t => fill i j w z t
  let A := quadratic i j
  let C := area (F 0)
  let B := area (F 1)-C-A
  by_cases degenerate : A=0 ∧ B=0 ∧ C=0
  · have certificate : rejectAffine i j w z = true := by
      unfold reject at cert
      rw [ite_eq_right ex,ite_eq_left degenerate] at cert
      exact cert
    have notEnough : ((List.range 4).all (fun n => !traceTest17 (F n))) = false := by
      let n := (x%4).toNat
      have mem : n ∈ List.range 4 := List.mem_range.mpr (by dsimp [n]; omega)
      have first : (n:Int)%4=x%4 := by dsimp [n]; omega
      have second : (slope i j*(n:Int)+offset i j w z)%4=(slope i j*x+offset i j w z)%4 := by
        rcases slope_sign i j with sg | sg <;> rw [sg] <;> omega
      have same := same_residue17 (F n) (F x) (fill_compare (·%4) i j w z n x first second)
      have test : traceTest17 (F n)=true := by
        rw [traceTest17_eq,same,← traceTest17_eq]
        exact traceCorrect17
      cases eq : ((List.range 4).all (fun n => !traceTest17 (F n)))
      · rfl
      · have falseTest := (List.all_eq_true.mp eq) n mem
        simp [test] at falseTest
    unfold rejectAffine at certificate
    change ((List.range 4).all (fun n => !traceTest17 (F n)) || _) = true at certificate
    rw [notEnough,Bool.false_or] at certificate
    let s := capSquaredExponent 3 (F x i)
    let t := capSquaredExponent 3 (F x j)
    have absI : s.natAbs=3 := (long_iff_cap _).mp (of_decide_eq_true (Bool.and_eq_true_iff.mp long).1)
    have absJ : t.natAbs=3 := (long_iff_cap _).mp (of_decide_eq_true (Bool.and_eq_true_iff.mp long).2)
    have inSigns : (s,t) ∈ signs := by
      rcases Int.natAbs_eq_iff.mp absI with p | p <;>
        rcases Int.natAbs_eq_iff.mp absJ with q | q <;>
        change s = _ at p <;> change t = _ at q <;> simp [signs,p,q]
    let candidates := residueClasses (slope i j) (offset i j w z) s t
    let n := x%16
    have ij : i ≠ j := by intro eq; subst j; exact Nat.lt_irrefl _ ordered
    have valueI : F x i=x := by simp [F,fill,replace,ij]
    have valueJ : F x j=slope i j*x+offset i j w z := by simp [F,fill,replace]
    have signI := cap_three_direction (x := F x i) (s := s) rfl absI
    have signJ := cap_three_direction (x := F x j) (s := t) rfl absJ
    rw [valueI] at signI
    rw [valueJ] at signJ
    have nmem : n ∈ candidates := residueClasses_cover x _ _ _ _ (slope_sign i j) signI signJ
    have nonempty : candidates.isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.mpr ⟨n,nmem⟩
    let clipped := replace (replace (fun k => capSquaredExponent 3 (w k)) i s) j t
    have clipEq : ∀ k, capSquaredExponent 3 (F x k) = clipped k := by
      intro k
      by_cases kj : k=j
      · subst k
        simp [clipped,replace,t]
      · by_cases ki : k=i
        · subst k
          simp [clipped,replace,kj,s]
        · simp [F,fill,clipped,replace,ki,kj]
    have clipRuns : (runs (F x)).map (fun r => r.capCopies 3) = runs clipped := by
      simp only [runs,List.map_cons,List.map_nil,runOf_cap,clipEq]
    have tests := (List.all_eq_true.mp certificate) (s,t) inSigns
    change (candidates.isEmpty || !passesBands (runs clipped) ||
      candidates.all (fun n => !traceTest (F n))) = true at tests
    rw [nonempty] at tests
    have capPasses : passesBands (runs clipped) = true := by
      rw [← clipRuns]
      exact bands
    simp only [capPasses,Bool.not_true,Bool.false_or] at tests
    have first : n%16 = x%16 := by dsimp [n]; omega
    have second : (slope i j*n+offset i j w z)%16 = (slope i j*x+offset i j w z)%16 := by
      rcases slope_sign i j with sg | sg <;> rw [sg] <;> omega
    have traceEq := same_residue (F n) (F x) (fill_compare (·%16) i j w z n x first second)
    have correct : traceTest (F n) = true := by
      change (modularSquaredRunTrace (runs (F n)) == 65533) = true
      rw [traceEq]
      exact traceCorrect
    have rejected := (List.all_eq_true.mp tests) n nmem
    simp [F,correct] at rejected
  · exfalso
    have certificate : (roots A B C).all (fun t => !(longAt i j (F t) && traceTest17 (F t) && traceTest (F t))) = true := by
      unfold reject at cert
      rw [ite_eq_right ex,ite_eq_right degenerate] at cert
      exact cert
    have root : A*x*x+B*x+C=0 := (area_fill i j ordered w z x).symm.trans zero
    have mem := roots_cover (quadratic_cases i j) degenerate root
    have impossible := List.all_eq_true.mp certificate x mem
    simp [F,long,traceCorrect,traceCorrect17] at impossible

private theorem passesBands_of_unit (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    passesBands ([a,b,c,d,e,f,g].map (fun r => r.capCopies 3)) = true := by
  let rest := [b,c,d,e,f,g]
  let first := a.capCopies 3
  let tail := rest.map fun r => r.capCopies 3
  have alt : Alternating a rest :=
    .next (by simp [ha,hb]) (.next (by simp [hb,hc]) (.next (by simp [hc,hd])
      (.next (by simp [hd,he]) (.next (by simp [he,hf]) (.next (by simp [hf,hg]) .last)))))
  change passesBands (first::tail) = true
  unfold passesBands
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_,?_⟩
  · by_cases bound : 16 < squaredForwardRunDegreeBound first tail
    · have value := (squared_unitJones_capped_coefficients_toFirst_zero v a rest alt ha positive factor unit 4 0 (by decide)).1
      have zero : (squaredForwardRunBandCoefficients first tail 4)[0] = 0 := value (by simpa [rest,first,tail] using bound)
      rw [squaredForwardRunBandCoefficients_get] at zero
      simp only [decide_eq_true bound,Bool.not_true,Bool.false_or,beq_iff_eq,
        squaredForwardRunBandCoefficients_get _ _ 1 0 (by decide),zero]
    · simp [bound]
  apply List.all_eq_true.mpr
  intro k _
  obtain ⟨up,low⟩ := squared_unitJones_capped_coefficients_toFirst_zero v a rest alt ha positive factor unit 4 k.val k.isLt
  change (16 < squaredForwardRunDegreeBound first tail-(k.val:Int) →
    (squaredForwardRunBandCoefficients first tail 4)[k.val] = 0) at up
  change (-2 < squaredForwardRunReciprocalDegreeBound first tail-(k.val:Int) →
    (squaredForwardRunLowerCoefficients first tail 4)[k.val] = 0) at low
  apply Bool.and_eq_true_iff.mpr
  constructor
  · by_cases bound : 16 < squaredForwardRunDegreeBound first tail-(k.val:Int)
    · have value := up bound
      simpa only [decide_eq_true bound,Bool.not_true,Bool.false_or,beq_iff_eq] using value
    · simp [bound]
  · by_cases bound : -2 < squaredForwardRunReciprocalDegreeBound first tail-(k.val:Int)
    · have value := low bound
      simpa only [decide_eq_true bound,Bool.not_true,Bool.false_or,beq_iff_eq] using value
    · simp [bound]

private theorem exceptional_second (i j : Fin 7) (p : Shape) (z x : Int)
    (ex : exceptional i j p z = true) (large : 2 < x.natAbs) :
    signedSquaredRunSecondScaled ((runs (fill i j p z x)).map (fun r => (r.second,r.signedCopies))) ≠ -6 := by
  simp only [exceptional,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ex
  rcases ex with ⟨⟨⟨⟨⟨rfl,rfl⟩,a⟩,f⟩,g⟩,variants⟩
  have subtype (c d : Int) (cc : p 2=c) (dd : p 3=d) (offset_zero : z=3+c-d) :
      fill 1 4 p z x = word 1 x c d x (-1) 1 := by
    have zz : offset 1 4 p z = 0 := by
      simp [offset,balance,replace,positionSign,a,cc,dd,f,g,offset_zero] <;> omega
    funext k
    rcases fin_seven k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [fill,slope,replace,positionSign,zz,word,a,cc,dd,f,g] <;> rfl
  have contradiction (c d : Int) (cc : p 2=c) (dd : p 3=d) (zvalue : z=3+c-d)
      (pattern : (c = -1 ∧ d = 1) ∨ (c = -1 ∧ d = 2) ∨ (c = -2 ∧ d = 1)) :
      signedSquaredRunSecondScaled ((runs (fill 1 4 p z x)).map (fun r => (r.second,r.signedCopies))) ≠ -6 := by
    rw [subtype c d cc dd zvalue]
    simp only [runs,List.map_cons,List.map_nil,runOf_signed,runOf_side]
    exact equalPowerSeven_second_ne_target x c d large pattern
  rcases variants with (⟨⟨cc,dd⟩,hz⟩ | ⟨⟨cc,dd⟩,hz⟩) | ⟨⟨cc,dd⟩,hz⟩
  · exact contradiction (-1) 1 cc dd (by omega) (by decide)
  · exact contradiction (-1) 2 cc dd (by omega) (by decide)
  · exact contradiction (-2) 1 cc dd (by omega) (by decide)

private theorem signed_abs (r : KernelRun) : r.signedCopies.natAbs = r.copies := by
  obtain ⟨side,sign,n⟩ := r
  cases sign <;> simp [KernelRun.signedCopies,Sign.exponent]

private theorem word_mem {α : Type} (a b c d e f g : α) (k : Fin 7) :
    word a b c d e f g k ∈ [a,b,c,d,e,f,g] := by
  rcases fin_seven k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change a ∈ _; simp
  · change b ∈ _; simp
  · change c ∈ _; simp
  · change d ∈ _; simp
  · change e ∈ _; simp
  · change f ∈ _; simp
  · change g ∈ _; simp

private theorem short_signed_mem (r : KernelRun) (positive : 0 < r.copies) (short : r.copies ≤ 2) :
    r.signedCopies ∈ ([-2,-1,1,2] : List Int) := by
  obtain ⟨side,sign,n⟩ := r
  change 0<n at positive
  change n≤2 at short
  have possibilities : n=1 ∨ n=2 := by omega
  cases side <;> cases sign <;> rcases possibilities with rfl | rfl <;> decide

private theorem representative_not_unit (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (i j : Fin 7) (ordered : i.val < j.val) (certificate : checked i j = true)
    (longExactly : ∀ k, 2 < (word a b c d e f g k).copies ↔ k=i ∨ k=j)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let raw := word a b c d e f g
  let w : Shape := fun k => (raw k).signedCopies
  let p := replace (replace w i 0) j 0
  let z := balance w
  let x := w i
  have different : i ≠ j := by intro eq; subst j; omega
  have inTemplate : p ∈ templates i j := by
    apply templates_cover
    intro k
    by_cases kj : k=j
    · simp [p,replace,entries,kj]
    · by_cases ki : k=i
      · simp [p,replace,entries,ki,different]
      · have pos := positive (raw k) (word_mem a b c d e f g k)
        have bound : (raw k).copies ≤ 2 := by
          have excludes : ¬2 < (raw k).copies := fun h => (longExactly k).mp h |>.elim ki kj
          omega
        simpa [p,replace,w,entries,ki,kj] using short_signed_mem (raw k) pos bound
  have decode : runs w = [a,b,c,d,e,f,g] := by
    have entry (r : KernelRun) (side : Bool) (orient : r.second=side) (mem : r ∈ [a,b,c,d,e,f,g]) :
        runOf side r.signedCopies = r := orient ▸ runOf_recovers r (positive r mem)
    change [runOf false a.signedCopies,runOf true b.signedCopies,runOf false c.signedCopies,
      runOf true d.signedCopies,runOf false e.signedCopies,runOf true f.signedCopies,runOf false g.signedCopies] = _
    rw [entry a _ ha (by simp),entry b _ hb (by simp),entry c _ hc (by simp),entry d _ hd (by simp),
      entry e _ he (by simp),entry f _ hf (by simp),entry g _ hg (by simp)]
  have exactFill : fill i j p z x = w := fill_recovers w i j different
  obtain ⟨areaZero,difference⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  have zPossible : z=0 ∨ z=1 := by
    change a.signedCopies-b.signedCopies+c.signedCopies-d.signedCopies+e.signedCopies-f.signedCopies+g.signedCopies=0 ∨
      a.signedCopies-b.signedCopies+c.signedCopies-d.signedCopies+e.signedCopies-f.signedCopies+g.signedCopies=1
    omega
  have cert : reject i j p z = true := by
    have bits := Bool.and_eq_true_iff.mp (List.all_eq_true.mp certificate p inTemplate)
    rcases zPossible with h | h <;> rw [h]
    · exact bits.1
    · exact bits.2
  have longI : 2 < (w i).natAbs := by
    rw [show (w i).natAbs = (raw i).copies from signed_abs (raw i)]
    exact (longExactly i).mpr (Or.inl rfl)
  have longJ : 2 < (w j).natAbs := by
    rw [show (w j).natAbs = (raw j).copies from signed_abs (raw j)]
    exact (longExactly j).mpr (Or.inr rfl)
  have long : longAt i j (fill i j p z x) = true := by simp [longAt,exactFill,longI,longJ]
  have traceCorrect : traceTest (fill i j p z x) = true := by
    simp only [traceTest,exactFill,decode,beq_iff_eq]
    exact modularSquaredRunTrace_of_unitJones v [a,b,c,d,e,f,g] factor unit
  have traceCorrect17 : traceTest17 (fill i j p z x) = true := by
    simp only [traceTest17_eq,exactFill,decode,beq_iff_eq]
    exact modularSquaredRunTrace17_of_unitJones v [a,b,c,d,e,f,g] factor unit
  have bands : passesBands ((runs (fill i j p z x)).map fun r => r.capCopies 3) = true := by
    rw [exactFill,decode]
    exact passesBands_of_unit v a b c d e f g ha hb hc hd he hf hg positive factor unit
  have zero : area (fill i j p z x)=0 := by rw [exactFill]; exact areaZero
  have exceptional := reject_exceptions i j ordered p z x cert long zero traceCorrect traceCorrect17 bands
  have second := exceptional_second i j p z x exceptional longI
  rw [exactFill,decode] at second
  exact second (signedSquaredRunSecondScaled_of_unitJones v [a,b,c,d,e,f,g] factor unit)

/-- Check the finite obligation for this pair of zero-based run positions. -/
def sevenTwoLongSlice (i j : Fin 7) : Bool := checked i j

/-- The part of a slice where the short run at position `k` has signed exponent `n`. -/
def sevenTwoLongSliceBatch (i j k : Fin 7) (n : Int) : Bool :=
  (templatesWith (fun h => if h=k then [n] else entries i j h)).all
    fun p => reject i j p 0 && reject i j p 1

/-- The four short exponents at a position cover the entire slice. -/
theorem sevenTwoLongSlice_of_batches (i j k : Fin 7) (ki : k≠i) (kj : k≠j)
    (batches : ([-2,-1,1,2] : List Int).all (sevenTwoLongSliceBatch i j k) = true) :
    sevenTwoLongSlice i j = true := by
  apply List.all_eq_true.mpr
  intro p mem
  have p_mem := templatesWith_mem (choices := entries i j) mem k
  simp only [entries,ki,kj,or_false,ite_false] at p_mem
  have batch := List.all_eq_true.mp batches (p k) p_mem
  apply List.all_eq_true.mp batch p
  apply templatesWith_cover
  intro h
  by_cases hk : h=k
  · simp [hk]
  · simp only [hk,ite_false]
    exact templatesWith_mem (choices := entries i j) mem h

/-- The finite obligations for the seven-run case with two longer runs.
Prefix duality reduces the possible pairs of positions to twelve. -/
def sevenTwoLongCertificate : Bool := pairRepresentatives.all fun (i,j) => sevenTwoLongSlice i j

/-- The twelve kernel obligations can be checked separately. -/
theorem sevenTwoLongCertificate_eq :
    sevenTwoLongCertificate = (sevenTwoLongSlice 0 1 && sevenTwoLongSlice 0 2 &&
      sevenTwoLongSlice 0 3 && sevenTwoLongSlice 0 4 && sevenTwoLongSlice 0 5 &&
      sevenTwoLongSlice 0 6 && sevenTwoLongSlice 1 2 && sevenTwoLongSlice 1 3 &&
      sevenTwoLongSlice 1 4 && sevenTwoLongSlice 1 6 && sevenTwoLongSlice 2 3 && sevenTwoLongSlice 2 6) := by
  simp only [sevenTwoLongCertificate,pairRepresentatives,List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc]

/-- Checking a single slice excludes the two longer runs at its
zero-based positions in the first-to-first order. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_checked_slice
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (i j : Fin 7) (ordered : i.val < j.val) (verified : sevenTwoLongSlice i j = true)
    (longExactly : ∀ k : Fin 7, 2 < ([a,b,c,d,e,f,g][k.val]'k.isLt).copies ↔ k=i ∨ k=j)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  apply representative_not_unit v a b c d e f g ha hb hc hd he hf hg positive i j ordered verified ?_ factor
  intro k
  have atPosition : word a b c d e f g k = [a,b,c,d,e,f,g][k.val]'k.isLt := by
    rcases fin_seven k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [atPosition]
  exact longExactly k

private def dualPosition (i : Fin 7) : Fin 7 :=
  if i.val < 6 then ⟨5-i.val,by omega⟩ else 6

private def dualPair (i j : Fin 7) : Fin 7 × Fin 7 :=
  if j=6 then (dualPosition i,6) else (dualPosition j,dualPosition i)

private theorem pair_cover (i j : Fin 7) (ordered : i.val < j.val) :
    (i,j) ∈ pairRepresentatives ∨ dualPair i j ∈ pairRepresentatives := by
  revert i j
  decide +kernel

private theorem representative_ordered (i j : Fin 7) (mem : (i,j) ∈ pairRepresentatives) : i.val < j.val := by
  revert i j
  decide +kernel

private theorem dual_long_pair (a b c d e f g : KernelRun) (i j : Fin 7)
    (ordered : i.val < j.val) (longExactly : ∀ k, 2 < (word a b c d e f g k).copies ↔ k=i ∨ k=j) :
    ∀ k, 2 < (word f.dual e.dual d.dual c.dual b.dual a.dual g k).copies ↔
      k=(dualPair i j).1 ∨ k=(dualPair i j).2 := by
  intro k
  have copies : (word f.dual e.dual d.dual c.dual b.dual a.dual g k).copies =
      (word a b c d e f g (dualPosition k)).copies := by
    rcases fin_seven k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [copies,longExactly]
  clear copies longExactly
  revert k i j
  decide +kernel

private theorem exactly_two_positions (a b c d e f g : KernelRun)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 2) :
    ∃ i j : Fin 7, i.val < j.val ∧ ∀ k, 2 < (word a b c d e f g k).copies ↔ k=i ∨ k=j := by
  let raw := word a b c d e f g
  let pos := (List.finRange 7).filter fun k => 2 < (raw k).copies
  have mapped : (List.finRange 7).map raw = [a,b,c,d,e,f,g] := rfl
  have len : pos.length = 2 := by
    rw [← mapped,List.filter_map,List.length_map] at count
    exact count
  let i := pos[0]'(by omega)
  let j := pos[1]'(by omega)
  have pair : pos = [i,j] := List.eq_getElem_of_length_eq_two pos len
  have nd : pos.Nodup := (List.nodup_finRange 7).filter _
  have ij : i ≠ j := by simpa [pair] using nd
  have characterizes (k : Fin 7) : 2 < (raw k).copies ↔ k=i ∨ k=j := by
    constructor
    · intro h
      have mem : k ∈ pos := List.mem_filter.mpr ⟨List.mem_finRange k,decide_eq_true h⟩
      simpa [pair] using mem
    · intro h
      have mem : k ∈ pos := by simpa [pair] using h
      exact of_decide_eq_true (List.mem_filter.mp mem).2
  have order : i.val < j.val ∨ j.val < i.val := by
    have inequivalent : i.val ≠ j.val := fun eq => ij (Fin.ext eq)
    omega
  rcases order with h | h
  · exact ⟨i,j,h,characterizes⟩
  · exact ⟨j,i,h,fun k => (characterizes k).trans or_comm⟩

/-- The finite certificate implies the first-to-first seven-run obstruction
when exactly two runs contain more than two squares. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_two_long_certificate
    (verified : sevenTwoLongCertificate = true)
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  obtain ⟨i,j,order,longExactly⟩ := exactly_two_positions a b c d e f g count
  intro unit
  rcases pair_cover i j order with direct | reflected
  · exact representative_not_unit v a b c d e f g ha hb hc hd he hf hg positive i j order
      (List.all_eq_true.mp verified (i,j) direct) longExactly factor unit
  · let seed := squaredRunsSeed [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g]
    have unitDual := squared_first_seven_unitJones_dual_prefix v a b c d e f g hg factor unit
    have positives : ∀ r ∈ [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g], 0 < r.copies := by
      intro r mem
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact positive f (by simp)
      · exact positive e (by simp)
      · exact positive d (by simp)
      · exact positive c (by simp)
      · exact positive b (by simp)
      · exact positive a (by simp)
      · exact positive r (by simp)
    let indices := dualPair i j
    have valid : (indices.1,indices.2) ∈ pairRepresentatives := reflected
    exact representative_not_unit seed f.dual e.dual d.dual c.dual b.dual a.dual g
      (by simp [KernelRun.dual,hf]) (by simp [KernelRun.dual,he]) (by simp [KernelRun.dual,hd])
      (by simp [KernelRun.dual,hc]) (by simp [KernelRun.dual,hb]) (by simp [KernelRun.dual,ha]) hg
      positives indices.1 indices.2 (representative_ordered _ _ valid)
      (List.all_eq_true.mp verified _ valid) (dual_long_pair a b c d e f g i j order longExactly) rfl unitDual

/-- The two modular trace tests and the upper and lower capped-band tests. -/
def sevenSquaredNecessaryTests (w : Fin 7 → Int) : Bool :=
  traceTest17 w && traceTest w && passesBands ((runs w).map (·.capCopies 3))

/-- The trace test modulo seventeen for the first-to-first order. -/
abbrev sevenSquaredTraceTest17 (w : Fin 7 → Int) : Bool := traceTest17 w

/-- The trace test modulo seventeen has period four in each exponent. -/
theorem sevenSquaredTraceTest17_congr {w r : Fin 7 → Int}
    (residues : ∀ h, w h%4=r h%4) : sevenSquaredTraceTest17 w = sevenSquaredTraceTest17 r := by
  change traceTest17 w = traceTest17 r
  rw [traceTest17_eq,traceTest17_eq,same_residue17 w r residues]

/-- The trace test modulo 65537 for the first-to-first order. -/
abbrev sevenSquaredTraceTest65537 (w : Fin 7 → Int) : Bool := traceTest w

/-- The trace test modulo 65537 using one stored power per run. -/
def sevenSquaredTraceTest65537Table (w : Fin 7 → Int) : Bool :=
  modularSquaredRunTraceTable65537 (runs w) == 65533

/-- The two trace evaluators implement the same test. -/
theorem sevenSquaredTraceTest65537Table_eq (w : Fin 7 → Int) :
    sevenSquaredTraceTest65537Table w = sevenSquaredTraceTest65537 w :=
  congrArg (· == (65533 : Fin 65537)) (modularSquaredRunTraceTable65537_eq (runs w))

/-- The two modular trace tests for a signed seven-run shape. -/
def sevenSquaredTraceTests (w : Fin 7 → Int) : Bool := traceTest17 w && traceTest w

/-- The necessary tests include both modular trace tests. -/
theorem sevenSquaredTraceTests_of_necessary {w : Fin 7 → Int}
    (necessary : sevenSquaredNecessaryTests w = true) : sevenSquaredTraceTests w = true := by
  exact (Bool.and_eq_true_iff.mp necessary).1

/-- The two modular trace tests depend only on the exponent residues. -/
theorem sevenSquaredTraceTests_congr {w r : Fin 7 → Int}
    (residues : ∀ h, w h%16=r h%16) : sevenSquaredTraceTests w = sevenSquaredTraceTests r := by
  have residues4 (h : Fin 7) : w h%4=r h%4 := by
    have residue := residues h
    omega
  unfold sevenSquaredTraceTests traceTest
  rw [traceTest17_eq,traceTest17_eq,same_residue17 w r residues4,same_residue w r residues]

/-- The necessary tests depend only on the exponent residues and caps. -/
theorem sevenSquaredNecessaryTests_congr {w r : Fin 7 → Int}
    (residues : ∀ h, w h%16=r h%16)
    (caps : ∀ h, capSquaredExponent 3 (w h)=capSquaredExponent 3 (r h)) :
    sevenSquaredNecessaryTests w=sevenSquaredNecessaryTests r := by
  have clipped : (runs w).map (·.capCopies 3) = (runs r).map (·.capCopies 3) := by
    simp only [runs,List.map_cons,List.map_nil,runOf_cap,caps]
  have residues4 (h : Fin 7) : w h%4=r h%4 := by
    have residue := residues h
    omega
  unfold sevenSquaredNecessaryTests traceTest
  rw [traceTest17_eq,traceTest17_eq,same_residue17 w r residues4,same_residue w r residues,clipped]

private theorem sevenSquaredRuns_decode
    (a b c d e f g : KernelRun) (w : Fin 7 → Int)
    (exponents : [w 0,w 1,w 2,w 3,w 4,w 5,w 6]=
      [a.signedCopies,b.signedCopies,c.signedCopies,d.signedCopies,e.signedCopies,f.signedCopies,g.signedCopies])
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies) : runs w = [a,b,c,d,e,f,g] := by
  simp only [List.cons.injEq,and_true] at exponents
  rcases exponents with ⟨a₀,b₀,c₀,d₀,e₀,f₀,g₀⟩
  have recover (r : KernelRun) (side : Bool) (orient : r.second=side) (mem : r ∈ [a,b,c,d,e,f,g]) :
      runOf side r.signedCopies=r := by
    rw [← orient]
    exact runOf_recovers r (positive r mem)
  simp only [runs,a₀,b₀,c₀,d₀,e₀,f₀,g₀]
  rw [recover a _ ha (by simp),recover b _ hb (by simp),recover c _ hc (by simp),
    recover d _ hd (by simp),recover e _ he (by simp),recover f _ hf (by simp),recover g _ hg (by simp)]

/-- A unit-Jones first-to-first seed passes all of the seven-run tests. -/
theorem sevenSquaredNecessaryTests_of_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun) (w : Fin 7 → Int)
    (exponents : [w 0,w 1,w 2,w 3,w 4,w 5,w 6]=
      [a.signedCopies,b.signedCopies,c.signedCopies,d.signedCopies,e.signedCopies,f.signedCopies,g.signedCopies])
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    sevenSquaredNecessaryTests w=true := by
  have decoded := sevenSquaredRuns_decode a b c d e f g w exponents ha hb hc hd he hf hg positive
  have h₁ := modularSquaredRunTrace17_of_unitJones v [a,b,c,d,e,f,g] factor unit
  have h₂ := modularSquaredRunTrace_of_unitJones v [a,b,c,d,e,f,g] factor unit
  have h₃ := passesBands_of_unit v a b c d e f g ha hb hc hd he hf hg positive factor unit
  simpa [sevenSquaredNecessaryTests,traceTest17_eq,traceTest,decoded,h₁,h₂] using h₃

/-- Test the trace at `u=4` modulo 257 for a first-to-first seed. -/
def sevenSquaredTraceTest257 (w : Fin 7 → Int) : Bool :=
  modularSquaredRunTrace257 (runs w) == 241

/-- The trace test modulo 257 has period four in each squared exponent. -/
theorem sevenSquaredTraceTest257_congr {w r : Fin 7 → Int}
    (residues : ∀ h, w h%4 = r h%4) : sevenSquaredTraceTest257 w = sevenSquaredTraceTest257 r := by
  unfold sevenSquaredTraceTest257
  apply congrArg (fun t : Fin 257 => t == 241)
  apply modularSquaredRunTrace257_congr
  simp only [runs,List.map_cons,List.map_nil,runOf_side,runOf_signed,residues]

/-- Unit Jones implies the trace test modulo 257 for a first-to-first seed. -/
theorem sevenSquaredTraceTest257_of_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun) (w : Fin 7 → Int)
    (exponents : [w 0,w 1,w 2,w 3,w 4,w 5,w 6]=
      [a.signedCopies,b.signedCopies,c.signedCopies,d.signedCopies,e.signedCopies,f.signedCopies,g.signedCopies])
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    sevenSquaredTraceTest257 w = true := by
  have decoded := sevenSquaredRuns_decode a b c d e f g w exponents ha hb hc hd he hf hg positive
  simp [sevenSquaredTraceTest257,decoded,modularSquaredRunTrace257_of_unitJones v _ factor unit]

end Jones.TL₄.FoldKernelTransfer
