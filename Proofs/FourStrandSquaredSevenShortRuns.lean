import Proofs.FourStrandModularTrace
import Proofs.FourStrandSquaredSevenRuns

/-!
# Seven alternating squared runs with at most one long run

The difference of the generator totals determines the sole unknown
exponent. The area equation and a modular evaluation then suffice for
the finite certificate. Prefix duality reduces the possible positions
of the unknown exponent to zero, one, two, and six.
-/

namespace Jones.TL₄.FoldKernelTransfer

private def smallSquares : List Int := [-2,-1,1,2]

private def shortWords : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => smallSquares.flatMap fun x => (shortWords n).map (x::·)

private def balance : List Int → Int
  | [] => 0
  | x::xs => x-balance xs

private def fill (front back : List Int) (difference : Int) : List Int :=
  match front with
  | [] => (difference+balance back)::back
  | x::xs => x::fill xs back (x-difference)

private def runsFrom (side : Bool) : List Int → List KernelRun
  | [] => []
  | n::rest => ⟨side,if n < 0 then .negative else .positive,n.natAbs⟩ :: runsFrom (!side) rest

private def admissible (w : List Int) : Bool :=
  match w with
  | [a,b,c,d,e,f,_] =>
    a*b+(a+c)*d+(a+c+e)*f == 0 && w.all (· != 0) &&
      modularSquaredRunTrace (runsFrom false w) == 65533
  | _ => false

private def included (position : Nat) (w : List Int) : Bool :=
  position == 6 || w.any (fun n => 2 < n.natAbs)

private def rejected (position : Nat) (w : List Int) : Bool := !(included position w && admissible w)

private def checked (position : Nat) : Bool :=
  (shortWords position).all fun p => (shortWords (6-position)).all fun s =>
    rejected position (fill p s 0) && rejected position (fill p s 1)

private theorem shortWords_cover (w : List Int) (small : ∀ x ∈ w, x ∈ smallSquares) :
    w ∈ shortWords w.length := by
  induction w with
  | nil => simp [shortWords]
  | cons x w ih =>
    change x::w ∈ smallSquares.flatMap (fun n => (shortWords w.length).map (n::·))
    exact List.mem_flatMap.mpr ⟨x,small x (by simp),List.mem_map.mpr ⟨w,ih (by intro n hn; exact small n (by simp [hn])),rfl⟩⟩

private theorem fill_balance (front back : List Int) (n : Int) : fill front back (balance (front++n::back)) = front++n::back := by
  induction front with
  | nil => simp [fill,balance]
  | cons x front ih =>
    change x::fill front back (x-(x-balance (front++n::back))) = x::(front++n::back)
    rw [show x-(x-balance (front++n::back))=balance (front++n::back) by omega,ih]

private theorem short_signed_mem (r : KernelRun) (positive : 0 < r.copies) (short : r.copies ≤ 2) :
    r.signedCopies ∈ smallSquares := by
  obtain ⟨side,sign,n⟩ := r
  have : n=1 ∨ n=2 := by change 0<n at positive; change n≤2 at short; omega
  cases side <;> cases sign <;> rcases this with rfl | rfl <;> decide

private theorem clippedSigned (r : KernelRun) (positive : 0 < r.copies) :
    (⟨r.second,if r.signedCopies < 0 then .negative else .positive,r.signedCopies.natAbs⟩ : KernelRun) = r := by
  obtain ⟨side,sign,n⟩ := r
  change 0 < n at positive
  have pos : 0 ≤ (n:Int) := by omega
  cases sign <;> simp [KernelRun.signedCopies,Sign.exponent,positive,Int.not_lt_of_ge pos]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem zero_checked : checked 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem one_checked : checked 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem two_checked : checked 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem six_checked : checked 6 = true := by decide +kernel

private theorem checked_at_representative (position : Nat) (allowed : position ≤ 2 ∨ position = 6) :
    checked position = true := by
  have cases : position=0 ∨ position=1 ∨ position=2 ∨ position=6 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact zero_checked
  · exact one_checked
  · exact two_checked
  · exact six_checked

private theorem not_unit_at_representative
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (front back : List KernelRun) (free : KernelRun)
    (split : [a,b,c,d,e,f,g] = front++free::back)
    (short : ∀ r ∈ front++back, r.copies ≤ 2) (position : front.length ≤ 2 ∨ front.length=6)
    (includedShape : front.length=6 ∨ ∃ r ∈ [a,b,c,d,e,f,g], 2 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let w := [a,b,c,d,e,f,g].map KernelRun.signedCopies
  let p := front.map KernelRun.signedCopies
  let s := back.map KernelRun.signedCopies
  have splitSigned : w = p++free.signedCopies::s := by
    change List.map KernelRun.signedCopies [a,b,c,d,e,f,g] = _
    rw [split,List.map_append,List.map_cons]
  have prefixWord : p ∈ shortWords front.length := by
    have H (x : Int) (mem : x ∈ p) : x ∈ smallSquares := by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      exact short_signed_mem r (positive r (split ▸ (List.mem_append_left _ hr))) (short r (List.mem_append_left _ hr))
    simpa [p] using shortWords_cover p H
  have lengthSum : front.length+1+back.length=7 := by
    have H := congrArg List.length split
    simp only [List.length_append,List.length_cons,List.length_nil] at H
    omega
  have suffixWord : s ∈ shortWords (6-front.length) := by
    have H (x : Int) (mem : x ∈ s) : x ∈ smallSquares := by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      exact short_signed_mem r (positive r (split ▸ (List.mem_append_right _ (List.mem_cons_of_mem _ hr))))
        (short r (List.mem_append_right _ hr))
    have len : s.length = 6-front.length := by dsimp [s]; simp; omega
    simpa only [len] using shortWords_cover s H
  have decode := fun r mem => clippedSigned r (positive r mem)
  have decodeAll : runsFrom false w = [a,b,c,d,e,f,g] := by
    simp only [w,List.map_cons,List.map_nil,runsFrom,Bool.not_false,Bool.not_true]
    have entry (r : KernelRun) (side : Bool) (orient : r.second=side) (mem : r ∈ [a,b,c,d,e,f,g]) :
        (⟨side,if r.signedCopies < 0 then .negative else .positive,r.signedCopies.natAbs⟩ : KernelRun) = r := by
      subst side
      exact decode r mem
    rw [entry a _ ha (by simp),entry b _ hb (by simp),entry c _ hc (by simp),entry d _ hd (by simp),
      entry e _ he (by simp),entry f _ hf (by simp),entry g _ hg (by simp)]
  obtain ⟨area,difference⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  have balanceZeroOne : balance w=0 ∨ balance w=1 := by
    simp only [w,List.map_cons,List.map_nil,balance] at ⊢
    omega
  have allNonzero : w.all (· != 0) = true := by
    apply List.all_eq_true.mpr
    intro n hn
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
    simp [r.signedCopies_ne_zero (positive r hr)]
  have correctTrace := modularSquaredRunTrace_of_unitJones v [a,b,c,d,e,f,g] factor unit
  have admits : admissible w = true := by
    change (a.signedCopies*b.signedCopies+(a.signedCopies+c.signedCopies)*d.signedCopies+
      (a.signedCopies+c.signedCopies+e.signedCopies)*f.signedCopies == 0 && w.all (· != 0) &&
      modularSquaredRunTrace (runsFrom false w) == 65533)=true
    simp [area,allNonzero,decodeAll,correctTrace]
  have selected : included front.length w = true := by
    rcases includedShape with last | ⟨r,mem,long⟩
    · simp [included,last]
    · have signedMem : r.signedCopies ∈ w := List.mem_map.mpr ⟨r,mem,rfl⟩
      have signedLong : 2 < r.signedCopies.natAbs := by
        obtain ⟨side,sign,n⟩ := r
        cases sign <;> simpa [KernelRun.signedCopies,Sign.exponent] using long
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨r.signedCopies,signedMem,decide_eq_true signedLong⟩))
  have fail : rejected front.length w = false := by simp [rejected,selected,admits]
  have verified := checked_at_representative front.length position
  have slice := List.all_eq_true.mp (List.all_eq_true.mp verified p prefixWord) s suffixWord
  have filled : fill p s (balance w) = w := by rw [splitSigned,fill_balance]
  rcases balanceZeroOne with hz | hz
  · rw [hz] at filled
    have none := (Bool.and_eq_true_iff.mp slice).1
    rw [filled,fail] at none
    exact Bool.false_ne_true none
  · rw [hz] at filled
    have none := (Bool.and_eq_true_iff.mp slice).2
    rw [filled,fail] at none
    exact Bool.false_ne_true none

private theorem all_short_of_filter_empty (runs : List KernelRun)
    (empty : (runs.filter fun r => 2 < r.copies).length = 0) : ∀ r ∈ runs, r.copies ≤ 2 := by
  intro r mem
  by_cases bound : r.copies ≤ 2
  · exact bound
  · have inFilter : r ∈ runs.filter (fun r => 2 < r.copies) :=
      List.mem_filter.mpr ⟨mem,decide_eq_true (by omega)⟩
    rw [List.eq_nil_of_length_eq_zero empty] at inFilter
    exact False.elim (List.not_mem_nil inFilter)

private theorem split_one_long (runs : List KernelRun) (nonempty : runs ≠ [])
    (count : (runs.filter fun r => 2 < r.copies).length ≤ 1) :
    ∃ front free back, runs=front++free::back ∧ ∀ r ∈ front++back, r.copies ≤ 2 := by
  induction runs with
  | nil => exact False.elim (nonempty rfl)
  | cons r rs ih =>
    by_cases long : 2 < r.copies
    · have empty : (rs.filter fun r => 2 < r.copies).length = 0 := by
        rw [List.filter_cons_of_pos (p := fun r : KernelRun => decide (2 < r.copies)) (a := r) (decide_eq_true long),List.length_cons] at count
        omega
      exact ⟨[],r,rs,rfl,all_short_of_filter_empty rs empty⟩
    · have bound : r.copies ≤ 2 := by omega
      have tail : (rs.filter fun r => 2 < r.copies).length ≤ 1 := by simpa [long] using count
      by_cases last : rs=[]
      · subst rs
        exact ⟨[],r,[],rfl,fun _ mem => False.elim (List.not_mem_nil mem)⟩
      · obtain ⟨p,free,q,eq,rest⟩ := ih last tail
        refine ⟨r::p,free,q,congrArg (r::·) eq,?_⟩
        intro x mem
        rcases List.mem_cons.mp mem with rfl | inRest
        · exact bound
        · exact rest x inRest

/-- Seven first-to-first alternating squared runs cannot yield unit
Jones if at most one run has more than two squares. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_at_most_one_long
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length ≤ 1)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let firstSix := [a,b,c,d,e,f]
  by_cases allShort : ∀ r ∈ firstSix, r.copies ≤ 2
  · exact not_unit_at_representative v a b c d e f g ha hb hc hd he hf hg positive firstSix [] g rfl
      (by simpa using allShort) (Or.inr rfl) (Or.inl rfl) factor unit
  change ((firstSix++[g]).filter fun r => 2 < r.copies).length ≤ 1 at count
  rw [List.filter_append,List.length_append] at count
  have gShort : g.copies ≤ 2 := by
    by_cases long : 2 < g.copies
    · rw [List.filter_cons_of_pos (p := fun r : KernelRun => decide (2 < r.copies)) (a := g) (decide_eq_true long),
        List.filter_nil,List.length_singleton] at count
      exact False.elim (allShort (all_short_of_filter_empty firstSix (by omega)))
    · omega
  obtain ⟨p,free,q,eq,short⟩ := split_one_long firstSix (by simp [firstSix]) (by omega)
  have long : 2 < free.copies := by
    by_cases small : free.copies ≤ 2
    · apply False.elim
      apply allShort
      intro r mem
      rw [eq] at mem
      rcases List.mem_append.mp mem with prior | later
      · exact short r (List.mem_append_left _ prior)
      · rcases List.mem_cons.mp later with rfl | tail
        · exact small
        · exact short r (List.mem_append_right _ tail)
    · omega
  by_cases direct : p.length ≤ 2
  · have shape : [a,b,c,d,e,f,g] = p++free::(q++[g]) := by
      change firstSix++[g]=_
      rw [eq,List.append_assoc,List.cons_append]
    have bounds : ∀ r ∈ p++(q++[g]), r.copies ≤ 2 := by
      rw [← List.append_assoc]
      intro r mem
      rcases List.mem_append.mp mem with inRest | last
      · exact short r inRest
      · have : r=g := by simpa using last
        simpa [this] using gShort
    exact not_unit_at_representative v a b c d e f g ha hb hc hd he hf hg positive p (q++[g]) free
      shape bounds (Or.inl direct) (Or.inr ⟨free,by rw [shape]; exact List.mem_append_cons_self,long⟩) factor unit
  · let target := squaredRunsSeed [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g]
    have unitDual := squared_first_seven_unitJones_dual_prefix v a b c d e f g hg factor unit
    have reversed : [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual] = q.reverse.map KernelRun.dual ++ free.dual :: p.reverse.map KernelRun.dual := by
      change firstSix.reverse.map KernelRun.dual = _
      rw [eq,List.reverse_append,List.reverse_cons,List.map_append,List.map_append]
      simp [List.append_assoc]
    have shape : [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g] =
        q.reverse.map KernelRun.dual ++ free.dual :: (p.reverse.map KernelRun.dual ++ [g]) := by
      calc
        _ = [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual] ++ [g] := rfl
        _ = _ := by rw [reversed,List.append_assoc,List.cons_append]
    have qShort : q.length ≤ 2 := by
      have lengths := congrArg List.length eq
      simp [firstSix,List.length_append] at lengths
      omega
    have bounds : ∀ r ∈ q.reverse.map KernelRun.dual ++ (p.reverse.map KernelRun.dual ++ [g]), r.copies ≤ 2 := by
      intro r mem
      rcases List.mem_append.mp mem with tail | prior
      · obtain ⟨t,mt,rfl⟩ := List.mem_map.mp tail
        exact short t (List.mem_append_right _ (List.mem_reverse.mp mt))
      · rcases List.mem_append.mp prior with inFront | last
        · obtain ⟨t,mt,rfl⟩ := List.mem_map.mp inFront
          exact short t (List.mem_append_left _ (List.mem_reverse.mp mt))
        · have : r=g := by simpa using last
          simpa [this] using gShort
    have positiveDual : ∀ r ∈ [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g], 0 < r.copies := by
      intro r mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact positive f (by simp)
      · exact positive e (by simp)
      · exact positive d (by simp)
      · exact positive c (by simp)
      · exact positive b (by simp)
      · exact positive a (by simp)
      · exact positive _ (by simp)
    exact not_unit_at_representative target f.dual e.dual d.dual c.dual b.dual a.dual g
      (by simp [KernelRun.dual,hf]) (by simp [KernelRun.dual,he]) (by simp [KernelRun.dual,hd])
      (by simp [KernelRun.dual,hc]) (by simp [KernelRun.dual,hb]) (by simp [KernelRun.dual,ha]) hg
      positiveDual (q.reverse.map KernelRun.dual) (p.reverse.map KernelRun.dual ++ [g]) free.dual
      shape bounds (Or.inl (by simpa using qShort))
      (Or.inr ⟨free.dual,by rw [shape]; exact List.mem_append_cons_self,long⟩) rfl unitDual

end Jones.TL₄.FoldKernelTransfer
