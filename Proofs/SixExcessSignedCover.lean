import Proofs.SixExcessUnsignedCover
import Proofs.BraidReductionCertificate

/-! Enumerate the signings of the checked unsigned representatives,
using the proved boundary constraints and mirroring. -/

namespace Jones.OverlapPartition

open AdjacentProjection

private def signWord (n : Nat) : List Nat → List (BraidWord n)
  | [] => [[]]
  | i :: rest =>
    if h : i < n then
      (signWord n rest).flatMap fun w => [⟨⟨i,h⟩,.positive⟩ :: w,⟨⟨i,h⟩,.negative⟩ :: w]
    else []

private theorem signWord_covers (w : BraidWord n) : w ∈ signWord n (unsigned w) := by
  induction w with
  | nil => exact List.mem_cons_self
  | cons c w ih =>
    obtain ⟨⟨i,bound⟩,s⟩ := c
    change ⟨⟨i,bound⟩,s⟩ :: w ∈ signWord n (i :: unsigned w)
    rw [signWord,dite_eq_left bound]
    exact List.mem_flatMap.mpr ⟨w,ih,by cases s <;> simp⟩

def firstPositive : BraidWord n → Bool
  | [] => true
  | c :: _ => c.sign = .positive

private def uniform (w : BraidWord n) (i : Fin n) (s : Sign) : Bool :=
  w.all fun c => c.index != i || c.sign == s

private theorem uniform_of_signs (w : BraidWord n) (i : Fin n) (s : Sign)
    (signs : ∀ c ∈ w, c.index = i → c.sign = s) : uniform w i s = true := by
  apply List.all_eq_true.mpr
  intro c hc
  by_cases same : c.index = i
  · simp [signs c hc same]
  · simp [same]

private def checkEndOnIndices (is : List (Fin n)) (w : BraidWord n) (i j : Fin n) : Bool :=
  if is.count i = 2 ∧ is.count j ≤ 3 then
    [Sign.positive,.negative].any fun s =>
      uniform w i s && (is.count j != 2 || uniform w j s.flip)
  else true

private def checkEnd (w : BraidWord n) (i j : Fin n) : Bool :=
  checkEndOnIndices (w.map Crossing.index) w i j

private theorem checkEnd_of_constraints (w : BraidWord n) (i j : Fin n)
    (constraints : ShortBoundarySigns ⟨n,w⟩)
    (adjacent : i.val+1 = j.val ∨ j.val+1 = i.val)
    (unique : ∀ k : Fin n, i.val+1 = k.val ∨ k.val+1 = i.val → k = j) :
    checkEnd w i j = true := by
  unfold checkEnd checkEndOnIndices
  split
  next conditions =>
    obtain ⟨s,signI,signJ⟩ := constraints i j adjacent unique conditions.1 conditions.2
    apply List.any_eq_true.mpr
    refine ⟨s,by cases s <;> simp,?_⟩
    rw [uniform_of_signs w i s signI]
    by_cases double : (w.map Crossing.index).count j = 2
    · simp [double,uniform_of_signs w j s.flip (signJ double)]
    · simp [double]
  next => rfl

def checkEnds (w : BraidWord n) : Bool :=
  if width : 2 ≤ n then
    checkEnd w ⟨0,by omega⟩ ⟨1,by omega⟩ &&
      checkEnd w ⟨n-1,by omega⟩ ⟨n-2,by omega⟩
  else true

private theorem checkEnd_perm {u v : BraidWord n} (same : u.Perm v) (i j : Fin n) :
    checkEnd u i j = checkEnd v i j := by
  have counts (k : Fin n) := (same.map Crossing.index).count_eq k
  simp only [checkEnd, checkEndOnIndices, uniform, counts, same.all_eq]

/-- The boundary sign test uses only the multiset of signed crossings. -/
theorem checkEnds_perm {u v : BraidWord n} (same : u.Perm v) : checkEnds u = checkEnds v := by
  unfold checkEnds
  split
  · simp only [checkEnd_perm same]
  · rfl

private theorem uniform_mirror (w : BraidWord n) (i : Fin n) (s : Sign) :
    uniform (w.map Crossing.mirror) i s.flip = uniform w i s := by
  simp only [uniform,List.all_map]
  apply List.all_congr rfl
  rintro ⟨j,t⟩
  cases s <;> cases t <;> rfl

private theorem checkEnd_mirror (w : BraidWord n) (i j : Fin n) :
    checkEnd (w.map Crossing.mirror) i j = checkEnd w i j := by
  have indices : (w.map Crossing.mirror).map Crossing.index = w.map Crossing.index :=
    Braid.indices_mirror ⟨n,w⟩
  have pos (k : Fin n) := uniform_mirror w k .negative
  have neg (k : Fin n) := uniform_mirror w k .positive
  simp only [Sign.flip] at pos neg
  simp only [checkEnd,checkEndOnIndices,indices,List.any_cons,List.any_nil,Bool.or_false,Sign.flip,pos,neg]
  rw [Bool.or_comm]

/-- Mirroring flips both signs in every boundary sign constraint. -/
theorem checkEnds_mirror (w : BraidWord n) : checkEnds (w.map Crossing.mirror) = checkEnds w := by
  unfold checkEnds
  split
  · simp only [checkEnd_mirror]
  · rfl

open HorizontalReflection in
private theorem checkEnd_reflect (w : BraidWord n) (i j : Fin n) :
    checkEnd (w.map reflectCrossing) i.rev j.rev = checkEnd w i j := by
  have counts (k : Fin n) :
      ((w.map reflectCrossing).map Crossing.index).count k.rev = (w.map Crossing.index).count k := by
    simp only [List.count_eq_countP,List.map_map,List.countP_map]
    apply List.countP_congr
    intro c _
    by_cases same : c.index = k <;> simp [reflectCrossing,same]
  have signs (k : Fin n) (s : Sign) :
      uniform (w.map reflectCrossing) k.rev s = uniform w k s := by
    simp only [uniform,List.all_map]
    apply List.all_congr rfl
    intro c
    have same : (c.index.rev != k.rev) = (c.index != k) := by
      apply Bool.eq_iff_iff.mpr
      simp [bne_iff_ne]
    change (c.index.rev != k.rev || c.sign == s) = _
    rw [same]
  simp only [checkEnd,checkEndOnIndices,counts,signs]

/-- Horizontal reflection exchanges the left and right boundary sign tests. -/
theorem checkEnds_reflect (w : BraidWord n) :
    checkEnds (w.map HorizontalReflection.reflectCrossing) = checkEnds w := by
  by_cases width : 2 ≤ n
  · let left : Fin n := ⟨0,by omega⟩
    let next : Fin n := ⟨1,by omega⟩
    let right : Fin n := ⟨n-1,by omega⟩
    let prev : Fin n := ⟨n-2,by omega⟩
    have outer : left.rev = right := Fin.ext (by simp [left,right,Fin.val_rev])
    have inner : next.rev = prev := Fin.ext (by simp [next,prev,Fin.val_rev])
    have otherOuter : right.rev = left := by rw [← outer,Fin.rev_rev]
    have otherInner : prev.rev = next := by rw [← inner,Fin.rev_rev]
    simp only [checkEnds,dite_eq_left width]
    let v := w.map HorizontalReflection.reflectCrossing
    change (checkEnd v left next && checkEnd v right prev) =
      (checkEnd w left next && checkEnd w right prev)
    have leftEq := checkEnd_reflect w right prev
    have rightEq := checkEnd_reflect w left next
    rw [otherOuter,otherInner] at leftEq
    rw [outer,inner] at rightEq
    rw [leftEq,rightEq,Bool.and_comm]
  · simp [checkEnds,width]

/-- Boundary sign checks pass when neither outer generator occurs twice. -/
theorem checkEnds_of_outer_counts_ne_two (w : BraidWord n) (width : 2 ≤ n)
    (low : (w.map Crossing.index).count ⟨0,by omega⟩ ≠ 2)
    (high : (w.map Crossing.index).count ⟨n-1,by omega⟩ ≠ 2) : checkEnds w = true := by
  simp [checkEnds,width,checkEnd,checkEndOnIndices,low,high]

/-- Check the boundary signs visible in a subword, with the original generator counts. -/
def checkPartialEnds (indices : List (Fin n)) (w : BraidWord n) : Bool :=
  if width : 2 ≤ n then
    checkEndOnIndices indices w ⟨0,by omega⟩ ⟨1,by omega⟩ &&
      checkEndOnIndices indices w ⟨n-1,by omega⟩ ⟨n-2,by omega⟩
  else true

private theorem checkEnd_drop (w : BraidWord n) (i j : Fin n) (cut : Nat)
    (accepted : checkEnd w i j = true) :
    checkEndOnIndices (w.map Crossing.index) (w.drop cut) i j = true := by
  have inherits (k : Fin n) (s : Sign) (pass : uniform w k s = true) :
      uniform (w.drop cut) k s = true :=
    List.all_eq_true.mpr (fun c found => List.all_eq_true.mp pass c (List.mem_of_mem_drop found))
  unfold checkEnd checkEndOnIndices at accepted
  unfold checkEndOnIndices
  by_cases condition : (w.map Crossing.index).count i = 2 ∧ (w.map Crossing.index).count j ≤ 3
  · rw [ite_eq_left condition] at accepted ⊢
    obtain ⟨s,listed,valid⟩ := List.any_eq_true.mp accepted
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp valid
    apply List.any_eq_true.mpr
    refine ⟨s,listed,Bool.and_eq_true_iff.mpr ⟨inherits i s left,?_⟩⟩
    rcases Bool.or_eq_true_iff.mp right with count | sign
    · exact Bool.or_eq_true_iff.mpr (.inl count)
    · exact Bool.or_eq_true_iff.mpr (.inr (inherits j s.flip sign))
  · rw [ite_eq_right condition]

theorem checkPartialEnds_drop (w : BraidWord n) (cut : Nat) (accepted : checkEnds w = true) :
    checkPartialEnds (w.map Crossing.index) (w.drop cut) = true := by
  by_cases width : 2 ≤ n
  · simp only [checkEnds,dite_eq_left width,Bool.and_eq_true] at accepted
    simp only [checkPartialEnds,dite_eq_left width,Bool.and_eq_true]
    exact ⟨checkEnd_drop w _ _ cut accepted.1,checkEnd_drop w _ _ cut accepted.2⟩
  · simp [checkPartialEnds,width]

theorem checkEnds_of_constraints (w : BraidWord n) (constraints : ShortBoundarySigns ⟨n,w⟩) :
    checkEnds w = true := by
  unfold checkEnds
  split
  next width =>
    rw [Bool.and_eq_true]
    constructor
    · apply checkEnd_of_constraints w _ _ constraints (.inl rfl)
      intro k adjacent
      apply Fin.ext
      change 0+1 = k.val ∨ k.val+1 = 0 at adjacent
      change k.val = 1
      omega
    · apply checkEnd_of_constraints w _ _ constraints
      · right
        change n-2+1 = n-1
        omega
      · intro k adjacent
        apply Fin.ext
        have inside := k.isLt
        change n-1+1 = k.val ∨ k.val+1 = n-1 at adjacent
        change k.val = n-2
        omega
  next => rfl

private def signedProfiles (n : Nat) : List (BraidWord n) :=
  (sixExcessUnsignedOrders n).flatMap fun order =>
    (signWord n order).filter fun w => firstPositive w && checkEnds w

private theorem signed_membership (w : BraidWord n) (order : unsigned w ∈ sixExcessUnsignedOrders n)
    (positive : firstPositive w = true) (constraints : ShortBoundarySigns ⟨n,w⟩) :
    w ∈ signedProfiles n :=
  List.mem_flatMap.mpr ⟨unsigned w,order,List.mem_filter.mpr
    ⟨signWord_covers w,by rw [positive,checkEnds_of_constraints w constraints]; decide⟩⟩

theorem unsigned_mirror (b : Braid) : unsigned b.mirror.word = unsigned b.word := by
  calc
    unsigned b.mirror.word = (b.mirror.word.map Crossing.index).map Fin.val := List.map_map.symm
    _ = (b.word.map Crossing.index).map Fin.val := congrArg (List.map Fin.val) (Braid.indices_mirror b)
    _ = unsigned b.word := List.map_map

theorem boundary_mirror (b : Braid) (constraints : ShortBoundarySigns b) :
    ShortBoundarySigns b.mirror := by
  intro i j adjacent unique double few
  have indices := Braid.indices_mirror b
  rw [indices] at double few
  obtain ⟨s,signI,signJ⟩ := constraints i j adjacent unique double few
  refine ⟨s.flip,?_,?_⟩
  · intro c member atI
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp member
    change d.index = i at atI
    exact congrArg Sign.flip (signI d hd atI)
  · intro two c member atJ
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp member
    change d.index = j at atJ
    exact congrArg Sign.flip (signJ (by rwa [indices] at two) d hd atJ)

private def detectedClass (b : Braid) : Bool := b.word.length ≤ 9 || b.gaps ≤ 2

private def quickReduction (w : BraidWord n) :=
  BraidReduction.reduceTo detectedClass 2 0 ⟨n,w⟩

/-- Signings of the checked orders with a positive first sign and the
boundary constraints, omitting words resolved by quick shortening. -/
def sixExcessSignedWords (n : Nat) : List (BraidWord n) :=
  (signedProfiles n).filter fun w => !(quickReduction w).isSome

/-- The sign and quick-shortening filters for a representative in the
six-excess signed cover. -/
def retainSixExcessSigning (w : BraidWord n) : Bool :=
  firstPositive w && checkEnds w && !(quickReduction w).isSome

private theorem unsigned_of_mem_signWord {n : Nat} {w : BraidWord n} {order : List Nat}
    (member : w ∈ signWord n order) : unsigned w = order := by
  induction order generalizing w with
  | nil =>
    have empty : w = [] := by simpa [signWord] using member
    simp [empty, unsigned]
  | cons i is ih =>
    by_cases inside : i < n
    · simp only [signWord, dite_eq_left inside, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at member
      obtain ⟨suffix, known, rfl | rfl⟩ := member
      all_goals
        change i :: unsigned suffix = i :: is
        rw [ih known]
    · simp [signWord,inside] at member

/-- Membership separates into the unsigned order and the filters on its signing. -/
theorem mem_sixExcessSignedWords_iff (w : BraidWord n) :
    w ∈ sixExcessSignedWords n ↔ unsigned w ∈ sixExcessUnsignedOrders n ∧
      retainSixExcessSigning w = true := by
  simp only [sixExcessSignedWords, signedProfiles, List.mem_filter, List.mem_flatMap,
    retainSixExcessSigning, Bool.and_eq_true]
  constructor
  · intro ⟨⟨order,listed,signed,signs⟩,quick⟩
    exact ⟨unsigned_of_mem_signWord signed ▸ listed,signs,quick⟩
  · intro ⟨listed,signs,quick⟩
    exact ⟨⟨unsigned w,listed,signWord_covers w,signs⟩,quick⟩

theorem sixExcessSignedWords_width {w : BraidWord n}
    (member : w ∈ sixExcessSignedWords n) : n = 4 ∨ n = 5 := by
  obtain ⟨_,order,_⟩ := List.mem_flatMap.mp (List.mem_filter.mp member).1
  exact sixExcessUnsignedOrders_width order

private theorem quick_or_member (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (listed : b.word ∈ signedProfiles b.gaps) :
    IsUnknot b ∨ b.word ∈ sixExcessSignedWords b.gaps := by
  cases h : quickReduction b.word with
  | none => exact .inr (List.mem_filter.mpr ⟨listed,by simp [h]⟩)
  | some cert =>
    have smallKnot := SingletonCut.isKnot_of_markov cert.sound knot
    have smallUnit := (jonesCoefficient_markov cert.sound).symm.trans unit
    have accepted := cert.accept
    simp only [detectedClass,Bool.or_eq_true,decide_eq_true_eq] at accepted
    rcases accepted with short | narrow
    · exact .inl (cert.sound.trans (detectsUnknot_of_word_length_le_nine cert.reached smallKnot smallUnit short))
    · exact .inl (cert.sound.trans (TL₃.detectsUnknot_of_gaps_le_two cert.reached narrow smallUnit))

/-- It suffices to decide the listed signed representatives to prove
Jones unknot detection at crossing excess at most six. -/
theorem reduce_six_excess_to_signed_words_minimal (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (length : b.word.length ≤ b.gaps+6) :
    IsUnknot b ∨ ∃ small : Braid, small.word ∈ sixExcessSignedWords small.gaps ∧ IsKnot small ∧
      jonesCoefficient small = oneCoefficient ∧ WidthMinimalAtSix small ∧ (IsUnknot b ↔ IsUnknot small) := by
  rcases reduce_six_excess_to_unsigned_orders_minimal b knot unit length with solved |
    ⟨small,move,smallKnot,smallUnit,_,order,boundary,minimal⟩
  · exact .inl solved
  have finish (a : Braid) (listed : a.word ∈ signedProfiles a.gaps) (aKnot : IsKnot a)
      (aUnit : jonesCoefficient a = oneCoefficient) (minimal : WidthMinimalAtSix a) (iffUnknot : IsUnknot b ↔ IsUnknot a) :
      IsUnknot b ∨ ∃ next : Braid, next.word ∈ sixExcessSignedWords next.gaps ∧ IsKnot next ∧
        jonesCoefficient next = oneCoefficient ∧ WidthMinimalAtSix next ∧ (IsUnknot b ↔ IsUnknot next) := by
    rcases quick_or_member a aKnot aUnit listed with solved | pending
    · exact .inl (iffUnknot.mpr solved)
    · exact .inr ⟨a,pending,aKnot,aUnit,minimal,iffUnknot⟩
  have unknot : IsUnknot b ↔ IsUnknot small := ⟨move.symm.trans,move.trans⟩
  by_cases positive : firstPositive small.word = true
  · exact finish small (signed_membership small.word order positive boundary) smallKnot smallUnit minimal unknot
  have mirroredPositive : firstPositive small.mirror.word = true := by
    obtain ⟨n,w⟩ := small
    cases w with
    | nil => simp [firstPositive] at positive
    | cons c tail => cases h : c.sign <;>
      simp_all [firstPositive,Braid.mirror,Crossing.mirror,Sign.flip]
  have mirroredOrder : unsigned small.mirror.word ∈ sixExcessUnsignedOrders small.mirror.gaps := by
    have same := unsigned_mirror small
    exact same.symm ▸ order
  have mirroredKnot : IsKnot small.mirror := by
    rw [CoxeterBraid.isKnot_iff_closureCount,Braid.indices_mirror]
    exact (CoxeterBraid.isKnot_iff_closureCount _).mp smallKnot
  have mirroredUnit : jonesCoefficient small.mirror = oneCoefficient := by
    funext e
    rw [show jonesCoefficient small.mirror e = jonesCoefficient small (-e) from
      ThreeStrand.jonesCoefficient_mirror small.word e]
    simp [smallUnit,oneCoefficient]
  exact finish small.mirror
    (signed_membership _ mirroredOrder mirroredPositive (boundary_mirror small boundary))
    mirroredKnot mirroredUnit minimal.mirror (unknot.trans (isUnknot_mirror_iff small).symm)

theorem reduce_six_excess_to_signed_words (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (length : b.word.length ≤ b.gaps+6) :
    IsUnknot b ∨ ∃ small : Braid, small.word ∈ sixExcessSignedWords small.gaps ∧ IsKnot small ∧
      jonesCoefficient small = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot small) := by
  rcases reduce_six_excess_to_signed_words_minimal b knot unit length with solved |
    ⟨small,member,smallKnot,smallUnit,_,equiv⟩
  · exact .inl solved
  · exact .inr ⟨small,member,smallKnot,smallUnit,equiv⟩

end Jones.OverlapPartition
