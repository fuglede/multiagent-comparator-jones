import Proofs.SignedArtinMoves
import Proofs.SingletonCutStateSum

/-!
# Descending chains of adjacent braid generators

A descending chain of one sign shifts each higher generator of its
interval down one index when it passes that generator to its left.
-/

namespace Jones.SignedBraidStairs

open SignedArtin SingletonCut

local infix:50 " ≈ₐ " => Equivalent

/-- Descending indices from `low + count - 1` through `low`. -/
def stair (low : Nat) : (count : Nat) → low + count ≤ n → Sign → BraidWord n
  | 0, _, _ => []
  | count+1, fits, s => ⟨⟨low+count, by omega⟩,s⟩ :: stair low count (by omega) s

theorem mem_bounds {low count : Nat} {fits : low+count ≤ n} {s : Sign} {c : Crossing n}
    (member : c ∈ stair low count fits s) : low ≤ c.index.val ∧ c.index.val < low+count := by
  induction count with
  | zero => simp [stair] at member
  | succ k ih =>
    change c ∈ ⟨⟨low+k,_⟩,s⟩ :: stair low k _ s at member
    rcases List.mem_cons.mp member with rfl | rest
    · simp
    · have h := ih rest
      omega

theorem stair_split (low a b : Nat) (fits : low+(a+b) ≤ n) (s : Sign) :
    stair low (a+b) fits s = stair (low+a) b (by omega) s ++ stair low a (by omega) s := by
  induction b with
  | zero => simp [stair]
  | succ b ih =>
    change ⟨⟨low+(a+b),_⟩,s⟩ :: stair low (a+b) _ s =
      ⟨⟨low+a+b,_⟩,s⟩ :: (stair (low+a) b _ s ++ stair low a _ s)
    rw [ih]
    simp only [Nat.add_assoc]

/-- Shifting every crossing of a descending chain shifts its bottom index. -/
theorem stair_map (low count : Nat) (fits : low+count ≤ k) (s : Sign)
    (offset : Nat) (range : offset+k ≤ n) :
    (stair low count fits s).map (liftCrossing offset range) =
      stair (low+offset) count (by omega) s := by
  induction count with
  | zero => rfl
  | succ k ih =>
    change liftCrossing offset range ⟨⟨low+k,_⟩,s⟩ ::
        (stair low k _ s).map (liftCrossing offset range) =
      ⟨⟨low+offset+k,_⟩,s⟩ :: stair (low+offset) k _ s
    rw [ih (by omega)]
    have index : low+k+offset = low+offset+k := by omega
    simp only [liftCrossing, ResolutionColumnInterval.liftRow, index]

private theorem slide_right (u : BraidWord n) (c : Crossing n)
    (apart : ∀ d ∈ u, c.index.val+1 < d.index.val ∨ d.index.val+1 < c.index.val) :
    u ++ [c] ≈ₐ c :: u := by
  induction u with
  | nil => exact .refl _
  | cons d u ih =>
    calc
      (d :: u) ++ [c] ≈ₐ d :: c :: u := by
        simpa only [List.append_nil, List.cons_append, List.nil_append] using
          (ih (fun x hx => apart x (List.mem_cons_of_mem _ hx))).context [d] []
      _ ≈ₐ c :: d :: u := by
        simpa only [List.nil_append, List.cons_append] using
          (commute_signed d.index c.index d.sign c.sign (apart d List.mem_cons_self).symm).context [] u

/-- Blocks on disjoint strand pairs commute, keeping the order of
crossings within each block. -/
theorem commute_words (u v : BraidWord n)
    (apart : ∀ c ∈ u, ∀ d ∈ v, c.index.val+1 < d.index.val ∨ d.index.val+1 < c.index.val) :
    u ++ v ≈ₐ v ++ u := by
  induction v with
  | nil => simp; exact .refl _
  | cons c v ih =>
    have step := (slide_right u c (fun d hd => (apart d hd c List.mem_cons_self).symm)).context [] v
    have finish := (ih (fun d hd x hx => apart d hd x (List.mem_cons_of_mem _ hx))).context [c] []
    have moved : u ++ c :: v ≈ₐ c :: (u ++ v) := by
      simpa only [List.nil_append, List.cons_append, List.append_assoc] using step
    exact moved.trans (by
      simpa only [List.nil_append, List.cons_append, List.append_nil] using finish)

private theorem shift_crossing (low count : Nat) (fits : low+count ≤ n) (s : Sign) (c : Crossing n)
    (above : low < c.index.val) (inside : c.index.val < low+count) :
    stair low count fits s ++ [c] ≈ₐ
      (⟨⟨c.index.val-1, by have := c.index.isLt; omega⟩,c.sign⟩ : Crossing n) :: stair low count fits s := by
  let j := c.index.val
  let p : Fin n := ⟨j-1, by have := c.index.isLt; omega⟩
  let hi : BraidWord n := stair (j+1) (low+count-(j+1)) (by omega) s
  let lo : BraidWord n := stair low (j-1-low) (by omega) s
  let a : Crossing n := ⟨c.index,s⟩
  let b : Crossing n := ⟨p,s⟩
  let d : Crossing n := ⟨p,c.sign⟩
  have above' : low < j := above
  have inside' : j < low+count := inside
  have bound := c.index.isLt
  have counts : (j-1-low+2) + (low+count-(j+1)) = count := by omega
  have start : low+(j-1-low+2) = j+1 := by omega
  have split : stair low count fits s = hi ++ [a,b] ++ lo := by
    have pieces := stair_split low (j-1-low+2) (low+count-(j+1)) (by omega : low+((j-1-low+2)+(low+count-(j+1))) ≤ n) s
    have bottom : stair low (j-1-low+2) (by omega : low+(j-1-low+2) ≤ n) s = [a,b] ++ lo := by
      change ⟨⟨low+(j-1-low+1),_⟩,s⟩ :: ⟨⟨low+(j-1-low),_⟩,s⟩ :: lo = a :: b :: lo
      have ha : low+(j-1-low+1) = c.index.val := by change _ = j; omega
      have hb : low+(j-1-low) = p.val := by dsimp [p]; omega
      have head : (⟨⟨low+(j-1-low+1),by omega⟩,s⟩ : Crossing n) = a :=
        congrArg (fun i => (⟨i,s⟩ : Crossing n)) (Fin.ext ha)
      have next : (⟨⟨low+(j-1-low),by omega⟩,s⟩ : Crossing n) = b :=
        congrArg (fun i => (⟨i,s⟩ : Crossing n)) (Fin.ext hb)
      rw [head,next]
    simpa only [counts,start,hi,bottom,List.append_assoc] using pieces
  have cd : lo ++ [c] ≈ₐ c :: lo := slide_right lo c (fun x hx => .inr (by
    have limits := mem_bounds hx
    change low ≤ x.index.val ∧ x.index.val < low+(j-1-low) at limits
    change x.index.val+1 < j
    omega))
  have dh : hi ++ [d] ≈ₐ d :: hi := slide_right hi d (fun x hx => .inl (by
    have limits := mem_bounds hx
    change j+1 ≤ x.index.val ∧ _ at limits
    change j-1+1 < x.index.val
    omega))
  have three : [a,b,c] ≈ₐ [d,a,b] := by
    have adj : p.val + 1 = c.index.val := by change j-1+1 = j; omega
    simpa only [a,b,d] using braid_signed_right c.index p s c.sign (.inr adj)
  change stair low count fits s ++ [c] ≈ₐ d :: stair low count fits s
  rw [split]
  calc
    (hi ++ [a,b] ++ lo) ++ [c] ≈ₐ hi ++ [a,b,c] ++ lo := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
        cd.context (hi ++ [a,b]) []
    _ ≈ₐ hi ++ [d,a,b] ++ lo := three.context hi lo
    _ ≈ₐ d :: (hi ++ [a,b] ++ lo) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using dh.context [] ([a,b] ++ lo)

/-- The signed descending chain shifts a block supported strictly
above its bottom generator down one index. -/
theorem shift_word (low count : Nat) (fits : low+count ≤ n) (s : Sign)
    (w : BraidWord k) (inside : low+1+k ≤ low+count) :
    stair low count fits s ++ w.map (liftCrossing (low+1) (by omega)) ≈ₐ
      w.map (liftCrossing low (by omega)) ++ stair low count fits s := by
  induction w with
  | nil => simp; exact .refl _
  | cons c w ih =>
    let high := liftCrossing (low+1) (by omega : low+1+k ≤ n) c
    let small := liftCrossing low (by omega : low+k ≤ n) c
    have hc := c.index.isLt
    have move := shift_crossing low count fits s high
      (by dsimp [high, liftCrossing, ResolutionColumnInterval.liftRow]; omega)
      (by dsimp [high, liftCrossing, ResolutionColumnInterval.liftRow]; omega)
    have image : (⟨⟨high.index.val-1, by have := high.index.isLt; omega⟩,high.sign⟩ : Crossing n) = small := by
      obtain ⟨idx,t⟩ := c
      simp only [high,small,liftCrossing,ResolutionColumnInterval.liftRow,Crossing.mk.injEq,Fin.mk.injEq,and_true]
      omega
    rw [image] at move
    have head := move.context [] (w.map (liftCrossing (low+1) (by omega)))
    have tail := ih.context [small] []
    have moved : stair low count fits s ++ (high :: w.map (liftCrossing (low+1) (by omega))) ≈ₐ
        small :: (stair low count fits s ++ w.map (liftCrossing (low+1) (by omega))) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using head
    simpa only [high,small,List.map_cons,List.append_assoc,List.cons_append,List.nil_append,List.append_nil]
      using moved.trans (by simpa only [List.cons_append,List.nil_append,List.append_nil] using tail)

/-- Move the gap of a crossing down one when it is positive as an index. -/
def lowerGap (c : Crossing n) : Crossing n :=
  ⟨⟨c.index.val-1, Nat.lt_of_le_of_lt (Nat.sub_le ..) c.index.isLt⟩,c.sign⟩

/-- Shift a word supported strictly above the bottom generator of a stair. -/
theorem shift_supported_word (low count : Nat) (fits : low+count ≤ n) (s : Sign)
    (w : BraidWord n) (inside : ∀ c ∈ w, low < c.index.val ∧ c.index.val < low+count) :
    stair low count fits s ++ w ≈ₐ w.map lowerGap ++ stair low count fits s := by
  induction w with
  | nil => simpa only [List.map_nil,List.append_nil,List.nil_append] using Equivalent.refl (stair low count fits s)
  | cons c tail ih =>
    obtain ⟨higher,below⟩ := inside c List.mem_cons_self
    have first := (shift_crossing low count fits s c higher below).context [] tail
    have rest := (ih fun d hd => inside d (List.mem_cons_of_mem _ hd)).context [lowerGap c] []
    calc
      _ ≈ₐ lowerGap c :: (stair low count fits s ++ tail) := by
        simpa only [lowerGap,List.nil_append,List.append_assoc,List.cons_append] using first
      _ ≈ₐ _ := by
        simpa only [List.map_cons,List.nil_append,List.append_nil,List.cons_append] using rest

end Jones.SignedBraidStairs
