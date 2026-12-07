import Proofs.FourStrandJonesTrace

/-! The two-dimensional folded Burau block at the inverse parameter. -/

namespace Jones.TL₄

private def combination (a b : Rat) (u v : Column2 Rat) : Column2 Rat :=
  fun j => a*u j + b*v j

private def scale (a : Rat) (u : Column2 Rat) : Column2 Rat := fun j => a*u j

private def changeBasis (u : Column2 Rat) : Column2 Rat
  | .parallel => u .parallel - 17*u .nested
  | .nested => 17*u .parallel - 16*u .nested

private theorem generator_linear (t ti : Rat) (c : Crossing 2) (a b : Rat) (u v : Column2 Rat) :
    burauGenerator2 t ti c (combination a b u v) =
      combination a b (burauGenerator2 t ti c u) (burauGenerator2 t ti c v) := by
  funext j
  cases j <;> cases hs : c.sign <;> by_cases hi : c.index.val = 0 <;>
    simp [burauGenerator2,combination,hs,hi] <;> grind

private theorem generator_scale (t ti : Rat) (c : Crossing 2) (a : Rat) (u : Column2 Rat) :
    burauGenerator2 t ti c (scale a u) = scale a (burauGenerator2 t ti c u) := by
  have toCombine (v : Column2 Rat) : scale a v = combination a 0 v v := by
    funext j
    simp [scale,combination,Rat.zero_mul,Rat.add_zero]
  simpa only [← toCombine] using generator_linear t ti c a 0 u u

private theorem word_linear (t ti : Rat) (w : BraidWord 3) (a b : Rat) (u v : Column2 Rat) :
    foldedBurauWord t ti w (combination a b u v) =
      combination a b (foldedBurauWord t ti w u) (foldedBurauWord t ti w v) := by
  induction w with
  | nil => rfl
  | cons c w ih => simp only [foldedBurauWord,ih,generator_linear]

private theorem generator_intertwine (c : Crossing 3) (u : Column2 Rat) :
    burauGenerator2 16 (1/16) (foldCrossing c) (changeBasis u) =
      scale ((-16 : Rat)^c.sign.exponent)
        (changeBasis (burauGenerator2 (1/16) 16 (foldCrossing c) u)) := by
  obtain ⟨i,s⟩ := c
  funext j
  rcases fin_three i with rfl | rfl | rfl <;> cases s <;> cases j <;>
    simp [burauGenerator2,foldCrossing,changeBasis,scale,Sign.exponent] <;> grind

private theorem word_intertwine (w : BraidWord 3) (u : Column2 Rat) :
    foldedBurauWord 16 (1/16) w (changeBasis u) =
      scale ((-16 : Rat)^writhe w) (changeBasis (foldedBurauWord (1/16) 16 w u)) := by
  induction w with
  | nil => funext j; simp [foldedBurauWord,writhe,scale,Rat.one_mul]
  | cons c w ih =>
    have total : writhe (c :: w) = c.sign.exponent + writhe w := rfl
    rw [foldedBurauWord,ih,generator_scale,generator_intertwine,total,Rat.zpow_add (by decide : (-16 : Rat) ≠ 0)]
    funext j
    simp only [foldedBurauWord,scale]
    grind

/-- Inverting the parameter of the folded block multiplies its trace
by the indicated writhe factor. -/
theorem folded_trace_inverse_at_sixteen (w : BraidWord 3) :
    foldedBurauTrace (16 : Rat) (1/16) w =
      (-16 : Rat)^writhe w * foldedBurauTrace (1/16 : Rat) 16 w := by
  let e0 : Column2 Rat := supported .parallel 1
  let e1 : Column2 Rat := supported .nested 1
  have basis0 : changeBasis e0 = combination 1 17 e0 e1 := by
    funext j
    cases j <;> decide +kernel
  have basis1 : changeBasis e1 = combination (-17) (-16) e0 e1 := by
    funext j
    cases j <;> decide +kernel
  have first := word_intertwine w e0
  have second := word_intertwine w e1
  rw [basis0,word_linear] at first
  rw [basis1,word_linear] at second
  have firstTop := congrFun first .parallel
  have firstBottom := congrFun first .nested
  have secondTop := congrFun second .parallel
  have secondBottom := congrFun second .nested
  change foldedBurauWord 16 (1/16) w e0 .parallel +
      foldedBurauWord 16 (1/16) w e1 .nested =
    (-16 : Rat)^writhe w *
      (foldedBurauWord (1/16) 16 w e0 .parallel + foldedBurauWord (1/16) 16 w e1 .nested)
  simp only [combination,scale,changeBasis,Rat.one_mul] at firstTop firstBottom secondTop secondBottom
  grind


end Jones.TL₄
