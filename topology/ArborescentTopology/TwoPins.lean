import ArborescentTopology.WordSpan

/-!
# An elementary crossing in the open page coordinates
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

def duo (b : Bool) (t : I) (j : Bool) : Plane := outside (track b (!j) t).val

theorem duo_moving (b : Bool) : Moving (duo b) := by
  intro j
  have a : Continuous (fun t => (track b (!j) t).val) := (arc_continuous b (!j)).fst
  have n := continuous_const (y := (1:ℝ)) |>.sub (SumBall.norm_continuous.comp a)
  have k (t) : 1 - SumBall.norm (track b (!j) t).val ≠ 0 := by linarith [Screen.low b (!j) t]
  exact ((a.fst.div_const 2).div n k).prodMk (a.snd.div n k)

theorem duo_crossing (b : Bool) : openBraid (duo b) = crossing b := by
  have k (t j) : diskPoint (duo b t j) = track b (!j) t :=
    Subtype.ext (inside_outside (by linarith [Screen.low b (!j) t]))
  rw [open_range,crossing]
  ext x
  constructor
  · rintro ⟨t,j,rfl⟩
    exact ⟨!j,t,by rw [k]⟩
  rintro ⟨j,t,rfl⟩
  exact ⟨t,!j,by rw [k,Bool.not_not]⟩

def pins (j k : Bool) : Plane := (sign j * sign k,0)

theorem duo_start (b) : duo b 0 = pins true := by
  funext k
  cases k <;> norm_num [duo,Diagram.track_start,outside,norm_endpoint,endpoint,Disk.side,sign,pins,SumBall.norm]

theorem duo_end (b) : duo b 1 = pins false := by
  funext k
  cases k <;> norm_num [duo,Diagram.track_end,outside,norm_endpoint,endpoint,Disk.side,sign,pins,SumBall.norm]

def above (b j : Bool) := if b then !j else j

def rankTwo (j k : Bool) := sign j * sign k

theorem rankTwo_inj (j) : Function.Injective (rankTwo j) := by
  rintro (_|_) (_|_) <;> cases j <;> norm_num [rankTwo,sign]

theorem duo_priority (b) : Priority (rankTwo (!b)) (duo b) := by
  intro t i j n e
  have a : (duo b t true).1 = (duo b t false).1 := by cases i <;> cases j <;> grind
  have l : 0 < 1 - SumBall.norm (track b false t).val := by linarith [Screen.low b false t]
  rw [Screen.norm_track] at l
  simp only [duo,outside,Bool.not_true,Bool.not_false,Screen.norm_track] at a
  have v := div_left_inj₀ l.ne' |>.mp a
  have h := (crossing_unique b t t).mp (Prod.ext (div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0) |>.mp v) rfl)
  obtain rfl := h.1
  have d := Diagram.Flow.overstrand b
  simp only [Diagram.Flow.height,arc] at d
  have s := div_lt_div_of_pos_right d l
  cases b <;> cases i <;> cases j <;> norm_num [duo,outside,Screen.norm_track,rankTwo,sign,Ordered] at s ⊢ <;> first | exact s | exact (n rfl).elim

end Jones.Arborescent.Pillow.Geometry.Weave
