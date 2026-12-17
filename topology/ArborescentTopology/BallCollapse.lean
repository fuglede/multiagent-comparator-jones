import ArborescentTopology.CellularBall

/-!
# Collapsing just the boundary of the closed three-ball
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball

def factor (x : Ball) := Real.sqrt (4*(1-squares x.val))

theorem factor_sq (x : Ball) : factor x ^ 2 = 4*(1-squares x.val) :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (sub_nonneg.mpr x.prop))

def squash (x : Ball) : RoundThree :=
  ⟨(times (factor x) x.val,2*squares x.val - 1),by
    rw [round_iff]
    change squares (times _ _) + _ = _
    rw [squares_times,factor_sq]
    ring⟩

theorem squash_continuous : Continuous squash := by
  apply Continuous.subtype_mk
  unfold times factor squares
  fun_prop

theorem squash_edge (x) : squash x = north ↔ x ∈ Ball.edge := by
  rw [← pole_iff,mem_edge,← boundary]
  change 1 - (2*squares x.val-1) = 0 ↔ _
  constructor <;> intro k <;> linarith

theorem squash_inj {x y} (e : squash x = squash y) (a : squash x ≠ north) : x = y := by
  have b := congrArg Subtype.val e
  have v : 2*squares x.val - 1 = 2*squares y.val - 1 := congrArg Prod.snd b
  have l : factor x = factor y := by unfold factor;rw [show squares x.val = squares y.val by linarith]
  have k : squares x.val < 1 := (off_edge x).mp (mt (squash_edge _).mpr a)
  have h : factor x ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr k))).ne'
  have p : times (factor x) x.val = times (factor y) y.val := congrArg Prod.fst b
  rw [← l] at p
  simp only [times,Prod.mk.injEq] at p
  exact Subtype.ext (Prod.ext (Prod.ext (mul_left_cancel₀ h p.1.1) (mul_left_cancel₀ h p.1.2))
    (mul_left_cancel₀ h p.2))

theorem squash_onto : Function.Surjective squash := by
  intro y
  by_cases a : y = north
  · subst y
    exact ⟨pt 1 (mark (false,false)),(squash_edge _).mpr (level_pt ..)⟩
  have p := (round_iff _).mp y.prop
  have l : y.val.2 < 1 := by
    apply lt_of_le_of_ne _ (fun h => a ((pole_iff _).mp (by rw [h,sub_self])))
    nlinarith [squares_nonneg y.val.1]
  let r := Real.sqrt (2*(1-y.val.2))
  have v : 0 < 2*(1-y.val.2) := by linarith
  have b : r^2 = 2*(1-y.val.2) := Real.sq_sqrt v.le
  have d : r ≠ 0 := (Real.sqrt_pos.mpr v).ne'
  have k : squares (scale y.val.1 r) = (1+y.val.2)/2 := by
    rw [squares_scale,div_eq_iff (pow_ne_zero _ d),b]
    linarith
  let x : Ball := ⟨scale y.val.1 r,by rw [k];linarith⟩
  have h : factor x = r := by
    change Real.sqrt (4*(1-squares (scale y.val.1 r))) = _
    rw [k,show 4*(1-(1+y.val.2)/2) = 2*(1-y.val.2) by ring]
  refine ⟨x,Subtype.ext (Prod.ext ?_ ?_)⟩
  · change times (factor x) (scale y.val.1 r) = _
    rw [h]
    simp [times,scale,mul_div_cancel₀ _ d]
  change 2*squares (scale y.val.1 r)-1 = _
  rw [k]
  ring

theorem south_ne : squash origin ≠ north := mt (squash_edge _).mp origin_inside

theorem south_iff (x : Ball) : squash x = squash origin ↔ x = origin :=
  ⟨fun h => (squash_inj h.symm south_ne).symm,congrArg squash⟩

theorem between_poles : ∃ p : RoundThree, p ≠ north ∧ p ≠ squash origin := by
  let y : RoundThree := ⟨(((1,0),0),0),by rw [round_iff];norm_num [squares]⟩
  have v (t) (w : y = t) : (0 : ℝ) = t.val.2 := congrArg (fun x : RoundThree => x.val.2) w
  exact ⟨y,fun h => zero_ne_one (v _ h),fun h => by
    have := v _ h
    norm_num [squash,origin,squares] at this⟩

end Jones.Arborescent.Pillow.Geometry.Brown
