import ArborescentTopology.HeightPair

/-!
# Filling the two regions outside the height graphs by closed balls
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison
attribute [local irreducible] Ball.pt hem atHeight

variable {K : Set RoundThree} {n : ℕ}

namespace HeightPair

variable (P : HeightPair K)

theorem ordered (x : RoundThree) : P.top.level x ≤ P.bot.level x :=
  sub_le_sub_left (mul_le_mul_of_nonneg_left (P.order _) (gauge_nonneg _)) _

theorem limits (x : RoundThree) (e : x ∈ Set.range P.run) :
    P.top.level x ≤ 0 ∧ 0 ≤ P.bot.level x := by
  obtain ⟨⟨t,p⟩,rfl⟩ := e
  have v := P.between t p
  simp only [run,GraphHeight.level_at]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos (positive_at _ _).le (sub_nonpos.mpr v.2),
    mul_nonneg (positive_at _ _).le (sub_nonneg.mpr v.1)⟩

theorem inside (x : RoundThree) (u : P.top.level x ≤ 0) (v : 0 ≤ P.bot.level x) :
    x ∈ Set.range P.run := by
  have a : 0 < raySize x := by
    refine (gauge_nonneg _).lt_of_ne ?_
    intro z
    have d := gauge_zero (p := dropHeight x.val) z.symm
    rw [GraphHeight.level,raySize,← z,zero_mul,sub_zero] at u v
    have f := congrArg Prod.fst d
    have g := congrArg Prod.snd d
    exact Measure.nonzero x (Prod.ext (Prod.ext f (le_antisymm u v)) g)
  obtain ⟨p,h,t⟩ := coordinates a
  have b : altitude x ∈ Set.Icc (P.line 1 p) (P.line 0 p) := by
    rw [line_start,line_end,h,Set.mem_Icc,altitude,le_div_iff₀ a,div_le_iff₀ a,
      mul_comm _ (raySize x),mul_comm (P.top.val _) (raySize x)]
    exact ⟨sub_nonneg.mp v,sub_nonpos.mp u⟩
  obtain ⟨s,e⟩ := intermediate_value_univ (1:I) 0
    (f := fun s => P.line s p) (P.line_cont.comp (continuous_id.prodMk continuous_const)) b
  exact ⟨(s,p),(congrArg (atHeight p) e).trans t⟩

def cap (i : Bool) := if i then P.bot.cap true else P.top.cap false

def caps : P.layer.Caps where
  cap := P.cap
  embed i := by
    cases i
    · exact P.top.embed false
    exact P.bot.embed true
  wall i p := by
    cases i
    · change P.top.cap false (pt 1 p) = P.run (0,p)
      rw [GraphHeight.wall,run,line_start]
    change P.bot.cap true (pt 1 p) = P.run (1,p)
    rw [GraphHeight.wall,run,line_end]
  inside i x e := by
    cases i
    · exact P.top.edge false x (le_antisymm (P.limits _ e).1
        ((P.top.upper _).mp (Set.mem_range_self x)))
    exact P.bot.edge true x (le_antisymm ((P.bot.lower _).mp (Set.mem_range_self x))
      (P.limits _ e).2)
  meet x y d := by
    have a : 0 ≤ P.top.level (P.cap false x) := (P.top.upper _).mp (Set.mem_range_self x)
    have b : P.bot.level (P.cap false x) ≤ 0 := (P.bot.lower _).mp ⟨y,d.symm⟩
    exact P.inside _ ((P.ordered _).trans b) (a.trans (P.ordered _))
  fill x := by
    rcases le_total 0 (P.top.level x) with a|a
    · exact .inl ((P.top.upper x).mpr a)
    rcases le_total (P.bot.level x) 0 with b|b
    · exact .inr (.inr ((P.bot.lower x).mpr b))
    exact .inr (.inl (P.inside x a b))

theorem cap_iff (x : RoundThree) (k : x ∈ K) :
    x ∈ Set.range (P.caps.cap false) ↔ altitude x = P.top.val (view x) := by
  change x ∈ Set.range (P.top.cap false) ↔ _
  rw [P.top.upper,GraphHeight.level,sub_nonneg,mul_comm,← le_div_iff₀ (P.positive x k)]
  refine ⟨fun h => le_antisymm ?_ h,fun d => d.ge⟩
  rcases P.faces x k with a|a
  · exact a.le
  exact a.le.trans (P.order _)

end HeightPair

end Jones.Arborescent.Pillow.Geometry.Screen
