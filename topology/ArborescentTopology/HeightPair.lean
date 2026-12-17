import ArborescentTopology.GraphHeight

/-!
# A connected knot supported on two ordered height graphs
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison
attribute [local irreducible] Ball.pt hem atHeight

variable {K : Set RoundThree} {n : ℕ}

structure HeightPair (K : Set RoundThree) where
  top : GraphHeight
  bot : GraphHeight
  order : ∀ p, bot.val p ≤ top.val p
  connected : IsConnected K
  positive : ∀ x ∈ K, 0 < raySize x
  faces : ∀ x ∈ K, altitude x = top.val (view x) ∨ altitude x = bot.val (view x)
  meet : ∃ x ∈ K, altitude x = top.val (view x) ∧ altitude x = bot.val (view x)


namespace HeightPair

variable (P : HeightPair K)

def line (t : I) (x : Boundary) :=
  P.top.val (direction x).val - t * (P.top.val (direction x).val - P.bot.val (direction x).val)

theorem line_start (x) : P.line 0 x = P.top.val (direction x).val := by simp [line]

theorem line_end (x) : P.line 1 x = P.bot.val (direction x).val := by simp [line]

theorem line_cont : Continuous (fun z : I × Boundary => P.line z.1 z.2) := by
  have := P.top.cont
  have := P.bot.cont
  have := direction_continuous
  unfold line
  fun_prop

theorem between (t : I) (x) :
    P.bot.val (direction x).val ≤ P.line t x ∧ P.line t x ≤ P.top.val (direction x).val := by
  have b := sub_nonneg.mpr (P.order (direction x).val)
  unfold line
  constructor
  · linarith [mul_le_of_le_one_left b t.prop.2]
  linarith [mul_nonneg t.prop.1 b]

def run (z : I × Boundary) := atHeight z.2 (P.line z.1 z.2)

theorem run_cont : Continuous P.run := by
  exact atHeight_cont.comp (continuous_snd.prodMk P.line_cont)

theorem same {s t : I} {x y : Boundary} (e : P.run (s,x) = P.run (t,y)) :
    x = y ∧ (s = t ∨ ∀ a b, P.run (a,x) = P.run (b,x)) := by
  obtain ⟨rfl,a⟩ := atHeight_eq e
  refine ⟨rfl,?_⟩
  have v := sub_right_inj.mp a
  by_cases b : P.top.val (direction x).val - P.bot.val (direction x).val = 0
  · exact Or.inr fun p q => by simp [run,line,b]
  exact Or.inl (Subtype.ext (mul_right_cancel₀ b v))

theorem ends (x : RoundThree) (h : 0 < raySize x) {p : Boundary}
    (a : (direction p).val = view x) :
    (P.run (0,p) = x ↔ altitude x = P.top.val (view x)) ∧
    (P.run (1,p) = x ↔ altitude x = P.bot.val (view x)) := by
  have e (b) : atHeight p b = x ↔ altitude x = b :=
    ⟨fun k => by rw [← k,altitude_at],fun k => by rw [← k];exact recover h a⟩
  simp only [run,line_start,line_end,e,a,and_self]

def layer : Layer K where
  run := P.run
  cont := P.run_cont
  same := P.same
  clear := by
    intro t x k
    have e := P.ends _ (P.positive _ k) (p := x) (view_at _ _).symm
    rcases P.faces _ k with l|l
    · exact (P.same (e.1.mpr l).symm).2.imp_right Or.inr
    exact .inr (P.same (e.2.mpr l).symm).2
  meets := by
    obtain ⟨x,h,v,w⟩ := P.meet
    obtain ⟨p,a,_⟩ := coordinates (P.positive x h)
    have e := P.ends x (P.positive x h) a
    exact ⟨p,(e.1.mpr v).trans (e.2.mpr w).symm,by rwa [e.1.mpr v]⟩
  connected := P.connected
  covers := by
    intro y k
    obtain ⟨x,a,_⟩ := coordinates (P.positive y k)
    have e := P.ends y (P.positive y k) a
    rcases P.faces _ k with t|t
    · exact ⟨0,x,e.1.mpr t⟩
    exact ⟨1,x,e.2.mpr t⟩

end HeightPair

end Jones.Arborescent.Pillow.Geometry.Screen
