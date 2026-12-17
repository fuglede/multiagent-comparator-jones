import ArborescentTopology.OrbitHeight

/-!
# Replacing the rotating configuration by two successive positive crossings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

theorem spin_priority : Priority place spin := by
  intro t i j v e
  have a := t.prop.1
  have b := t.prop.2
  cases i <;> cases j <;> try exact (v rfl).elim
  all_goals
    simp only [low_point,mid_point,high_point,place,Ordered,abs_eq_max_neg,max_def] at e ⊢
    grind

theorem spin_start : SameOrder (spin 0) rest := by
  rintro (_|_|_) (_|_|_) <;>
    norm_num [Ordered,low_point,mid_point,high_point,rest,place]

theorem spin_guided : Guided spin (twice true) := by
  apply guided place_inj spin_moving (twice_moving _) spin_priority (twice_priority _)
  · rw [twice_start]
    exact spin_start
  rw [spin_step,twice_end]
  exact fun _ _ n => spin_start _ _ ((shift true).injective.ne n)

def timed (f : I → ℝ) (t : I) := orbit (f t)

theorem retime {f g : I → ℝ} (a : Continuous f) (b : Continuous g)
    (u : f 0 = g 0) (v : f 1 = g 1) :
    Carries false (pattern (timed f)) (pattern (timed g)) := by
  let H (s t : I) := orbit (mix s (f t) (g t))
  have p : H 0 = timed f := by funext t;simp [H,timed,mix]
  have q : H 1 = timed g := by funext t;simp [H,timed,mix]
  rw [← p,← q]
  apply deformation H
  · intro i
    exact (orbit_cont i).comp (show Continuous fun z : I × I =>
      mix z.1 (f z.2) (g z.2) by unfold mix;fun_prop)
  · exact fun _ _ => orbit_inj _
  intro s w
  have e (x : ℝ) (t : I) : mix t x x = x := by unfold mix;ring
  exact ⟨fun _ t k => by rcases k with rfl|rfl <;> simp only [H,u,v,e],by simp⟩

end Jones.Arborescent.Pillow.Geometry.Weave
