import ArborescentTopology.PairedShrink

/-!
# Collapsing the inner ball of a marked arc into a great circle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball Direct SumBall

theorem meridian_point :
    ∃ p ∈ meridian, p ≠ north ∧ p ≠ squash origin := by
  let y : RoundThree := ⟨(((0,0),1),0),by rw [Three.round_iff];norm_num [squares]⟩
  have v (t) (w : y = t) : (0 : ℝ) = t.val.2 := congrArg (fun x : RoundThree => x.val.2) w
  exact ⟨y,rfl,fun h => zero_ne_one (v _ h),fun h => by
    have := v _ h
    norm_num [squash,origin,squares] at this⟩

theorem squash_line (x : Ball) (b : x ∉ Ball.edge) : squash x ∈ meridian ↔ x.val ∈ line := by
  have h : factor x ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr ((off_edge x).mp b)))).ne'
  change factor x • x.val.1 = (0 : Plane) ↔ x.val.1 = 0
  rw [smul_eq_zero,or_iff_right h]

theorem squash_rays (x : Ball) (b : coneMap polarMark x ∉ Ball.edge) :
    squash (coneMap polarMark x) ∈ meridian ↔ x ∈ rays := by
  rw [squash_line _ b,← polar_axis]
  exact (ball_axis _).symm

variable {c : I} (a : c < 1)

def polarCore := coneMap polarMark ∘ crush a

theorem core_zero (x : Ball) : polarCore a x = origin ↔ x ∈ inner c := by
  obtain ⟨⟨t,p⟩,rfl⟩ := pt_onto x
  change _ ↔ level (pt t p) ≤ c
  rw [polarCore,Function.comp_apply,crush_pt,coneMap_pt,level_pt,← origin_pt (polarMark p),
    pt_eq,ramp_eq]
  simp

theorem core_edge (x : Ball) : polarCore a x ∈ Ball.edge ↔ x ∈ Ball.edge := by
  obtain ⟨⟨t,p⟩,rfl⟩ := pt_onto x
  change level (polarCore a (pt t p)) = 1 ↔ level (pt t p) = 1
  rw [polarCore,Function.comp_apply,crush_pt,coneMap_pt,level_pt,level_pt]
  exact ⟨fun h => ramp_inj a (h.trans (ramp_one a).symm) (by rw [h];exact one_ne_zero),
    fun e => e.symm ▸ ramp_one a⟩

theorem polar_map : CoreMap (polarCore a) := by
  refine ⟨(coneMap polarMark).continuous.comp (relevel_continuous (ramp_continuous a) (ramp_zero a)),
    (coneMap polarMark).surjective.comp
      (relevel_onto (ramp_continuous a) (ramp_zero a) (ramp_one a)),?_⟩
  intro x y g m
  have h : origin ∈ inner c := by
    change level origin ≤ c
    rw [← origin_pt (mark (false,false)),level_pt]
    exact c.prop.1
  exact crush_unique a h x y ((coneMap polarMark).injective g)
    (mt ((crush_core a h x).mp) (mt (core_zero a x).mpr m))

theorem polar_pair {A : Set Ball}
    (k : ∀ t : I, c < t → ∀ p, pt t p ∈ A ↔ p ∈ poles)
    (x : Ball) (e : polarCore a x ∉ Ball.edge) (n : polarCore a x ≠ origin) :
    squash (polarCore a x) ∈ meridian ↔ x ∈ A := by
  have j := mt (core_zero a x).mpr n
  rw [polarCore,Function.comp_apply,squash_rays _ e]
  obtain ⟨⟨t,p⟩,rfl⟩ := pt_onto x
  change ¬ level (pt t p) ≤ c at j
  rw [level_pt] at j
  rw [crush_pt,rays_pt (mt (ramp_eq a t).mp j),k _ (lt_of_not_ge j)]

end Jones.Arborescent.Pillow.Geometry.Brown
