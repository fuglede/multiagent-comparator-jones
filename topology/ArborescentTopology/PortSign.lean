import ArborescentTopology.RestrictCover

/-!
# Resolving the sign of a lift at all points of the boundary torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

def mid := phase (1/2)

theorem mid_free : mid ≠ -mid := by
  intro e
  have t : phase (1/2) = phase (-(1/2)) := e
  obtain ⟨k,h⟩ := phase_iff.mp t
  rcases le_or_gt k 0 with a|a
  · linarith [show (k:ℝ) ≤ 0 by exact_mod_cast a]
  linarith [show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega)]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {f g : Torus → Y}

theorem line_agreement (a : Continuous f) (b : IsEmbedding g)
    (k : ∀ t, f t = g t ∨ f t = g (-t))
    {l : Angle → Torus} (h : Continuous l) (d : ∀ t, l t ≠ -l t)
    {s : Angle} (p : f (l s) = g (l s)) (v : Angle) : f (l v) = g (l v) := by
  let S := {t | f (l t) = g (l t)}
  have w : IsClopen S := by
    refine ⟨isClosed_eq (a.comp h) (b.continuous.comp h),?_⟩
    apply isClosed_compl_iff.mp
    have e : Sᶜ = {t | f (l t) = g (-l t)} := by
      ext t
      constructor
      · exact fun u => (k _).resolve_left u
      intro i j
      exact d t (b.injective (Eq.trans (show f (l t) = g (l t) from j).symm i))
    rw [e]
    exact isClosed_eq (a.comp h) (b.continuous.comp h.neg)
  exact show v ∈ S by rw [w.eq_univ ⟨s,p⟩];trivial

theorem port_agreement (a : Continuous f) (b : IsEmbedding g)
    (k : ∀ t, f t = g t ∨ f t = g (-t)) (p : f (mid,mid) = g (mid,mid)) :
    ∀ t, f t = g t := by
  have l (x : Angle) (h : x ≠ -x) :
      ∀ {s}, f (x,s) = g (x,s) → ∀ t, f (x,t) = g (x,t) :=
    fun {s} => line_agreement a b k (l:=fun y => (x,y))
      (continuous_const.prodMk continuous_id) (fun _ e => h (congrArg Prod.fst e)) (s:=s)
  have r (y : Angle) (h : y ≠ -y) :
      ∀ {s}, f (s,y) = g (s,y) → ∀ t, f (t,y) = g (t,y) :=
    fun {s} => line_agreement a b k (l:=fun x => (x,y))
      (continuous_id.prodMk continuous_const) (fun _ e => h (congrArg Prod.snd e)) (s:=s)
  rintro ⟨x,y⟩
  by_cases u : x = -x
  · by_cases v : y = -y
    · have e : -(x,y) = (x,y) := Prod.ext u.symm v.symm
      simpa only [e,or_self] using k (x,y)
    exact r y v (l mid mid_free p y) x
  exact l x u (r mid mid_free p x) y

end Jones.Arborescent.Pillow.Geometry.Comparison
