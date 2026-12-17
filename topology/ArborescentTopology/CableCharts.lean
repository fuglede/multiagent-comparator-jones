import ArborescentTopology.CableLines

/-!
# Linear crossing tests imply the straight chart conditions
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

variable {D : Plan ι} {i : ι} {e n o : Bool}

theorem LinearCross.straight (p : Continuous G)
    (q : LinearCross G (D.atMark (i,false)) (D.atMark (i,true)) (D.east i) (D.north i) (D.over i)) :
    ∃ r : ℝ, 0 < r ∧ Straight G D i r := by
  obtain ⟨x,y,u,v,c,h,f,g,w,t⟩ := q
  have a : (G (D.atMark (i,false))).1 = (x,y) := by simpa [shift_zero] using f.self_of_nhds
  have d : (G (D.atMark (i,true))).1 = (x,y) := by simpa [shift_zero] using g.self_of_nhds
  have k := (local_levels p w t).and
    ((continuous_fst.continuousAt.eventually f).and (continuous_snd.continuousAt.eventually g))
  obtain ⟨r,l,j⟩ := Metric.eventually_nhds_iff.mp k
  have b (z : ℝ) (hz : z ∈ Ioo (-r) r) : dist z (0:ℝ) < r := by
    simpa [Real.dist_eq,abs_lt] using hz
  have m (z : ℝ) (hz : z ∈ Ioo (-r) r) :=
    j (y:=(z,z)) (by rw [Prod.dist_eq];exact max_lt (b z hz) (b z hz))
  refine ⟨r,l,travel_linear c (fun z hz => congrArg Prod.fst (m z hz).2.1),
    travel_linear h (fun z hz => congrArg Prod.snd (m z hz).2.2),?_,?_,?_⟩
  · intro z hz
    rw [d]
    have l := congrArg Prod.snd (m z hz).2.1
    exact l
  · intro z hz
    rw [a]
    have l := congrArg Prod.fst (m z hz).2.2
    exact l
  intro z hz y hy
  exact (j (y:=(z,y)) (by rw [Prod.dist_eq];exact max_lt (b z hz) (b y hy))).1

theorem Drawn.of_linear (p : Continuous G) (l : LocalOrder G)
    (q : ∀ i, LinearCross G (D.atMark (i,false)) (D.atMark (i,true))
      (D.east i) (D.north i) (D.over i))
    (h : ∀ x y, (G x).1 = (G y).1 → x = y ∨
      ∃ k, (x = D.atMark (k,false) ∧ y = D.atMark (k,true)) ∨
        (x = D.atMark (k,true) ∧ y = D.atMark (k,false))) : Drawn G D :=
  ⟨p,l,fun i => (q i).straight p,h⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
