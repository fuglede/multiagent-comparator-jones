import ArborescentTopology.CrossingBox

/-!
# The upper and lower visible halves of a middle box
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Holonomy
open Periods (pull Cochain Route)

variable {K : Set RoundThree} {n : ℕ}

namespace Vertical

variable {G : Type} [Group G] {c : Cochain RoundThree G}
variable {P : Projection K n}

open Winding LocalCrossing Patch
variable {x y : K} {F : Frame P x y} {r t d : ℝ} {a b : Bool}

variable {z : Space}

theorem Middle.top (h : Middle F z) :
    boxMap F z ∈ visible K true ↔ z.1.2 ≠ 0 := by
  rw [boxMap,clear_top P]
  constructor
  · intro j u
    obtain ⟨s,w⟩ := real_coord h.first
    have d : z.1 = LocalCrossing.axis false s := Prod.ext w.symm u
    have t := h.levels false s d
    have k := j _ ((F.draw false s).trans (congrArg F.put d.symm))
    simp [sign] at t
    exact lt_asymm k t
  intro u m q
  obtain ⟨(_|_),s,rfl,d⟩ := (h.valid.2.2 m).mp q
  · exact (u (congrArg Prod.snd d)).elim
  simpa [sign] using h.levels true s d

theorem Middle.bot (h : Middle F z) :
    boxMap F z ∈ visible K false ↔ z.1.1 ≠ 0 := by
  rw [boxMap,clear_bot P]
  constructor
  · intro j u
    obtain ⟨s,w⟩ := real_coord h.second
    have d : z.1 = LocalCrossing.axis true s := Prod.ext u w.symm
    have t := h.levels true s d
    have k := j _ ((F.draw true s).trans (congrArg F.put d.symm))
    simp [sign] at t
    exact lt_asymm k t
  intro u m q
  obtain ⟨(_|_),s,rfl,d⟩ := (h.valid.2.2 m).mp q
  · simpa [sign] using h.levels false s d
  exact (u (congrArg Prod.fst d)).elim

def box (d t : ℝ) : Set Space :=
  (Set.Ioo (-d) d ×ˢ Set.Ioo (-d) d) ×ˢ Set.Ioo (t-d) (t+d)

theorem box_near (a : 0 < d) (t : ℝ) : box d t ∈ 𝓝 ((0,t) : Space) :=
  prod_mem_nhds (prod_mem_nhds (Ioo_mem_nhds (neg_neg_of_pos a) a)
    (Ioo_mem_nhds (neg_neg_of_pos a) a)) (Ioo_mem_nhds (by linarith) (by linarith))

theorem box_inside {U : Set Space} (h : U ∈ 𝓝 ((0,t) : Space)) (k : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ d < r ∧ box d t ⊆ U := by
  obtain ⟨s,l,u⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨d,a,v⟩ := exists_between (lt_min k l)
  refine ⟨d,a,(lt_min_iff.mp v).1,fun z b => u (Metric.mem_ball.mpr ?_)⟩
  have q : |z.2 - t| < d := abs_lt.mpr ⟨by linarith [b.2.1],by linarith [b.2.2]⟩
  have p := max_lt (max_lt (abs_lt.mpr b.1.1) (abs_lt.mpr b.1.2)) q
  rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
  exact (show max (max |z.1.1-0| |z.1.2-0|) |z.2-t| < d by simpa using p).trans
    (lt_min_iff.mp v).2

end Vertical

end Jones.Arborescent.Pillow.Geometry.Screen
