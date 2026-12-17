import ArborescentTopology.ClaspTransport

/-!
# Uniform neighborhoods along a continuous family of two embedded circles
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

abbrev Source := Bool × Angle

def shift (z : Source) (s : ℝ) : Source := (z.1,z.2+phase s)

def arc (z : Source) (s : ℝ) := shift z '' Icc (-s) s

def inside (z : Source) (s : ℝ) := shift z '' Ioo (-s) s

def Embedded (F : T → Source → X) := Continuous (Function.uncurry F) ∧ ∀ t, Function.Injective (F t)

def Close (F G : Source → X) (r : ℝ) := ∀ z, dist (F z) (G z) < r

variable {F : T → Source → X} {G : Source → X} {z y : Source} {r s : ℝ}

theorem shift_zero (z) : shift z 0 = z := by simp [shift,phase]

theorem shift_continuous : Continuous (Function.uncurry shift) :=
  continuous_fst.fst.prodMk (continuous_fst.snd.add (phase_quotient.continuous.comp continuous_snd))

theorem inside_iff :
    y ∈ inside z s ↔ z.1 = y.1 ∧ y.2-z.2 ∈ phase '' Ioo (-s) s := by
  constructor
  · rintro ⟨t,a,rfl⟩
    exact ⟨rfl,t,a,by simp [shift]⟩
  rintro ⟨a,t,h,q⟩
  exact ⟨t,h,Prod.ext a (by simp [shift,q])⟩

theorem interior_arc : IsOpen {v : Source × Source | v.2 ∈ inside v.1 s} := by
  simp only [inside_iff,ofPred_and]
  exact ((isOpen_discrete {p : Bool × Bool | p.1 = p.2}).preimage
    (continuous_fst.fst.prodMk continuous_snd.fst)).inter
    ((phase_quotient.isOpenMap _ isOpen_Ioo).preimage (continuous_snd.snd.sub continuous_fst.snd))

theorem tube {U : Set (Y × ℝ)} (h : IsOpen U) (t : ∀ y, (y,0) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, ∀ s ∈ Icc (-r) r, (y,s) ∈ U := by
  obtain ⟨V,W,_,k,l,m,p⟩ := generalized_tube_lemma isCompact_univ (isCompact_singleton (x := (0:ℝ)))
    h (by rintro ⟨y,z⟩ ⟨_,u⟩;rw [show z = 0 from u];exact t y)
  obtain ⟨r,b,c⟩ := Metric.mem_nhds_iff.mp (k.mem_nhds (m (mem_singleton _)))
  refine ⟨r/2,by linarith,fun y z a => p ⟨l trivial,c ?_⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
  exact ⟨by linarith [a.1],by linarith [a.2]⟩

theorem Embedded.forward (h : Embedded F) (p : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ ∀ t z, ∀ y ∈ arc z s, dist (F t z) (F t y) < r := by
  let U := {w : (T × Source) × ℝ | dist (F w.1.1 w.1.2) (F w.1.1 (shift w.1.2 w.2)) < r}
  have j : IsOpen U :=
    isOpen_lt ((h.1.comp continuous_fst).dist (h.1.comp (continuous_fst.fst.prodMk
      (shift_continuous.comp (continuous_fst.snd.prodMk continuous_snd))))) continuous_const
  obtain ⟨s,a,b⟩ := tube j (by
    intro w
    change dist (F w.1 w.2) (F w.1 (shift w.2 0)) < r
    rwa [shift_zero,dist_self])
  refine ⟨s,a,?_⟩
  rintro t z y ⟨v,q,rfl⟩
  exact b (t,z) v q

theorem Embedded.backward (h : Embedded F) (p : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ ∀ t z y, dist (F t z) (F t y) ≤ r → y ∈ inside z s := by
  let U := {w : (T × Source × Source) × ℝ |
    w.2 < dist (F w.1.1 w.1.2.1) (F w.1.1 w.1.2.2) ∨ w.1.2.2 ∈ inside w.1.2.1 s}
  have j : IsOpen U :=
    (isOpen_lt continuous_snd ((h.1.comp (continuous_fst.fst.prodMk continuous_fst.snd.fst)).dist
      (h.1.comp (continuous_fst.fst.prodMk continuous_fst.snd.snd)))).union
        (interior_arc.preimage continuous_fst.snd)
  obtain ⟨r,k,l⟩ := tube j (by
    rintro ⟨t,x,y⟩
    by_cases v : x = y
    · subst y
      exact .inr ⟨0,⟨by linarith,p⟩,shift_zero x⟩
    exact .inl (dist_pos.mpr ((h.2 t).ne v)))
  exact ⟨r,k,fun t z y a => (l (t,z,y) r ⟨by linarith,le_rfl⟩).resolve_left (not_lt.mpr a)⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
