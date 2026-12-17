import ArborescentTopology.TrailAnchor

/-!
# Regularize the full gap between two successive anchors
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

open Bend Flatten

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {o : Fin n → Bool}

variable {q : Angle}

open Sampling Sampling.Cabling Sampling.Cabling.Collar

def Sweep (F : Angle → Space) (m : Visit n → Angle) (o : Fin n → Bool)
    (q : Angle) (a b : ℝ) :=
  ∃ G, Advance F G m o q ∧ ∀ t ∈ Icc a b, Active G (phase t)

theorem gap (p : Based F m o q) (j : phase a ∈ anchors m q) (k : phase b ∈ anchors m q)
    (r : a < b) (y : b ≤ a+2) (s : ∀ t ∈ Ioo a b, phase t ∉ anchors m q) :
    Sweep F m o q a b := by
  obtain ⟨v,u,g⟩ := direction p j
  obtain ⟨w,l,h⟩ := direction p k
  have t : ∀ᶠ d in 𝓝[>] (0:ℝ), d < (b-a)/2 :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by linarith))
  obtain ⟨d,f,e,x,z⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (t.and ((collar u).and (collar l)))).exists
  have c : Icc (a+d) (b-d) ⊆ Ioo a b := Icc_subset_Ioo (by linarith) (by linarith)
  have m' : Edge F m o (a+d) (b-d) v w :=
    ⟨p.toMarked,by linarith,by linarith,
      fun t i q' => s _ (c i) (mem_insert_of_mem q q'),
      x _ (abs_le.mpr ⟨by linarith,by linarith⟩),
      z _ (abs_le.mpr ⟨by linarith,by linarith⟩),g,h⟩
  obtain ⟨G,Q,A,H,R⟩ := m'.regular
  have b' : Based G m o q := by
    refine stay p Q (fun a l => R _ ?_)
    rintro ⟨_,i,rfl⟩
    exact s _ (c i) l
  have a' : ∀ z, Active F z → Active G z := by
    intro z u
    by_cases q : z ∈ phase '' Icc (a+d) (b-d)
    · exact H _ q
    exact u.transfer (R _ q)
  refine ⟨G,⟨b',A,a'⟩,fun i t => ?_⟩
  rcases le_or_gt i (a+d) with v|v
  · exact a' _ (linear_active (x i (abs_le.mpr ⟨by linarith [t.1],by linarith⟩)) g)
  rcases le_or_gt i (b-d) with w|w
  · exact H _ ⟨i,⟨v.le,w⟩,rfl⟩
  exact a' _ (linear_active (z i (abs_le.mpr ⟨by linarith,by linarith [t.2]⟩)) h)

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
