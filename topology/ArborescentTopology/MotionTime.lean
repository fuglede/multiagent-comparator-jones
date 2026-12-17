import ArborescentTopology.NestedArcs

/-!
# Time control and propagation along a path of links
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

variable {G H J : Source → X} {r a b ε : ℝ} {F : I → Source → X}

theorem Close.join (p : Close G H a) (q : Close H J b) : Close G J (a+b) :=
  fun z => (dist_triangle _ _ _).trans_lt (add_lt_add (p z) (q z))

theorem close_self (F : Source → X) (p : 0 < ε) : Close F F ε :=
  fun _ => by rwa [dist_self]

theorem Embedded.time (h : Embedded F) (p : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ t u : I, dist t u ≤ r → Close (F t) (F u) ε := by
  let U := {w : (I × I × Source) × ℝ |
    w.2 < dist w.1.1 w.1.2.1 ∨ dist (F w.1.1 w.1.2.2) (F w.1.2.1 w.1.2.2) < ε}
  have j : IsOpen U :=
    (isOpen_lt continuous_snd (continuous_fst.fst.dist continuous_fst.snd.fst)).union
      (isOpen_lt ((h.1.comp (continuous_fst.fst.prodMk continuous_fst.snd.snd)).dist
        (h.1.comp continuous_fst.snd)) continuous_const)
  obtain ⟨r,k,l⟩ := tube j (by
    rintro ⟨t,u,z⟩
    by_cases v : t = u
    · subst u
      exact .inr ((dist_self _).trans_lt p)
    exact .inl (dist_pos.mpr v))
  exact ⟨r,k,fun t u a z => (l (t,u,z) r ⟨by linarith,le_rfl⟩).resolve_left (not_lt.mpr a)⟩

def Stages (F : I → Source → X) (r ε : ℝ) :=
  {G : Source → X | ∃ t : I, ∀ z, ∃ u : I, dist t u ≤ r ∧ dist (F u z) (G z) < ε}

theorem Embedded.stages (h : Embedded F) (p : 0 < r) (q : 0 < a) (n) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ Nested (Stages F δ ε) n r a := by
  obtain ⟨b,t,v⟩ := h.nested p q n
  obtain ⟨δ,o,u⟩ := h.time (show 0 < b/2 by linarith)
  refine ⟨δ,b/2,o,by linarith,v.mono ?_⟩
  rintro G ⟨s,j⟩
  refine ⟨s,fun z => ?_⟩
  obtain ⟨y,d,f⟩ := j z
  exact (dist_triangle _ _ _).trans_lt (by linarith [u s y d z])

open Bracket.Model

theorem transport {n} (D : I → PairData) (p : 0 < r)
    (w : ∀ t u, dist t u ≤ r → Connects n (D t) (D u)) :
    Connects n (D 0) (D 1) := by
  refine isPreconnected_univ.induction₂ (fun t u => Connects n (D t) (D u)) ?_
    (fun _ _ _ _ _ _ a b => Compare.trans a b)
    (fun _ _ _ _ a => Compare.symm a) (mem_univ _) (mem_univ _)
  intro t _
  rw [nhdsWithin_univ]
  exact Metric.eventually_nhds_iff.mpr ⟨r,p,fun u d => w _ _ ((dist_comm _ _).trans_le d.le)⟩

def track (H : Isotopy X) (G : Source → X) (t : I) := H.atTime t ∘ G

theorem track_embedded {H : Isotopy X} (v : Continuous G) (p : Function.Injective G) :
    Embedded (track H G) :=
  ⟨H.forward.comp (continuous_fst.prodMk (v.comp continuous_snd)),
    fun t => (H.atTime t).injective.comp p⟩

theorem ambient_track {K L : Set X} (h : Ambient K L) (v : Continuous G)
    (p : Function.Injective G) (g : range G = K) :
    ∃ F : I → Source → X, Embedded F ∧ F 0 = G ∧ range (F 1) = L := by
  obtain ⟨H,i,j⟩ := h
  subst K
  exact ⟨track H G, track_embedded v p, funext (fun z => i _), by
    rw [track,range_comp,j]⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
