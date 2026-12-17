import ArborescentTopology.GridTied

/-!
# Propagation between two ordered positions or from an end of a line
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

variable {N : ℕ} {P Q : Index N → Space} {i j : Index N} {t u : I} {d : ℝ}

open Screen.Bracket Screen.Bracket.Model

variable {S : Set Bool} {b : Bool}

open Screen.Bracket.Model.Strip

variable {ι : Type} {k l : Index N} {o : Cell N → Bool} {z : Bool}

variable {A B R : List (Index N)}

variable {s : Bool} {v : 1 < N} {f t : Index N → Prop}

variable {α : Type} {L : List α} {x y : α} {q : α → ℝ} {a b : ι}
    {g : ι → Prop} {e : α → Bool → ι}

theorem from_edge (u : L.Pairwise fun i j => q i < q j)
    (h : Tied (Strip.thread e b a L) g) (p : g a) (m : y ∈ L)
    (f : ∀ i ∈ L, q i < q y → g (e i false) → g (e i true)) : g (e y false) := by
  induction L generalizing a with
  | nil => exact (List.not_mem_nil m).elim
  | cons i L ih =>
    rw [Strip.thread,Tied.append,Tied.one] at h
    obtain ⟨r,t⟩ := h
    have d := r.mp p
    rcases List.mem_cons.mp m with rfl|m
    · exact d
    obtain ⟨w,z⟩ := List.pairwise_cons.mp u
    exact ih z t (f _ (.head _) (w _ m) d) m fun _ n => f _ (.tail _ n)

theorem from_inner (u : L.Pairwise fun i j => q i < q j)
    (h : Tied (Strip.thread e b a L) g) (l : x ∈ L) (m : y ∈ L) (r : q x < q y)
    (p : g (e x true)) (f : ∀ i, q x < q i → q i < q y → g (e i false) → g (e i true)) :
    g (e y false) := by
  induction L generalizing a with
  | nil => exact (List.not_mem_nil m).elim
  | cons i L ih =>
    rw [Strip.thread,Tied.append] at h
    obtain ⟨w,z⟩ := List.pairwise_cons.mp u
    rcases List.mem_cons.mp l with rfl|ll
    · have t := (List.mem_cons.mp m).resolve_left (fun e => r.ne (by rw [e]))
      exact from_edge z h.2 p t fun _ n => f _ (w _ n)
    rcases List.mem_cons.mp m with rfl|m
    · exact (r.not_gt (w _ ll)).elim
    exact ih z h.2 ll m

theorem from_end (u : L.Pairwise fun i j => q i < q j)
    (h : Tied (Strip.thread e b a L) g) (p : g b) (m : y ∈ L)
    (f : ∀ i ∈ L, q y < q i → g (e i true) → g (e i false)) : g (e y true) := by
  have t : L.reverse.Pairwise fun i j => -q i < -q j := by
    simpa only [List.pairwise_reverse,neg_lt_neg_iff] using u
  refine from_edge t ((thread_reverse ..).mpr h) p (List.mem_reverse.mpr m) ?_
  exact fun _ c w => f _ (List.mem_reverse.mp c) (neg_lt_neg_iff.mp w)

theorem agreement {κ : Type} {M : List (Gate ι)} {g h : ι → κ} (a : Tied M g) (b : Tied M h) :
    Tied M (fun x => g x = h x) := by
  intro i j w
  dsimp only
  rw [a i j w,b i j w]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
