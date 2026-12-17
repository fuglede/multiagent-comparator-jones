import ArborescentTopology.GridRowSlide

/-!
# Sorted lists of coordinates and successive horizontal cuts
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

structure Sorted (P : Index N → Space) (s : Axis) (R : List (Index N)) : Prop where
  all : ∀ i, i ∈ R
  order : R.Pairwise fun i j => s.get (P i) < s.get (P j)

variable {s : Axis} {R : List (Index N)}

theorem Sorted.unique (a : Sorted P s R) : R.Nodup :=
  a.order.imp (fun h e => h.ne (by rw [e]))

theorem Generic.sorted [NeZero N] (p : Generic P) (s : Axis) :
    ∃ R, Sorted P s R := by
  let : LinearOrder (Index N) := LinearOrder.lift' (s.get ∘ P) (axis_generic.mp p s)
  refine ⟨Finset.univ.sort,fun _ => by simp,?_⟩
  exact (Finset.sortedLT_sort (Finset.univ : Finset (Index N))).pairwise

theorem Sorted.sameY (a : Sorted P .y R) (h : Columns P Q i j) : Sorted Q .y R := by
  refine ⟨a.all,a.order.imp ?_⟩
  intro k l
  simp only [Axis.get,h.y,imp_self]

def TailCut (f : Index N → Bool) (R : List (Index N)) :=
  ∀ k, f k = false ↔ k ∈ R

theorem head_cuts {f : Index N → Bool} (p : Generic P)
    (a : (k :: R).Pairwise fun x y => (P x).1.2 < (P y).1.2)
    (t : TailCut f (k :: R)) (u : ∀ x y, (P x).1.2 < (P y).1.2 → f y → f x) :
    f = yBefore P k ∧ TailCut (yThrough P k) R := by
  have g := (List.pairwise_cons.mp a).1
  have b := (t k).mpr (.head _)
  have w (l) (q : l ≠ k) : l ∈ R ↔ (P k).1.2 < (P l).1.2 := by
    refine ⟨g l,fun r => ?_⟩
    have d : f l = false := Bool.eq_false_iff.mpr (fun z => Bool.noConfusion (b.symm.trans (u k l r z)))
    exact (List.mem_cons.mp ((t l).mp d)).resolve_left q
  constructor
  · funext l
    by_cases q : l = k
    · simp [q,b,yBefore]
    have v := (p q).2.1
    rcases v.lt_or_gt with e|e
    · have h : f l ≠ false := mt (t l).mp (by simp [q,w l q,e.not_gt])
      simp [yBefore,e,Bool.eq_true_of_not_eq_false h]
    simp [yBefore,e.not_gt,(t l).mpr (.tail _ ((w l q).mpr e))]
  intro l
  by_cases q : l = k
  · have m : k ∉ R := fun t => (g k t).false
    simp [yThrough,q,m]
  simp [yThrough,w l q]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
