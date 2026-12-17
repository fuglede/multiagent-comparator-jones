import ArborescentTopology.MarkMesh

/-!
# Isolating the two visits of every marked crossing in unique sampling intervals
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

variable {N : ℕ} {P : Index N → Space} {i j : Index N}

variable {D : Plan α} {e : α ≃ Cross P univ}

variable [NeZero N] {x : α}

theorem pointOnStep (t : OnStep (sampleAt s i) a (width N)) :
    ∃ u : I, 0 < (u:ℝ) ∧ (u:ℝ) < 1 ∧ piece i u = shift a (-s) := by
  obtain ⟨v,l,rfl⟩ := t
  have b := width_pos N
  refine ⟨⟨_,div_mem l.1.le b.le l.2.le⟩,div_pos l.1 b,(div_lt_one b).mpr l.2,?_⟩
  change shift (loc i) (v / width N * width N) = _
  rw [div_mul_cancel₀ _ b.ne',sampleAt,shift_twice,shift_twice,← add_assoc,add_comm s v,add_neg_cancel_right]

theorem step_unique (a₁ : OnStep (sampleAt s i) a (width N))
    (a₂ : OnStep (sampleAt s j) a (width N)) : i = j := by
  obtain ⟨u,b,_,l⟩ := pointOnStep a₁
  obtain ⟨v,c,_,m⟩ := pointOnStep a₂
  rcases piece_inj (l.trans m.symm) with t|⟨_,rfl,_⟩|⟨_,rfl,_⟩
  · exact t.1
  · exact False.elim (lt_irrefl _ b)
  exact False.elim (lt_irrefl _ c)

def Captures (D : Plan α) (s : ℝ) (x : α) (i j : Index N) :=
  OnStep (sampleAt s i) (D.atMark (x,false)) (width N) ∧
  OnStep (sampleAt s (pred j)) (D.atMark (x,true)) (width N)

theorem Misses.captures (w : Misses D.atMark N s) (x) : ∃ i j : Index N, Captures D s x i j := by
  obtain ⟨i,a⟩ := w.covers (x,false)
  obtain ⟨j,b⟩ := w.covers (x,true)
  exact ⟨i,succ j,a,by rwa [pred_succ]⟩

theorem Captures.unique {k l} (t : Captures D s x i j) (u : Captures D s x k l) :
    i = k ∧ j = l := by
  have g := congrArg succ (step_unique t.2 u.2)
  rw [succ_pred,succ_pred] at g
  exact ⟨step_unique t.1 u.1,g⟩

theorem Captures.visitAt (t : Captures D s x i j) (w : Hit P i j)
    (u : s ∈ Ioo (0:ℝ) (width N)) (b) :
    visit ((⟨(i,j),trivial,trivial,w⟩ : Cross P univ),b) ∈
      arc (D.atMark (x,b)) (2*width N) := by
  let y := ((⟨(i,j),trivial,trivial,w⟩ : Cross P univ),b)
  have l : OnStep (sampleAt s (arcIndex y)) (D.atMark (x,b)) (width N) := by
    cases b
    · exact t.1
    exact t.2
  obtain ⟨d,r,e⟩ := l
  let a := (moment y:ℝ)*width N
  have g := mul_pos (moment_pos y).1 (width_pos N)
  have m := mul_lt_mul_of_pos_right (moment_pos y).2 (width_pos N)
  refine ⟨a-(s+d),by unfold a;constructor <;> linarith [u.1,u.2,r.1,r.2],?_⟩
  change shift (D.atMark (x,b)) _ = visit y
  rw [← e,sampleAt,shift_twice,shift_twice,← add_assoc,add_sub_cancel]
  exact (visit_piece y).symm

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
