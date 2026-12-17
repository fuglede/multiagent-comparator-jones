import ArborescentTopology.GridControl

/-!
# Choosing arbitrarily accurate samples with distinct coordinates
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

variable {ι : Type} {s : Set ι} {r : ℝ} {P Q : ι → Space}

def Apart (x y : Space) := x.1.1 ≠ y.1.1 ∧ x.1.2 ≠ y.1.2 ∧ x.2 ≠ y.2

theorem Apart.flip {x y : Space} (h : Apart x y) : Apart y x :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

def Generic (P : ι → Space) := ∀ ⦃i j⦄, i ≠ j → Apart (P i) (P j)

def Displaced (P Q : ι → Space) := ∀ i j, Apart (P i) (Q j)

theorem Displaced.flip (p : Displaced P Q) : Displaced Q P := fun i j => (p j i).flip

theorem distinct_real (f : ι → ℝ) (p : 0 < r) {A : Set ℝ} (t : A.Finite) (w : s.Finite) :
    ∃ g : ι → ℝ, InjOn g s ∧ ∀ i ∈ s, dist (g i) (f i) < r ∧ g i ∉ A := by
  induction s,w using Set.Finite.induction_on with
  | empty => exact ⟨f,injOn_empty _,by simp⟩
  | @insert a s j w ih =>
    obtain ⟨g,u,v⟩ := ih
    obtain ⟨x,b,c⟩ := (Ioo_infinite (show f a-r < f a+r by linarith)).exists_notMem_finite
      (t.union (w.image g))
    rw [← Real.ball_eq_Ioo] at b
    have d : Set.EqOn (Function.update g a x) g s := by
      intro i k
      exact Function.update_of_ne (show i ≠ a from fun h => j (h ▸ k)) _ _
    refine ⟨Function.update g a x,(injOn_insert j).mpr ?_,?_⟩
    · constructor
      · intro i e l f m
        rw [d e,d f] at m
        exact u e f m
      rw [Function.update_self]
      rintro ⟨i,k,q⟩
      exact c (.inr ⟨i,k,(d k).symm.trans q⟩)
    intro i k
    rcases mem_insert_iff.mp k with rfl|e
    · rw [Function.update_self]
      exact ⟨b,fun h => c (.inl h)⟩
    rw [d e]
    exact v _ e

theorem generic_avoid [Finite ι] (P : ι → Space) (p : 0 < r)
    {A : Set Space} (w : A.Finite) :
    ∃ Q : ι → Space, Generic Q ∧ (∀ i, Q i ∈ Metric.ball (P i) r) ∧
      ∀ i, ∀ y ∈ A, Apart (Q i) y := by
  obtain ⟨x,j,k⟩ := distinct_real (fun i => (P i).1.1) p (w.image (fun z => z.1.1)) finite_univ
  obtain ⟨y,l,m⟩ := distinct_real (fun i => (P i).1.2) p (w.image (fun z => z.1.2)) finite_univ
  obtain ⟨z,u,v⟩ := distinct_real (fun i => (P i).2) p (w.image Prod.snd) finite_univ
  refine ⟨fun i => ((x i,y i),z i),?_,?_,?_⟩
  · intro i a d
    exact ⟨fun e => d (j trivial trivial e),fun e => d (l trivial trivial e),
      fun e => d (u trivial trivial e)⟩
  · intro i
    simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨⟨(k i trivial).1,(m i trivial).1⟩,(v i trivial).1⟩
  intro i a b
  exact ⟨fun e => (k i trivial).2 ⟨a,b,e.symm⟩,fun e => (m i trivial).2 ⟨a,b,e.symm⟩,
    fun e => (v i trivial).2 ⟨a,b,e.symm⟩⟩

def Mix (P Q : ι → Space) (s : Set ι) (i : ι) := if i ∈ s then Q i else P i

theorem mix_generic (p : Generic P) (q : Generic Q) (t : Displaced P Q) (s : Set ι) :
    Generic (Mix P Q s) := by
  intro i j k
  unfold Mix
  split <;> split
  · exact q k
  · exact t.flip _ _
  · exact t _ _
  exact p k

theorem mix_insert (P Q : ι → Space) (s : Set ι) (i : ι) :
    Mix P Q (Insert.insert i s) = Function.update (Mix P Q s) i (Q i) := by
  ext1 j
  by_cases a : j = i
  · subst j
    simp [Mix]
  simp [Mix,a]

theorem fresh [Finite ι] (R P Q : ι → Space) (p : 0 < r) :
    ∃ U : ι → Space, Generic U ∧ (∀ i, U i ∈ Metric.ball (R i) r) ∧
      Displaced P U ∧ Displaced Q U := by
  obtain ⟨U,u,v,w⟩ := generic_avoid R p ((finite_range P).union (finite_range Q))
  exact ⟨U,u,v,fun i j => (w _ _ (.inl ⟨i,rfl⟩)).flip,fun i j => (w _ _ (.inr ⟨i,rfl⟩)).flip⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
