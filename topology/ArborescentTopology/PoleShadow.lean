import ArborescentTopology.PolePath

/-!
# A locally monotone planar shadow has dense complement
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

open Brown

variable {x y p : RoundThree} {D : Plan α}

def shadow (G : Source → Space) (U : Set Source) := (Prod.fst ∘ G) '' U

theorem vertical_free {K : Set Plane} (t : InjOn Prod.fst K ∨ InjOn Prod.snd K) :
    Dense Kᶜ := by
  rw [Metric.dense_iff]
  intro y r p
  by_cases a : y ∈ K
  · rcases t with g|g
    · refine ⟨(y.1,y.2+r/2),?_,?_⟩
      · simp [Metric.mem_ball,Prod.dist_eq,p,abs_of_pos p,half_lt_self p]
      intro e
      have u : (y.1,y.2+r/2) = y := g e a rfl
      have v : y.2+r/2 = y.2 := congrArg Prod.snd u
      linarith
    refine ⟨(y.1+r/2,y.2),?_,?_⟩
    · simp [Metric.mem_ball,Prod.dist_eq,p,abs_of_pos p,half_lt_self p]
    intro e
    have u : (y.1+r/2,y.2) = y := g e a rfl
    have v : y.1+r/2 = y.1 := congrArg Prod.fst u
    linarith
  exact ⟨y,Metric.mem_ball_self p,a⟩

theorem LocalOrder.patch (h : LocalOrder G) (z : Source) :
    ∃ r : ℝ, 0 < r ∧ Dense (shadow G (arc z r))ᶜ := by
  obtain ⟨r,t,b,u⟩ := h z
  have g : Icc (-(r/2)) (r/2) ⊆ Ioo (-r) r :=
    Icc_subset_Ioo (neg_lt_neg (half_lt_self t)) (half_lt_self t)
  refine ⟨r/2,half_pos t,vertical_free ?_⟩
  rcases u with a|a
  · left
    rintro _ ⟨_,⟨x,l,rfl⟩,rfl⟩ _ ⟨_,⟨y,m,rfl⟩,rfl⟩ e
    rw [a.inj (g l) (g m) e]
  right
  rintro _ ⟨_,⟨x,l,rfl⟩,rfl⟩ _ ⟨_,⟨y,m,rfl⟩,rfl⟩ e
  rw [a.inj (g l) (g m) e]

theorem finite_dense_compl {V : α → Set Plane} (h : ∀ i, IsClosed (V i))
    (d : ∀ i, Dense (V i)ᶜ) (s : Finset α) : Dense (⋃ i ∈ s, V i)ᶜ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert,compl_union]
    apply Metric.dense_iff.mpr
    intro x r p
    have a := Metric.dense_iff.mp (d i) x r p
    obtain ⟨y,b,c,e⟩ := ih.exists_mem_open (Metric.isOpen_ball.inter (h i).isOpen_compl) a
    exact ⟨y,c,e,b⟩

theorem LocalOrder.dense (h : LocalOrder G) (p : Continuous G) :
    Dense (range (Prod.fst ∘ G))ᶜ := by
  choose r a b using h.patch
  obtain ⟨s,t⟩ := isCompact_univ.elim_finite_subcover (fun z => inside z (r z))
    (fun z => inside_open _ _) (fun z _ =>
      mem_iUnion.mpr ⟨z,0,⟨neg_lt_zero.mpr (a z),(a z)⟩,shift_zero z⟩)
  have c (z) : IsClosed (shadow G (arc z (r z))) :=
    ((arc_compact _ _).image (continuous_fst.comp p)).isClosed
  apply (finite_dense_compl c b s).mono
  apply compl_subset_compl.mpr
  rintro _ ⟨z,rfl⟩
  obtain ⟨u,v,w⟩ := mem_iUnion₂.mp (t (mem_univ z))
  exact mem_iUnion₂.mpr ⟨u,v,z,inside_arc _ _ w,rfl⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
