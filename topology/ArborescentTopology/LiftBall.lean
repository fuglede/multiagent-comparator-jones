import ArborescentTopology.SectionLayer

/-!
# Lifts of ball embeddings with a prescribed starting value
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball Graph Patch
attribute [local irreducible] Ball.pt hem

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
    {r : W → RoundThree} {τ : W → W}
    {E : Type} [TopologicalSpace E] {p : E → W} {f g : W → E} {A B : Set W}

theorem lift_ball (c : IsCoveringMap p) {q : Ball → W} (a : Continuous q)
    (x : Ball) (u : E) (v : p u = q x) :
    ∃ b : Ball → E, Continuous b ∧ (∀ y, p (b y) = q y) ∧ b x = u := by
  let L : C(I,W) := ⟨_,a.comp (Ball.shrink_continuous.comp
    (continuous_symm.prodMk (continuous_const (y := x))))⟩
  have d : L 0 = p u := by
    change q (Ball.shrink (σ 0) x) = _
    rw [symm_zero,Ball.shrink_one,v]
  let l := c.liftPath L u d
  have t (s) : p (l s) = q (Ball.shrink (σ s) x) := congrFun (c.liftPath_lifts L u d) s
  let H : C(I × Ball,W) := ⟨_,a.comp Ball.shrink_continuous⟩
  let F : C(Ball,E) := ContinuousMap.const _ (l 1)
  have m (y) : H (0,y) = p (F y) := by
    change q (Ball.shrink 0 y) = p (l 1)
    rw [t,symm_one]
    exact congrArg q (Subtype.ext (by simp [Ball.shrink,times]))
  let G := c.liftHomotopy H F m
  have j (s y) : p (G (s,y)) = q (Ball.shrink s y) := congrFun (c.liftHomotopy_lifts H F m) (s,y)
  refine ⟨_,G.continuous.comp ((continuous_const (y := (1:I))).prodMk continuous_id),
    fun y => (j _ y).trans (congrArg q (Ball.shrink_one _)),?_⟩
  have e : (fun s : I => G (s,x)) = l ∘ σ := by
    apply c.eq_of_comp_eq (G.continuous.comp (continuous_id.prodMk continuous_const))
      (l.continuous.comp continuous_symm) _ 0
    · simp only [Function.comp_apply,symm_zero]
      exact c.liftHomotopy_zero H F m _
    funext s
    simp only [Function.comp_apply,j,t,symm_symm,id_eq]
  change G (1,x) = u
  rw [congrFun e 1,Function.comp_apply,symm_one]
  exact c.liftPath_zero L u d

theorem section_ball [T2Space W] (c : IsCoveringMap p) {q : Ball → W} (a : IsEmbedding q)
    (x : Ball) (u : E) (v : p u = q x) :
    ∃ g, SectionOn p g (Set.range q) ∧ g (q x) = u := by
  obtain ⟨b,t,j,d⟩ := lift_ball c a.continuous x u v
  have : Nonempty Ball := ⟨x⟩
  obtain ⟨g,s,k⟩ := descend_section a.continuous t j
    (fun _ _ l => congrArg b (a.injective l))
  exact ⟨g,s,(k x).trans d⟩

theorem section_extend_ball [T2Space W] (c : IsCoveringMap p)
    {q : Ball → W} (a : IsEmbedding q) (s : SectionOn p f A) (z : IsClosed A)
    (e : ∀ x, q x ∈ A ↔ ∃ y, x = pt 1 y) :
    ∃ g, SectionOn p g (A ∪ Set.range q) ∧ Set.EqOn g f A := by
  have j (y) : q (pt 1 y) ∈ A := (e _).mpr ⟨y,rfl⟩
  let o := mark (false,false)
  obtain ⟨g,d,w⟩ := section_ball c a (pt 1 o) _ (s.over _ (j o))
  have := boundary_simple
  have b := a.continuous.comp edge_embedding.continuous
  have m : f ∘ (q ∘ pt 1) = g ∘ (q ∘ pt 1) := by
    apply c.eq_of_comp_eq (s.cont.comp_continuous b j)
      (d.cont.comp_continuous b (fun y => Set.mem_range_self _)) _ o w.symm
    funext y
    simp only [Function.comp_apply,s.over _ (j y),d.over _ (Set.mem_range_self _)]
  have l : Set.EqOn f g (A ∩ Set.range q) := by
    rintro _ ⟨k,x,rfl⟩
    obtain ⟨y,rfl⟩ := (e _).mp k
    exact congrFun m y
  obtain ⟨v,h,r,_⟩ := s.combine d z (isCompact_range a.continuous).isClosed l
  exact ⟨v,h,r⟩

end Jones.Arborescent.Pillow.Geometry.Comparison
