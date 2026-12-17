import ArborescentTopology.SectionOn

/-!
# Extending a section of any covering of the double across a two-face region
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

namespace Layer

variable (L : Layer K) (h : BranchMap r τ K)

def face (r : W → RoundThree) (t : I) := r ⁻¹' Set.range (fun x => L.run (t,x))

def zone (r : W → RoundThree) := r ⁻¹' Set.range L.run

omit [TopologicalSpace W] in
theorem face_subset (r : W → RoundThree) (t : I) : L.face r t ⊆ L.zone r := by
  rintro w ⟨x,e⟩
  exact ⟨(t,x),e⟩

include h in
theorem zone_closed : IsClosed (L.zone r) :=
  (isCompact_range L.cont).isClosed.preimage h.quotient.continuous

include h in
theorem extend [CompactSpace W] [T2Space W] (c : IsCoveringMap p)
    (s : SectionOn p f (L.face r 0)) :
    ∃ g, SectionOn p g (L.zone r) ∧ Set.EqOn g f (L.face r 0) := by
  obtain ⟨T⟩ := L.travel h
  have := L.mid_compact h
  have : Nonempty (L.Mid r) := by
    obtain ⟨x,e⟩ := h.quotient.surjective (L.run (half,mark (false,false)))
    exact ⟨⟨(_,x),e⟩⟩
  have z (u) : T.go (0,u) ∈ L.face r 0 := ⟨_,(T.over _ _).symm⟩
  let H : C(I × L.Mid r,W) := ⟨_,T.cont⟩
  let F : C(L.Mid r,E) := ⟨_,s.cont.comp_continuous
    (T.cont.comp (continuous_const.prodMk continuous_id)) z⟩
  have m (u) : H (0,u) = p (F u) := (s.over _ (z u)).symm
  let b := c.liftHomotopy H F m
  have v (t u) : p (b (t,u)) = T.go (t,u) := congrFun (c.liftHomotopy_lifts H F m) (t,u)
  have i (u) : b (0,u) = f (T.go (0,u)) := c.liftHomotopy_zero H F m u
  have e (u v) (a : T.go (0,u) = T.go (0,v)) : b (0,u) = b (0,v) := by rw [i,i,a]
  obtain ⟨g,l,d⟩ := descend_section T.cont b.continuous (fun x => v x.1 x.2)
    (fun x y a => T.descend h c b.continuous v e (s := x.1) (u := x.2) (t := y.1) (v := y.2) a)
  refine ⟨g,l.restrict ?_,?_⟩
  · rintro w ⟨⟨t,x⟩,j⟩
    obtain ⟨u,_,k⟩ := T.onto h j.symm
    exact ⟨(t,u),k⟩
  rintro w ⟨x,j⟩
  obtain ⟨u,_,k⟩ := T.onto h j.symm
  rw [← k,d,i]

end Layer

end Jones.Arborescent.Pillow.Geometry.Comparison
