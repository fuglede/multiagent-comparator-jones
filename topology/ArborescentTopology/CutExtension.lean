import ArborescentTopology.SphereProduct

/-!
# Local extension passes to either piece of a closed separating cut
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Periods

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] {l : Z → X} {r : Z → Y}
    {f : X → W} {g : Y → W}

omit [TopologicalSpace Z] in
theorem Joint.exchange (a : Joint l r f g) : Joint r l g f := by
  refine ⟨a.right,a.left,?_⟩
  intro x y
  rw [eq_comm,a.meet]
  exact exists_congr fun _ => and_comm

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W] in
theorem Spans.exchange (b : Spans f g) : Spans g f :=
  fun w => (b w).symm

omit [TopologicalSpace Z] in
theorem Joint.common (a : Joint l r f g) {x : W}
    (h : x ∈ Set.range f) (j : x ∈ Set.range g) : x ∈ Set.range (f ∘ l) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,e⟩ := j
  obtain ⟨z,rfl,_⟩ := (a.meet _ _).mp e.symm
  exact ⟨z,rfl⟩

variable [CompactSpace X] [CompactSpace Y] [T2Space W]

theorem Joint.cut_extension (a : Joint l r f g) (b : Spans f g) (i : IsEmbedding l)
    (u : LocalExtension W) (v : LocalExtension Z) : LocalExtension X := by
  have P := (isCompact_range a.left.continuous).isClosed
  have Q := (isCompact_range a.right.continuous).isClosed
  intro x V j
  by_cases k : f x ∈ Set.range g
  · have m := a.common ⟨x,rfl⟩ k
    rw [a.left.isInducing.nhds_eq_comap,mem_comap] at j
    obtain ⟨O,o,d⟩ := j
    obtain ⟨N,n,w⟩ := v.embedded (a.left.comp i) m o
    obtain ⟨T,t,z⟩ := u _ _ (inter_mem n o)
    refine ⟨f ⁻¹' T,a.left.continuous.continuousAt t,?_⟩
    intro S _ _ K c h l' e
    obtain ⟨F,A,B,D⟩ := z c (f ∘ h) (a.left.continuous.comp_continuousOn l') (fun _ m => e m)
    let L := F ⁻¹' Set.range f
    let R := F ⁻¹' Set.range g
    have H : IsClosed L := P.preimage A
    have J : IsClosed R := Q.preimage A
    obtain ⟨G,E,I',M⟩ := w (H.inter J) F A.continuousOn
      (fun s y => ⟨(B s).1,a.common y.1 y.2⟩)
    obtain ⟨U,p,q,r⟩ := paste H J A.continuousOn E.continuousOn M.symm
    rw [show L ∪ R = Set.univ from Set.eq_univ_of_forall (fun s => b (F s)),continuousOn_univ] at p
    have m (s) : U s ∈ O ∩ Set.range f := by
      rcases b (F s) with y|y
      · rw [q y]
        exact ⟨(B s).2,y⟩
      rw [r y]
      obtain ⟨z,i⟩ := (I' s).2
      exact ⟨(I' s).1,_,i⟩
    choose g' M' using fun s => (m s).2
    exact ⟨g',a.left.continuous_iff.mpr (by rw [show f ∘ g' = U from funext M'];exact p),
      fun s => d (show f (g' s) ∈ O by rw [M'];exact (m s).1),
      fun s y => a.left.injective ((M' s).trans
        ((q (show s ∈ L from ⟨h s,(D y).symm⟩)).trans (D y)))⟩
  have h : Set.range f ∈ 𝓝 (f x) :=
    mem_of_superset (Q.isOpen_compl.mem_nhds k) (fun y z => (b y).resolve_right z)
  exact Comparison.extend_chart u a.left h j

theorem Joint.connected_side [ConnectedSpace W] [ConnectedSpace Z]
    (a : Joint l r f g) (b : Spans f g) (i : Continuous l) : ConnectedSpace X := by
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  have covers {U : Set X} (c : IsClopen U) (t : l z ∈ U) : U = Set.univ := by
    have H := (c.preimage i).eq_univ ⟨z,t⟩
    have p : IsClopen (f '' U ∪ Set.range g) := by
      refine ⟨(a.left.continuous.isClosedMap _ c.1).union
        (isCompact_range a.right.continuous).isClosed,?_⟩
      have e : f '' U ∪ Set.range g = (f '' Uᶜ)ᶜ := by
        ext w
        constructor
        · rintro (⟨x,u,rfl⟩|⟨y,rfl⟩) ⟨v,h,j⟩
          · exact h (a.left.injective j |>.symm ▸ u)
          obtain ⟨x,rfl,_⟩ := (a.meet _ _).mp j
          exact h (show x ∈ l ⁻¹' U by rw [H];exact trivial)
        intro k
        rcases b w with ⟨x,rfl⟩|h
        · exact .inl ⟨x,by by_contra v;exact k ⟨x,v,rfl⟩,rfl⟩
        exact .inr h
      rw [e]
      exact (a.left.continuous.isClosedMap _ c.compl.1).isOpen_compl
    have k := p.eq_univ ⟨_,.inl ⟨l z,t,rfl⟩⟩
    apply Set.eq_univ_of_forall
    intro x
    have h : f x ∈ f '' U ∪ Set.range g := by rw [k];exact trivial
    rcases h with ⟨y,u,e⟩|⟨y,e⟩
    · exact a.left.injective e ▸ u
    obtain ⟨v,j⟩ := a.common ⟨x,rfl⟩ ⟨y,e⟩
    rw [← a.left.injective j]
    exact show v ∈ l ⁻¹' U by rw [H];exact trivial
  have : PreconnectedSpace X := by
    rw [preconnectedSpace_iff_clopen]
    intro U c
    by_cases h : l z ∈ U
    · exact .inr (covers c h)
    exact .inl (by simpa using congrArg (fun V : Set X => Vᶜ) (covers c.compl h))
  exact ⟨⟨l z⟩⟩

end Jones.Arborescent.Pillow.Geometry.Graph
