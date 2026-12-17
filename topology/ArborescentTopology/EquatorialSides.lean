import ArborescentTopology.HemisphereLift

/-!
# Triviality of flat transport on each side of an equatorial branch locus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball Graph
attribute [local irreducible] Ball.pt hem

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W}

open Holonomy

variable {G : Type} [Group G]

omit [CompactSpace W] in
theorem primitive_joint {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [CompactSpace Y] [CompactSpace Z]
    [T2Space X] [T2Space Y] [ConnectedSpace Z] {i : Z → X} {j : Z → Y}
    {f : X → W} {g : Y → W} (a : IsEmbedding i) (b : IsEmbedding j) (p : Joint i j f g)
    (s : Spans f g) {d : Cochain W G}
    (l : ∃ t, Holonomy.Primitive (pull d f) t)
    (u : ∃ t, Holonomy.Primitive (pull d g) t) :
    ∃ t, Holonomy.Primitive d t := by
  let P : Ports Z X Y := ⟨i,j,a,b⟩
  obtain ⟨e,m,n⟩ := (ports P).equivalence p P.sides s
  obtain ⟨v,h⟩ := l
  obtain ⟨w,k⟩ := u
  have x : Holonomy.Primitive (pull (pull d e) P.left) v := by
    rwa [show pull (pull d e) P.left = pull d f by funext x y;simp [pull,m]]
  have y : Holonomy.Primitive (pull (pull d e) P.right) w := by
    rwa [show pull (pull d e) P.right = pull d g by funext x y;simp [pull,n]]
  obtain ⟨_,q⟩ := primitive_union P x y
  have t := q.pullback e.symm.continuous
  rw [show pull (pull d e) e.symm = d by funext x y;simp [pull]] at t
  exact ⟨_,t⟩

theorem side_trivial (h : BranchMap r τ K) (u : IsConnected K) (i : Bool)
    (k : ∀ y ∈ K, signedHeight y = 0)
    {d : Cochain (sideOf r i) G} (a : Flat d) : ∃ t, Holonomy.Primitive d t := by
  have := round_manifold.compact
  have := isConnected_iff_connectedSpace.mp u
  have := isCompact_iff_compactSpace.mp (isOpen_compl_iff.mp (complement_open h)).isCompact
  have z (x : K) : x.val ∈ Set.range (hemi i) := by
    cases i
    · exact (height_sides _).1 (k _ x.prop).le
    exact (height_sides _).2 (k _ x.prop).ge
  choose l m using z
  have e : IsEmbedding l := by
    apply (hemi_embed i).of_comp_iff.mp
    rw [show hemi i ∘ l = Subtype.val from funext m]
    exact .subtypeVal
  obtain ⟨q,c,b⟩ := hemi_section h k i
  let f (x : Ball) : sideOf r i := ⟨q x,x,(b x).symm⟩
  let g (x : Ball) : sideOf r i := ⟨τ (q x),x,((h.over _).trans (b x)).symm⟩
  have v {p : Ball → sideOf r i} (t : Continuous (fun x => (p x).val))
      (s : ∀ x, r (p x).val = hemi i x) : IsEmbedding p := by
    apply IsClosedEmbedding.isEmbedding
    apply (show Continuous p from t.subtype_mk _).isClosedEmbedding
    intro x y w
    exact (hemi_embed _).injective ((s x).symm.trans (by rw [w,s y]))
  have j : Joint l l f g := by
    refine ⟨v c b,v (h.continuous.comp c) (fun x => (h.over _).trans (b x)),?_⟩
    intro x y
    constructor
    · intro w
      have p : q x = τ (q y) := congrArg Subtype.val w
      have z : x = y := (hemi_embed i).injective (by rw [← b,← b,p,h.over])
      subst y
      let t : K := ⟨hemi i x,by rw [← b];exact (h.fixed _).mpr p.symm⟩
      have r : x = l t := (hemi_embed i).injective (m t).symm
      exact ⟨t,r,r⟩
    rintro ⟨x,rfl,rfl⟩
    exact Subtype.ext ((h.fixed _).mp (by rw [b,m];exact x.prop)).symm
  have w : Spans f g := by
    intro y
    obtain ⟨x,t⟩ := y.prop
    rcases (h.orbit _ _).mp (t.symm.trans (b x).symm) with l|l
    · exact .inl ⟨x,Subtype.ext l.symm⟩
    exact .inr ⟨x,Subtype.ext l.symm⟩
  exact primitive_joint e e j w (ball_trivial (a.pullback j.left.continuous))
    (ball_trivial (a.pullback j.right.continuous))

end Jones.Arborescent.Pillow.Geometry.Comparison
