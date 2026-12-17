import ArborescentTopology.SplitSphere

/-!
# A ball bounded by a sphere when its compact side lies in a Euclidean chart
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Graph Ball

variable {W : Type} [TopologicalSpace W] {b : Boundary → W} {L : Set W}

def Fills (b : Boundary → W) (f : Ball → W) :=
  IsEmbedding f ∧ IsOpen (f '' Ball.edgeᶜ) ∧ ∀ p, f (pt 1 p) = b p

def BoundsBall (b : Boundary → W) := ∃ f, Fills b f

def Irreducible (W : Type) [TopologicalSpace W] :=
  ∀ b : Boundary → W, Bicollared b → BoundsBall b

theorem Side.fills (t : Side b L) (g : L ≃ₜ Ball)
    (k : ∀ p, g (rimOf t.inside p) = pt 1 p) :
    ∃ f, Fills b f ∧ Set.range f = L := by
  let f : Ball → W := Subtype.val ∘ g.symm
  have l (p) : g.symm (pt 1 p) = rimOf t.inside p :=
    g.symm_apply_eq.mpr (k p).symm
  have a : g.symm '' Ball.edge = Set.range (rimOf t.inside) := by
    ext x
    constructor
    · rintro ⟨y,d,rfl⟩
      obtain ⟨p,rfl⟩ := (mem_edge _).mp d
      exact ⟨_,(l p).symm⟩
    rintro ⟨p,rfl⟩
    exact ⟨pt 1 p,level_pt ..,l p⟩
  refine ⟨f,⟨IsEmbedding.subtypeVal.comp g.symm.isEmbedding,?_,
    fun p => congrArg Subtype.val (l p)⟩,?_⟩
  · unfold f
    rw [Set.image_comp,g.symm.image_compl,a]
    exact t.open_inside
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (g.symm y).prop
  intro d
  exact ⟨g ⟨x,d⟩,congrArg Subtype.val (g.symm_apply_apply _)⟩

variable [T2Space W] [CompactSpace W]

theorem Side.in_sphere (t : Side b L) {i : L → RoundThree} (j : IsEmbedding i)
    (o : IsOpen (i '' (Set.range (rimOf t.inside))ᶜ)) :
    ∃ f, Fills b f ∧ Set.range f = L := by
  have := isCompact_iff_compactSpace.mp t.closed.isCompact
  obtain ⟨g,k⟩ := t.collar.ball j o
  exact t.fills g k

theorem Side.in_cell (t : Side b L) {i : Space → W} (j : IsOpenEmbedding i)
    (u : L ⊆ Set.range i) : BoundsBall b := by
  let d : L → Set.range i := fun x => ⟨x.val,u x.prop⟩
  have a : IsEmbedding d := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  let h := j.toIsEmbedding.toHomeomorph.symm.trans (flat north)
  let f : L → RoundThree := Subtype.val ∘ (h ∘ d)
  have w : IsOpenEmbedding ((Subtype.val : Away north → RoundThree) ∘ h) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding
  have o : IsOpen (d '' (Set.range (rimOf t.inside))ᶜ) :=
    j.isOpen_range.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr (by
      rw [← Set.image_comp]
      exact t.open_inside)
  obtain ⟨f,v,_⟩ := t.in_sphere (i := f) (w.toIsEmbedding.comp a)
    (by unfold f;rw [← Function.comp_assoc,Set.image_comp];exact w.isOpenMap _ o)
  exact ⟨f,v⟩

theorem family_side {n p : ℕ} (a : 0 < n) (k : p ≤ n)
    {r : W → RoundThree} {τ : W → W} (d : Branched.BranchMap r τ (Diagram.Series.knot n p))
    (j : Charts.Standard τ) (t : Bicollared b) :
    ∃ L, Side b L ∧ SimplyConnectedSpace L := by
  obtain ⟨y,_,v,_⟩ := Direct.family_manifold a k d j
  let w := b (mark (false,false))
  exact t.simple (vanishing y w (v w)) (family_sphere a k d j)

end Jones.Arborescent.Pillow.Geometry.Brown
