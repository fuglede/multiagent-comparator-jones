import ArborescentTopology.LiftBall

/-!
# The two balls outside a layer and their lifts in the branched double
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

variable {L : Layer K} (h : BranchMap r τ K)

/-- The upper cap is indexed by `false`. Each ball meets the middle
region exactly along its boundary and there fills the corresponding face. -/
structure Caps (L : Layer K) where
  cap : Bool → Ball → RoundThree
  embed : ∀ i, IsEmbedding (cap i)
  wall : ∀ i x, cap i (pt 1 x) = L.run (bit i,x)
  inside : ∀ i x, cap i x ∈ Set.range L.run → ∃ y, x = pt 1 y
  meet : ∀ x y, cap false x = cap true y → cap false x ∈ Set.range L.run
  fill : ∀ w, w ∈ Set.range (cap false) ∨ w ∈ Set.range L.run ∨ w ∈ Set.range (cap true)

namespace Caps

variable (C : Caps L) {i : Bool}

def side (r : W → RoundThree) (i : Bool) := r ⁻¹' Set.range (C.cap i)

theorem side_closed (h : BranchMap r τ K) (i : Bool) : IsClosed (C.side r i) :=
  (isCompact_range (C.embed i).continuous).isClosed.preimage h.quotient.continuous

omit [TopologicalSpace W] in
theorem side_face (r : W → RoundThree) (i : Bool) :
    C.side r i ∩ L.zone r = L.face r (bit i) := by
  ext w
  constructor
  · rintro ⟨⟨x,e⟩,m⟩
    obtain ⟨y,rfl⟩ := C.inside i x (show C.cap i x ∈ Set.range L.run by rw [e];exact m)
    exact ⟨_,(C.wall i y).symm.trans e⟩
  rintro ⟨x,e⟩
  exact ⟨⟨_,(C.wall i x).trans e⟩,⟨(_,x),e⟩⟩

theorem clear (i : Bool) {x : Ball} (k : C.cap i x ∈ K) : ∃ y, x = pt 1 y := by
  obtain ⟨t,y,e⟩ := L.covers _ k
  exact C.inside i x ⟨(t,y),e⟩

theorem off (i : Bool) (x : Ball) {t : I} (a : t < 1) : C.cap i (Ball.shrink t x) ∉ K := by
  obtain ⟨⟨u,p⟩,rfl⟩ := pt_onto x
  intro b
  obtain ⟨y,e⟩ := C.clear i b
  rw [Ball.shrink_pt] at e
  have v : (t:ℝ)*u < 1 := lt_of_le_of_lt (mul_le_of_le_one_right t.prop.1 u.prop.2) a
  exact v.ne (congrArg Subtype.val (pt_eq.mp e).1)

/-- The two ball sheets meet precisely over branch points in the wall. -/
structure Sheets (C : Caps L) (r : W → RoundThree) (i : Bool) where
  left : Ball → W
  right : Ball → W
  l : IsEmbedding left
  u : IsEmbedding right
  over_l : ∀ x, r (left x) = C.cap i x
  over_u : ∀ x, r (right x) = C.cap i x
  seam : ∀ x y, left x = right y ↔ x = y ∧ C.cap i x ∈ K
  union : C.side r i = Set.range left ∪ Set.range right

theorem sheets [CompactSpace W] [T2Space W] (h : BranchMap r τ K) (i : Bool) :
    Nonempty (C.Sheets r i) := by
  obtain ⟨q,a,b⟩ := ball_section h (C.embed i).continuous (C.off i)
  have s (x) : r (τ (q x)) = C.cap i x := (h.over _).trans (b x)
  have j {q : Ball → W} (c : Continuous q) (e : ∀ x, r (q x) = C.cap i x) : IsEmbedding q :=
    (c.isClosedEmbedding (fun x y d => (C.embed i).injective
      ((e x).symm.trans (by rw [d,e y])))).isEmbedding
  refine ⟨q,τ ∘ q,j a b,j (h.continuous.comp a) s,b,s,?_,?_⟩
  · intro x y
    change q x = τ (q y) ↔ _
    constructor
    · intro w
      have l := (C.embed i).injective ((b x).symm.trans ((congrArg r w).trans (s y)))
      subst y
      exact ⟨rfl,(b x) ▸ (h.fixed _).mpr w.symm⟩
    rintro ⟨rfl,k⟩
    exact ((h.fixed _).mp (by rwa [b])).symm
  ext w
  constructor
  · rintro ⟨x,e⟩
    exact ((h.orbit _ _).mp (e.symm.trans (b x).symm)).imp
      (fun z => ⟨_,z.symm⟩) (fun z => ⟨_,z.symm⟩)
  rintro (⟨x,rfl⟩|⟨x,rfl⟩)
  · exact ⟨_,(b x).symm⟩
  exact ⟨_,(s x).symm⟩

end Caps

end Layer

end Jones.Arborescent.Pillow.Geometry.Comparison
