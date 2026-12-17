import ArborescentTopology.AcrossDisks

/-!
# Compatible round unknot caps on both sides of the example splices
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball Comparison Direct SumBall
open Weave (Pairs)

structure RoundCap (A : Set Ball) (K : Set RoundThree) : Prop where
  knot : Pairs K (Equator : Set RoundThree)
  piece : ∀ x, hemi false x ∈ K ↔ x ∈ A
  collar : ∃ d : I, d < 1 ∧ ∀ r : I, d < r → ∀ i p, hemi i (pt r p) ∈ K ↔ p ∈ corners

theorem marked_ends {A : Set Ball} (h : Collared A) : StandardNear A corners := by
  obtain ⟨K,k,f,u⟩ := h
  obtain ⟨c,l,w⟩ := avoids_shell k f
  refine ⟨max c Patch.half,max_lt l (show (1:ℝ)/2 < 1 by norm_num),?_⟩
  intro r t p
  obtain ⟨d,a⟩ := max_lt_iff.mp t
  rw [u _ (w _ d _)]
  exact ⟨flat_outer a,fun g => .inr ⟨r,a.le,p,g,rfl⟩⟩

theorem half_mem {A B : Set Ball} {s : Set Boundary}
    (a : StandardNear A s) (b : StandardNear B s) (i : Bool) (x : Ball) :
    hemi i x ∈ halves A B ↔ x ∈ (if i then B else A) := by
  obtain ⟨_,u,f⟩ := a
  obtain ⟨_,v,g⟩ := b
  cases i
  · refine ⟨?_,fun h => .inl ⟨_,h,rfl⟩⟩
    rintro (⟨y,t,e⟩|⟨y,t,e⟩)
    · exact (hemi_eq.mp e).1 ▸ t
    obtain ⟨rfl,z⟩ := hemi_eq.mp e
    obtain ⟨p,rfl⟩ := z.resolve_left (by decide)
    exact (f 1 u p).mpr ((g 1 v p).mp t)
  refine ⟨?_,fun h => .inr ⟨_,h,rfl⟩⟩
  rintro (⟨y,t,e⟩|⟨y,t,e⟩)
  · obtain ⟨rfl,z⟩ := hemi_eq.mp e
    obtain ⟨p,rfl⟩ := z.resolve_left (by decide)
    exact (g 1 v p).mpr ((f 1 u p).mp t)
  exact (hemi_eq.mp e).1 ▸ t

theorem round_cap {A B : Set Ball} (a : Collared A) (b : Collared B)
    (t : Pairs (halves A B) (Equator : Set RoundThree)) : RoundCap A (halves A B) := by
  have v := half_mem (marked_ends a) (marked_ends b)
  obtain ⟨c,k,j⟩ := marked_ends a
  obtain ⟨d,l,g⟩ := marked_ends b
  refine ⟨t,v false,max c d,max_lt k l,?_⟩
  intro r h i p
  rw [v]
  obtain ⟨x,y⟩ := max_lt_iff.mp h
  cases i
  · exact j r x p
  exact g r y p

open Raw Examples

def tangles (n p : ℕ) (b : Bool) :=
  if b then coneMap reflect '' place partner else place (FamilyPoly.input n p)

theorem family_halves (n p) :
    family_pair n p = halves (tangles n p false) (tangles n p true) :=
  (halves_round _ _).symm

theorem family_caps {n p : ℕ} (a : 0 < n) (k : p ≤ n) :
    ∃ K : Bool → Set RoundThree, ∀ b, RoundCap (tangles n p b) (K b) := by
  let x := FamilyPoly.input n p
  let y := turn3 .flat
  let z := Expr.flat
  have l := Direct.trivial (x := x) (y := y) (inputs a k).flat _ _ (placed x) (placed y)
  have r := Direct.trivial (x := z) (y := partner) (by
    rw [Raw.commute];exact end_data.2.2.2.2.1) _ _ (placed z) (placed partner)
  let A := tangles n p false
  let B := tangles n p true
  let K := halves A (coneMap reflect '' place y)
  let L := halves B (place z)
  have m : Unknotted K := by unfold K;rw [halves_round];exact l
  have u : Unknotted (halves (place z) B) := by rw [halves_round];exact r
  refine ⟨fun b => if b then L else K,?_⟩
  intro b
  cases b
  · exact round_cap (placed_collared (placed x)) (reflected_side (placed_collared (placed y)))
      (Pairs.ambient m)
  exact round_cap (reflected_side (placed_collared (placed partner))) (placed_collared (placed z))
    (Pairs.trans ⟨swapBalls,swap_halves _ _⟩ (Pairs.ambient u))

theorem cap_transitions {α : Type} {j : α → Plane → Boundary} {F : Set Boundary}
    {A : Bool → Set Ball} {K : Bool → Set RoundThree}
    (c : ∀ b, RoundCap (A b) (K b)) (u : Grid.Disks F α j) :
    Nonempty (Transitions j K) := by
  obtain ⟨l,g,m⟩ := (c false).collar
  obtain ⟨r,h,n⟩ := (c true).collar
  obtain ⟨s,t⟩ := seam_strip (max_lt g h)
  let a (i) := (Prod.map (id : ℝ → ℝ) (j i)) ∘ (Homeomorph.prodComm Plane ℝ)
  let f (i) := s ∘ a i
  have d (i) : FlatDisk (j i) (f i) := by
    refine ⟨t.open_chart.comp (((IsOpenEmbedding.id).prodMap (u.open_chart i)).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding),fun p => t.at_zero _,fun z => t.below _⟩
  apply transitions u (fun b => (c b).knot) d
  · intro i k v
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    have q : j k y.1 = j i x.1 := congrArg Prod.snd (t.open_chart.injective e)
    exact Set.disjoint_left.mp (u.disjoint i k v) ⟨_,rfl⟩ ⟨_,q⟩
  intro b i x
  obtain ⟨y,w,z,e⟩ := t.radial (a i x)
  obtain ⟨p,q⟩ := max_lt_iff.mp z
  change s (a i x) ∈ K b ↔ _
  rw [e]
  cases b
  · exact m _ p _ _
  exact n _ q _ _

end Jones.Arborescent.Pillow.Geometry.Brown
