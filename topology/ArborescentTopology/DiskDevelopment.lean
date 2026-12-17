import ArborescentTopology.DiskChain

/-!
# Embedding the two closed parts in a common sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Set Ball Comparison Direct

variable {α : Type} {j : α → Plane → Boundary} {K : Bool → Set RoundThree}
    {r : Ball → RoundThree} {D : Transitions j K} {l : Bool → Ball → SphereMap}
    {x y : Ball} {b c e : Bool} {f g : SphereMap}

def orientSide (b : Bool) : SphereMap := if b then swapBalls else 1

theorem orient_hemi (b : Bool) (x : Ball) : orientSide b (hemi b x) = hemi false x := by
  cases b
  · rfl
  change Three.round (Screen.reversed (Three.round.symm (Three.round (hem true x)))) = _
  rw [Three.round.symm_apply_apply,Screen.reversed_hem]
  rfl

theorem orient_rim (b : Bool) (p : Boundary) : orientSide b (rim p) = rim p := by
  have e : rim p = hemi b (pt 1 p) := hemi_eq.mpr ⟨rfl,.inr ⟨_,rfl⟩⟩
  exact (congrArg (orientSide b) e).trans (orient_hemi _ _)

theorem orient_body (b : Bool) (z : RoundThree) :
    orientSide b z ∈ body ↔ z ∈ range (hemi b) := by
  constructor
  · rintro ⟨w,e⟩
    exact ⟨w,(orientSide b).injective ((orient_hemi _ _).trans e)⟩
  rintro ⟨w,rfl⟩
  exact ⟨_,(orient_hemi _ _).symm⟩

theorem orient_equal {x y : RoundThree} (h : orientSide b x = orientSide c y)
    (w : b = c ∨ orientSide c y ∈ range rim) : x = y := by
  rcases w with rfl|⟨p,z⟩
  · exact (orientSide _).injective h
  have l : y = rim p := (orientSide c).injective (z.symm.trans (orient_rim _ _).symm)
  exact ((orientSide b).injective ((h.trans z.symm).trans (orient_rim _ _).symm)).trans l.symm

def develop (r : Ball → RoundThree) (l : Bool → Ball → SphereMap) (x : Ball) :=
  let b := (on_side r x).choose
  l b x (orientSide b (r x))

theorem Labels.agree (t : Labels r D l) (a : x ∈ sideOf r b) :
    develop r l x = l b x (orientSide b (r x)) := by
  have g : ∀ c, x ∈ sideOf r c → l c x (orientSide c (r x)) = l b x (orientSide b (r x)) := by
    intro c s
    by_cases h : c = b
    · rw [h]
    have w : x ∈ commonSide r := by
      cases c <;> cases b <;> first | contradiction | exact ⟨a,s⟩ | exact ⟨s,a⟩
    obtain ⟨i,p,u,e,y⟩ := t.along x w
    rw [← e,orient_rim,orient_rim]
    cases c <;> cases b <;> simp only [y,Homeomorph.mul_apply,D.fixed false i p u]
  exact g _ (on_side r x).choose_spec

theorem Labels.continuous (t : Labels r D l) (v : Continuous r) :
    Continuous (develop r l) := by
  have h (b) : ContinuousOn (develop r l) (sideOf r b) := by
    intro x a
    refine (((l b x).continuous.comp ((orientSide b).continuous.comp v)).continuousWithinAt).congr_of_eventuallyEq ?_
      (t.agree a)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (t.local_label b x a),self_mem_nhdsWithin] with y p q
    rw [t.agree q,p q]
    rfl
  have u := (h false).union_of_isClosed (h true) (side_closed_of v _) (side_closed_of v _)
  rwa [lifted_union,continuousOn_univ] at u

theorem Labels.injective (t : Labels r D l) (v : IsEmbedding r) :
    Function.Injective (develop r l) := by
  intro x y g
  obtain ⟨b,a⟩ := on_side r x
  obtain ⟨c,d⟩ := on_side r y
  rw [t.agree a,t.agree d] at g
  have q : ((l b x)⁻¹ * l c y) (orientSide c (r y)) = orientSide b (r x) := by
    rw [Homeomorph.mul_apply,← g,Homeomorph.inv_apply,Homeomorph.symm_apply_apply]
  obtain ⟨i,m⟩ := (t.relative v.continuous a d).meet ((orient_body _ _).mpr d)
    (by rw [q];exact (orient_body _ _).mpr a)
  exact v.injective (orient_equal (q.symm.trans i) m)

theorem Labels.embedding (t : Labels r D l) (v : IsEmbedding r) :
    IsEmbedding (develop r l) := ((t.continuous v.continuous).isClosedEmbedding (t.injective v)).isEmbedding

end Jones.Arborescent.Pillow.Geometry.Brown
