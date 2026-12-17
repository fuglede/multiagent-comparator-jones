import ArborescentTopology.MovingTracks

/-!
# Passing from deformations of strands to pairs of spaces
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def Pairs (A : Set X) (B : Set Y) := ∃ e : X ≃ₜ Y, e '' A = B

variable {A : Set X} {B : Set Y} {C : Set Z}

theorem Pairs.symm (p : Pairs A B) : Pairs B A := by
  obtain ⟨e,rfl⟩ := p
  exact ⟨e.symm,by rw [Set.image_image];simp⟩

theorem Pairs.trans (p : Pairs A B) (q : Pairs B C) : Pairs A C := by
  obtain ⟨e,rfl⟩ := p
  obtain ⟨f,rfl⟩ := q
  exact ⟨e.trans f,by rw [Set.image_image];rfl⟩

theorem Pairs.ambient {A B : Set X} (h : Ambient A B) : Pairs A B := by
  obtain ⟨H,_,j⟩ := h
  exact ⟨_,j⟩

def draw (p : I → Diamond → X) (a : Pattern) : Set X :=
  {x | ∃ (t : I) (d : Diamond), d.val ∈ a t ∧ p t d = x}

def strand (a : Pattern) := draw slice a
def braid (a : Pattern) := draw page a

variable {a b : Pattern} {p : I → Diamond → X} {F : I → Diamond → Diamond} {loop : Bool}

theorem trace_image (e : X ≃ₜ X) (h : Pages loop F)
    (k : ∀ t d, d.val ∈ a t ↔ (F t d).val ∈ b t)
    (j : ∀ t d, e (p t d) = p t (F t d)) :
    e '' draw p a = draw p b := by
  ext x
  constructor
  · rintro ⟨_,⟨t,d,l,rfl⟩,rfl⟩
    exact ⟨_,_,(k _ _).mp l,(j _ _).symm⟩
  rintro ⟨t,d,l,rfl⟩
  obtain ⟨w,rfl⟩ := (h.bij t).2 d
  exact ⟨_,⟨_,_,(k _ _).mpr l,rfl⟩,j _ _⟩

def seam (loop : Bool) (s t : I) := s = t ∨
  loop = true ∧ (s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0)

theorem Pages.descend [T2Space X] (h : Pages loop F)
    (q : IsQuotientMap (fun z : I × Diamond => p z.1 z.2))
    (v : ∀ s t d u, p s d = p t u ↔ d = u ∧ (seam loop s t ∨ SumBall.norm d.val = 1)) :
    ∃ e : X ≃ₜ X, ∀ t d, e (p t d) = p t (F t d) := by
  let f (z : I × Diamond) := p z.1 (F z.1 z.2)
  have k : IsQuotientMap f := by
    refine .of_surjective_continuous ?_ (q.continuous.comp (continuous_fst.prodMk h.cont))
    intro x
    obtain ⟨⟨t,d⟩,rfl⟩ := q.surjective x
    obtain ⟨w,rfl⟩ := (h.bij t).2 d
    exact ⟨(t,w),rfl⟩
  suffices w : ∀ z y : I × Diamond, p z.1 z.2 = p y.1 y.2 ↔ f z = f y by
    obtain ⟨e,j⟩ := common_quotient q k w
    exact ⟨e,fun t d => j (t,d)⟩
  rintro ⟨s,d⟩ ⟨t,u⟩
  change p s d = p t u ↔ p s (F s d) = p t (F t u)
  rw [v,v,h.rim_iff]
  by_cases a : seam loop s t
  · have m : F s = F t := by
      rcases a with rfl|⟨l,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · rfl
      · exact funext (h.closes l)
      exact (funext (h.closes l)).symm
    rw [m,(h.bij t).1.eq_iff]
  simp only [a,false_or]
  constructor
  · rintro ⟨rfl,l⟩
    rw [h.rim _ _ l,h.rim _ _ l]
    exact ⟨rfl,l⟩
  rintro ⟨j,l⟩
  rw [h.rim _ _ l] at j
  exact ⟨(h.bij t).1 ((h.rim t d l).trans j),l⟩

theorem Carries.strands (u : Carries false a b) : Ball.Relative (strand a) (strand b) := by
  obtain ⟨F,h,v⟩ := u
  obtain ⟨e,j⟩ := h.descend (p := slice) slice_quotient
    (by intro s t d w;simp [slice_eq,seam])
  apply Ball.Relative.of_fixed e _ (trace_image e h v j)
  intro x
  obtain ⟨i,d,rfl⟩ := disk_onto x
  rw [← slice_end,j,h.ends rfl (bit i) (by cases i <;> simp [bit])]

theorem Carries.braids (u : Carries true a b) : Pairs (braid a) (braid b) := by
  obtain ⟨F,h,v⟩ := u
  obtain ⟨e,j⟩ := h.descend (p := page) page_quotient
    (by intro s t d w;simp [page_eq,seam,cyclic])
  exact ⟨e,trace_image e h v j⟩

end Jones.Arborescent.Pillow.Geometry.Weave
