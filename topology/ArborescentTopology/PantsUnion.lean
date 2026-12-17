import ArborescentTopology.ExpandPort

/-!
# Reducing a union along the two inner tori to an annular union
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {i : Torus → X} {j : Torus → Y} {k : Torus → W}
variable {f : X → W} {g : Y → W} {v : Product → W}

/-- The two incoming spaces are disjoint. They meet the product only
along its two full inner tori. The outer torus is the new boundary. -/
structure Junction (i : Torus → X) (j : Torus → Y) (k : Torus → W)
    (f : X → W) (g : Y → W) (v : Product → W) : Prop where
  left : Joint i (inlet false) f v
  right : Joint j (inlet true) g v
  apart : ∀ x y, f x ≠ g y
  cover : ∀ w, (∃ x, f x = w) ∨ (∃ y, g y = w) ∨ ∃ u, v u = w
  result : ∀ t, v (outlet t) = k t

namespace Junction

variable (a : Junction i j k f g v)
variable {p : X → W} {q : Y → W}
variable (u : Extended i f (v ∘ side false) p) (w : Extended j g (v ∘ side true) q)

include a u w

theorem span : Spans p q := by
  intro x
  rw [u.image,w.image]
  rcases a.cover x with h|h|⟨b,rfl⟩
  · exact .inl (.inl h)
  · exact .inr (.inl h)
  rcases sides_cover b with ⟨y,rfl⟩|⟨z,rfl⟩
  · exact .inl (.inr ⟨y,rfl⟩)
  exact .inr (.inr ⟨z,rfl⟩)

omit a in
theorem touch (z) : p (i (belt true z)) = q (j (belt false z)) := by
  rw [u.wall,w.wall]
  exact congrArg v (side_joint.touch z)

theorem joint : Joint (i ∘ belt true) (j ∘ belt false) p q := by
  refine ⟨u.embed,w.embed,fun x y => ?_⟩
  constructor
  · intro e
    have l := (u.image (p x)).mp ⟨x,rfl⟩
    have r := (w.image (p x)).mp ⟨y,e.symm⟩
    rcases l with ⟨z,h⟩|⟨z,h⟩ <;> rcases r with ⟨t,b⟩|⟨t,b⟩
    · exact (a.apart z t (h.trans b.symm)).elim
    · obtain ⟨s,_,d⟩ := (a.left.meet z (side true t)).mp (h.trans b.symm)
      exact (side_other true t s d).elim
    · obtain ⟨s,_,d⟩ := (a.right.meet t (side false z)).mp (b.trans h.symm)
      exact (side_other false z s d).elim
    obtain ⟨s,rfl,rfl⟩ := (side_joint.meet z t).mp
      (a.left.right.injective (h.trans b.symm))
    exact ⟨s,u.embed.injective (h.symm.trans (u.wall _).symm),
      w.embed.injective (e.symm.trans (b.symm.trans (w.wall _).symm))⟩
  rintro ⟨z,rfl,rfl⟩
  exact touch u w z

omit u w in
theorem reduce [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [T2Space W]
    (c : Charts.Collar i) (d : Charts.Collar j) :
    ∃ (p : X → W) (q : Y → W), Joint (i ∘ belt true) (j ∘ belt false) p q ∧
      Spans p q ∧ (∀ z, p (i (belt false z)) = k (belt false z)) ∧
      (∀ z, q (j (belt true z)) = k (belt true z)) := by
  obtain ⟨p,h⟩ := extend c (flank a.left)
  obtain ⟨q,l⟩ := extend d (flank a.right)
  refine ⟨p,q,a.joint h l,a.span h l,?_,?_⟩
  · intro z
    rw [h.wall,← a.result,outlet_left]
    rfl
  intro z
  rw [l.wall,← a.result,outlet_right]
  rfl

end Junction

end Jones.Arborescent.Pillow.Geometry.Graph
