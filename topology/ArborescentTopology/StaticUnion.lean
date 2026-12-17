import ArborescentTopology.StaticAnnulus

/-!
# Removing a side when its restriction to the lifted seam is an isomorphism
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

namespace UnionSquare

variable {Z X Y T : Type} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] (Q : UnionSquare Z X Y T)

theorem restrict_kernel (t : Function.Surjective Q.differenceZero) :
    Function.Injective Q.restrictOne := by
  apply LinearMap.ker_eq_bot.mp
  rw [← Q.at_total]
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro u
  exact LinearMap.mem_ker.mp (show u ∈ LinearMap.ker Q.connect by
    rw [← Q.at_seam_zero]
    exact LinearMap.mem_range.mpr (t u))

theorem matched (u : H1 T) :
    onOne Q.a.continuous (onOne Q.L.continuous u) =
    onOne Q.b.continuous (onOne Q.R.continuous u) := by
  have t : Q.restrictOne u ∈ LinearMap.ker Q.differenceOne := by
    rw [← Q.at_pieces_one];exact LinearMap.mem_range.mpr ⟨_,rfl⟩
  exact neg_add_eq_zero.mp (LinearMap.mem_ker.mp t)

theorem realize_match {u : H1 X} {v : H1 Y}
    (j : onOne Q.a.continuous u = onOne Q.b.continuous v) :
    ∃ w, onOne Q.L.continuous w = u ∧ onOne Q.R.continuous w = v := by
  have e : (u,v) ∈ LinearMap.range Q.restrictOne := by
    rw [Q.at_pieces_one]
    exact LinearMap.mem_ker.mpr (neg_add_eq_zero.mpr j)
  obtain ⟨w,t⟩ := LinearMap.mem_range.mp e
  exact ⟨w,Prod.mk.inj t⟩

theorem keep_left (s : Function.Surjective (onZero Q.b.continuous))
    (p : Function.Bijective (onOne Q.b.continuous)) :
    Function.Bijective (onOne Q.L.continuous) := by
  constructor
  · intro a b e
    have j : Function.Surjective Q.differenceZero := by
      intro u
      obtain ⟨v,t⟩ := s u
      exact ⟨(0,v),by simp [differenceZero,t]⟩
    exact Q.restrict_kernel j (Prod.ext e (p.1 ((Q.matched a).symm.trans
      ((congrArg (onOne Q.a.continuous) e).trans (Q.matched b)))))
  intro u
  obtain ⟨v,e⟩ := p.2 (onOne Q.a.continuous u)
  obtain ⟨w,t,_⟩ := Q.realize_match e.symm
  exact ⟨w,t⟩

theorem keep_right (s : Function.Surjective (onZero Q.a.continuous))
    (p : Function.Bijective (onOne Q.a.continuous)) :
    Function.Bijective (onOne Q.R.continuous) := by
  constructor
  · intro a b e
    have j : Function.Surjective Q.differenceZero := by
      intro u
      obtain ⟨v,t⟩ := s (-u)
      exact ⟨(v,0),by simp [differenceZero,t]⟩
    exact Q.restrict_kernel j (Prod.ext (p.1 ((Q.matched a).trans
      ((congrArg (onOne Q.b.continuous) e).trans (Q.matched b).symm))) e)
  intro v
  obtain ⟨u,e⟩ := p.2 (onOne Q.b.continuous v)
  obtain ⟨w,_,t⟩ := Q.realize_match e
  exact ⟨w,t⟩

end UnionSquare

end Jones.Arborescent.Pillow.Geometry.Alexander
