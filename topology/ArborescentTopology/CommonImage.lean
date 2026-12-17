import ArborescentTopology.SumCriterion

/-!
# A nonidentity element determines a conjugate free factor
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

def InFactor (i : Bool) (c x : CoprodI F) : Prop :=
  ∃ a : F i, MulAut.conj c x = of a

theorem separate {a : F i} {b : F j} (h : a ≠ 1)
    (e : MulAut.conj x (of a) = of b) : i = j := by
  by_contra t
  let f : ∀ k, F k →* CoprodI F := fun k => if i = k then of else 1
  let g := lift f
  have p : g (of a) = of a := (lift_of f a).trans (by simp [f])
  have q : g (of b) = 1 := (lift_of f b).trans (by simp [f,t])
  have u := congrArg g e
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv,p,q,← MulAut.conj_apply] at u
  exact h ((map_eq_one_iff _ (of_injective i)).mp
    ((map_eq_one_iff _ (MulAut.conj _).injective).mp u))

theorem common_image {c d : CoprodI F} (n : x ≠ 1)
    (p : InFactor i c x) (q : InFactor j d x) (r : InFactor j d y) :
    InFactor i c y := by
  obtain ⟨a,u⟩ := p
  obtain ⟨b,v⟩ := q
  have e : MulAut.conj (c*d⁻¹) (of b) = of a := by
    rw [← v,map_mul,map_inv,MulAut.mul_apply,MulAut.inv_apply_self,u]
  have h : b ≠ 1 := by
    intro w
    rw [w,map_one] at v
    exact n ((map_eq_one_iff _ (MulAut.conj d).injective).mp v)
  have := separate h e
  subst j
  obtain ⟨w,z⟩ := isolated h e
  obtain ⟨m,t⟩ := r
  refine ⟨MulAut.conj w m,?_⟩
  have l : MulAut.conj c y = MulAut.conj (c*d⁻¹) (MulAut.conj d y) := by
    rw [map_mul,map_inv,MulAut.mul_apply,MulAut.inv_apply_self]
  rw [l,z,t,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]

theorem full_factor {c : CoprodI F} (h : ∀ u, InFactor i c u) (k : j ≠ i) :
    Subsingleton (F j) := by
  have p (a : F j) : a = 1 := by
    by_contra t
    obtain ⟨b,v⟩ := h (of a)
    exact k (separate t v)
  exact ⟨fun a b => (p a).trans (p b).symm⟩

end Jones.Arborescent.Pillow.Geometry.Reduced
