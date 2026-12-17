import ArborescentTopology.SeparatedSphere

/-!
# Unit triangle relations force the image in any free product into one conjugate factor
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

variable {a b t : CoprodI F} {u v w : V}

theorem one_in (i : Bool) (c : CoprodI F) : InFactor i c 1 :=
  ⟨1,by rw [map_one,map_one]⟩

theorem finite_in (p : IsOfFinOrder a) : ∃ i c, InFactor i c a := by
  by_cases n : a = 1
  · rw [n]
    exact ⟨false,1,one_in _ _⟩
  obtain ⟨c,i,w,_,rfl⟩ := torsion_letter n p
  exact ⟨i,c⁻¹,w,by rw [map_inv,MulAut.inv_apply_self]⟩

theorem finite_pair (p : IsOfFinOrder a) (q : IsOfFinOrder b) (r : IsOfFinOrder (a*b)) :
    ∃ i c, InFactor i c a ∧ InFactor i c b := by
  by_cases n : a = 1
  · obtain ⟨i,c,t⟩ := finite_in q
    exact ⟨i,c,n.symm ▸ one_in _ _,t⟩
  by_cases m : b = 1
  · obtain ⟨i,c,t⟩ := finite_in p
    exact ⟨i,c,t,m.symm ▸ one_in _ _⟩
  obtain ⟨c,i,d,e,rfl,rfl⟩ := common_factor n m p q r
  exact ⟨i,c⁻¹,⟨d,by rw [map_inv,MulAut.inv_apply_self]⟩,
    e,by rw [map_inv,MulAut.inv_apply_self]⟩

theorem triangle_commute {G : Type} [Group G] {a b t : G} (d : V.UnitVal (w.pair (u.sum v)))
    (p : a^u.q = t^(-u.p)) (q : b^v.q = t^(-v.p))
    (r : (b*a)⁻¹ ^ w.q = t^(-w.p)) (m : Commute b a) : t = 1 := by
  have h : t ^ (-(w.pair (u.sum v))) = 1 := by
    have e : -(w.pair (u.sum v)) = -w.p * (u.q*v.q) +
        (-v.p * (w.q*u.q) + -u.p * (w.q*v.q)) := by unfold V.pair V.sum;ring
    rw [e,zpow_add,zpow_add,zpow_mul,← r,zpow_mul t,← q,zpow_mul t,← p,← zpow_mul,← zpow_mul,
      ← zpow_mul,inv_zpow,m.mul_zpow,
      show v.q * (w.q*u.q) = w.q * (u.q*v.q) by ring,
      show u.q * (w.q*v.q) = w.q * (u.q*v.q) by ring,inv_mul_cancel]
  rcases d with d|d <;> simpa [d] using h

theorem triangle_factor (d : V.UnitVal (w.pair (u.sum v))) (l : u.q ≠ 0) (m : v.q ≠ 0)
    (n : w.q ≠ 0) (p : a^u.q = t^(-u.p)) (q : b^v.q = t^(-v.p))
    (r : (b*a)⁻¹ ^ w.q = t^(-w.p)) (f : Commute t a) (g : Commute t b) :
    ∃ i c, InFactor i c a ∧ InFactor i c b ∧ InFactor i c t := by
  by_cases h : t = 1
  · subst t
    have i := (Holonomy.power_finite n r IsOfFinOrder.one).inv
    rw [inv_inv] at i
    obtain ⟨j,c,x,y⟩ := finite_pair (Holonomy.power_finite m q IsOfFinOrder.one)
      (Holonomy.power_finite l p IsOfFinOrder.one) i
    exact ⟨j,c,y,x,one_in _ _⟩
  obtain ⟨c,⟨i,a',k,e⟩|⟨i,j,k,x⟩⟩ := reduce h
  · have L := f.map (MulAut.conj c)
    have R := g.map (MulAut.conj c)
    rw [e] at L R
    exact ⟨i,c,central_letter k L,central_letter k R,a',e⟩
  have i := x.abelian k (g.map (MulAut.conj c)) (f.map (MulAut.conj c))
  exact (h (triangle_commute d p q r (Commute.of_map (MulAut.conj c).injective i))).elim

end Jones.Arborescent.Pillow.Geometry.Reduced
