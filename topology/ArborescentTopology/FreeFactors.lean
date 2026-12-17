import ArborescentTopology.TorsionPairs

/-!
# Three restrictions on subgroups of free products of finite groups
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

def Dependent {G : Type} [Group G] (a b : G) :=
  ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ a^m = b^n

structure Restrictions (G : Type) [Group G] : Prop where
  rank : ∀ a b : G, Commute a b → Dependent a b
  central : ∀ c a b : G, ¬ IsOfFinOrder c → Commute c a → Commute c b → Commute a b
  torsion : ∀ a b : G, IsOfFinOrder a → IsOfFinOrder b → IsOfFinOrder (a*b) →
    IsOfFinOrder (a*b*(b*a)⁻¹)

section General

variable {G H : Type} [Group G] [Group H] {a b : G}

theorem dependent_iff (f : G →* H) (h : Function.Injective f) :
    Dependent (f a) (f b) ↔ Dependent a b := by
  simp only [Dependent,← map_zpow,h.eq_iff]

theorem Restrictions.sub (t : Restrictions H) (f : G →* H) (h : Function.Injective f) :
    Restrictions G := by
  constructor
  · intro a b r
    exact (dependent_iff f h).mp (t.rank _ _ (r.map f))
  · intro c a b n u v
    exact Commute.of_map h (t.central _ _ _ (fun k => n ((finite_conj f h c).mp k))
      (u.map f) (v.map f))
  intro a b p q r
  have i := (finite_conj f h _).mpr r
  rw [map_mul] at i
  have k := t.torsion _ _ ((finite_conj f h _).mpr p) ((finite_conj f h _).mpr q) i
  apply (finite_conj f h _).mp
  rwa [map_mul,map_inv,map_mul,map_mul]

theorem finite_dependent (p : IsOfFinOrder a) (b : G) : Dependent a b := by
  obtain ⟨m,h,u⟩ := isOfFinOrder_iff_zpow_eq_one.mp p
  exact ⟨m,0,.inl h,by rw [u,zpow_zero]⟩

theorem finite_restrictions (G : Type) [Group G] [Finite G] : Restrictions G := by
  have f (a : G) : IsOfFinOrder a :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card G,Nat.card_pos,pow_card_eq_one'⟩
  exact ⟨fun a b _ => finite_dependent (f a) b,fun c _ _ n => (n (f c)).elim,
    fun _ _ _ _ _ => f _⟩

end General

theorem Runs.dependent (r : Runs i j x) (h : j ≠ i) (t : Commute x y) : Dependent x y := by
  by_cases n : y = 1
  · exact ⟨0,1,.inr one_ne_zero,by rw [n,one_zpow,zpow_zero]⟩
  rcases r.directed h t n with s|s
  · exact ⟨len y,len x,.inl (by exact_mod_cast s.positive.ne'),
      by rw [zpow_natCast,zpow_natCast];exact r.common s h t⟩
  exact ⟨len y⁻¹,-(len x : ℤ),.inl (by exact_mod_cast s.positive.ne'),
    by rw [zpow_natCast,zpow_neg,zpow_natCast,← inv_pow];exact r.common s h t.inv_right⟩

theorem central_letter {a : F i} (h : a ≠ 1) (t : Commute (of a) x) :
    ∃ b : F i, x = of b := by
  apply isolated (b := a) h
  rw [MulAut.conj_apply,← t.eq,mul_inv_cancel_right]

theorem rank_product (h : ∀ i, Restrictions (F i)) (t : Commute x y) : Dependent x y := by
  by_cases v : x = 1
  · exact finite_dependent (v.symm ▸ IsOfFinOrder.one) y
  obtain ⟨c,p⟩ := reduce v
  let e := MulAut.conj c
  apply (dependent_iff e.toMonoidHom e.injective).mp
  change Dependent (MulAut.conj c x) (MulAut.conj c y)
  have f := t.map (MulAut.conj c)
  rcases p with ⟨i,a,r,d⟩|⟨i,j,k,r⟩
  · rw [d] at f ⊢
    obtain ⟨b,w⟩ := central_letter r f
    rw [w] at f ⊢
    exact (dependent_iff of (of_injective i)).mpr ((h i).rank _ _ (Commute.of_map
      (of_injective i) f))
  exact r.dependent k f

theorem central_product (h : ∀ i, Restrictions (F i))
    (p : ¬ IsOfFinOrder z) (u : Commute z x) (v : Commute z y) : Commute x y := by
  obtain ⟨c,r⟩ := reduce (show z ≠ 1 by rintro rfl;exact p IsOfFinOrder.one)
  have f := u.map (MulAut.conj c)
  have g := v.map (MulAut.conj c)
  apply Commute.of_map (MulAut.conj c).injective
  rcases r with ⟨i,a,m,d⟩|⟨i,j,k,r⟩
  · rw [d] at f g
    obtain ⟨b,w⟩ := central_letter m f
    obtain ⟨l,s⟩ := central_letter m g
    rw [w] at f ⊢
    rw [s] at g ⊢
    have q : ¬ IsOfFinOrder a := by
      intro t
      apply p
      rw [← finite_move _ c,d]
      exact (finite_conj of (of_injective i) _).mpr t
    exact ((h i).central a b l q (Commute.of_map (of_injective i) f)
      (Commute.of_map (of_injective i) g)).map of
  exact r.abelian k f g

theorem torsion_product (h : ∀ i, Restrictions (F i))
    (p : IsOfFinOrder x) (q : IsOfFinOrder y) (r : IsOfFinOrder (x*y)) :
    IsOfFinOrder (x*y*(y*x)⁻¹) := by
  by_cases e : x = 1
  · rw [e,one_mul,mul_one,mul_inv_cancel];exact IsOfFinOrder.one
  by_cases f : y = 1
  · rw [f,one_mul,mul_one,mul_inv_cancel];exact IsOfFinOrder.one
  obtain ⟨c,i,a,b,rfl,rfl⟩ := common_factor e f p q r
  let k := (MulAut.conj c).toMonoidHom.comp (of : F i →* CoprodI F)
  have l := finite_conj k ((MulAut.conj c).injective.comp (of_injective i))
  have s := (h i).torsion a b ((l a).mp p) ((l b).mp q) ((l _).mp (by rw [map_mul];exact r))
  have u := (l _).mpr s
  rw [map_mul,map_inv,map_mul,map_mul] at u
  exact u

theorem free_restrictions (h : ∀ i, Restrictions (F i)) : Restrictions (CoprodI F) :=
  ⟨fun _ _ => rank_product h,fun _ _ _ => central_product h,fun _ _ => torsion_product h⟩

end Jones.Arborescent.Pillow.Geometry.Reduced
