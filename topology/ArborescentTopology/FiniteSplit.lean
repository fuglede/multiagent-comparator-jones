import ArborescentTopology.LevelGroups

/-!
# A vertical splitting with finite group has a simply connected side
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Monoid Patch
attribute [local instance] Branched.two_pos

def FiniteLoops (X : Type) [TopologicalSpace X] := ∀ x : X, Finite (FundamentalGroup X x)

theorem alternating_free {A B : Type} [Group A] [Group B] {x : A} {y : B}
    (a : x ≠ 1) (b : y ≠ 1) :
    ∃ (L : Type) (_ : Group L) (u : A →* L) (v : B →* L),
      ∀ n : ℕ, (v y * u x)^n = 1 → n = 0 := by
  let φ : ∀ i, Unit →* pairGroup A B i := fun _ => 1
  have t : ∀ i : Bool, Function.Injective (φ i) := fun _ _ _ _ => Subsingleton.elim _ _
  have l : x ∉ (φ false).range := by
    rintro ⟨_,e⟩
    exact a e.symm
  have r : y ∉ (φ true).range := by
    rintro ⟨_,e⟩
    exact b e.symm
  refine ⟨PushoutI φ,_,PushoutI.of (φ := φ) false,PushoutI.of (φ := φ) true,?_⟩
  intro n h
  have e := alternating_power t l r (k := n) (by
    rw [zpow_natCast]
    exact (congrArg (fun z => z ∈ (PushoutI.base φ).range) h).mpr (Subgroup.one_mem _))
  exact_mod_cast e

theorem finite_order {G H : Type} [Group G] [Group H] [Finite G] (f : G →* H) {x : H}
    (a : x ∈ f.range) : ∃ n : ℕ, 0 < n ∧ x^n = 1 := by
  obtain ⟨g,rfl⟩ := a
  exact ⟨Nat.card G,Nat.card_pos,by rw [← map_pow,pow_card_eq_one',map_one]⟩

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y] [T2Space Z]
    {A B D : Set Ball} {C : TangleCover X A} {F : TangleCover Y B} {E : TangleCover Z D}

theorem finite_split (s : LocalExtension X) (t : LocalExtension Y) (u : LocalExtension Z)
    (p : Profile E.port ⟨0,1⟩) (k : FiniteLoops (filling (horizontal_sum C F) E).Space) :
    Generated C true ∨ Generated F false := by
  by_contra! h
  obtain ⟨l,r⟩ := h
  unfold Generated at l r
  push Not at l r
  obtain ⟨G,_,a,i,x,j⟩ := l
  obtain ⟨H,_,b,m,y,n⟩ := r
  obtain ⟨L,_,f,g,v⟩ := alternating_free j n
  obtain ⟨c,_,w,d,e⟩ := annular_range s t (f.comp a) (g.comp b)
    (by rw [MonoidHom.comp_apply,MonoidHom.comp_apply,i,m,map_one,map_one])
  obtain ⟨z,l',r'⟩ := cyclic_representation p true (c (across _ false))
  obtain ⟨M,T⟩ := filling_range (cover_extension (attach_match C F) s t tube_extension)
    u c z (by rw [l',zpow_neg,zpow_one,inv_inv]) (by rw [w,MonoidHom.comp_apply,i,map_one,
      r',zpow_zero])
  have h : g (b y) * f (a x) ∈ c.range := c.range.mul_mem (e ⟨y,rfl⟩) (d ⟨x,rfl⟩)
  obtain ⟨q,o⟩ := h
  have := k ((filling (horizontal_sum C F) E).left
    ((filling (horizontal_sum C F) E).l (side false start)))
  obtain ⟨n,w,t⟩ := finite_order M ⟨_,(T q).trans o⟩
  exact w.ne' (v n t)

end Jones.Arborescent.Pillow.Geometry.Holonomy
