import ArborescentTopology.Alternating

/-!
# A criterion for the new peripheral torus to inject after an annular sum
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Monoid

variable {A B : Type} [Group A] [Group B]

/-- The angular generator has infinite order, and the transverse
generator lies outside its cyclic subgroup. -/
structure Independent (x a : A) : Prop where
  infinite : ∀ k : ℤ, a ^ k = 1 → k = 0
  outside : ∀ k : ℤ, x ≠ a ^ k

theorem Independent.embeds {x a : A} (p : Independent x a) :
    Function.Injective (zpowersHom A a) := by
  apply (injective_iff_map_eq_one _).mpr
  intro k e
  exact congrArg Multiplicative.ofAdd (p.infinite k.toAdd e)

theorem alternating_test {x a : A} {y b : B} (p : Independent x a) (q : Independent y b) :
    ∃ (L : Type) (_ : Group L) (u : A →* L) (v : B →* L),
      u a = v b ∧ ∀ i j : ℤ, (v y * u x)^i * u a ^ j = 1 → i = 0 ∧ j = 0 := by
  let φ : ∀ i, Multiplicative ℤ →* pairGroup A B i := by
    rintro (_|_)
    · exact zpowersHom A a
    exact zpowersHom B b
  have t : ∀ i : Bool, Function.Injective (φ i) := by
    rintro (_|_)
    · exact p.embeds
    exact q.embeds
  let u : A →* PushoutI φ := PushoutI.of (φ := φ) false
  let v : B →* PushoutI φ := PushoutI.of (φ := φ) true
  let one : Multiplicative ℤ := .ofAdd 1
  have c : u a = PushoutI.base φ one := by
    rw [← PushoutI.of_apply_eq_base φ false]
    exact congrArg u (zpow_one a).symm
  have d : v b = PushoutI.base φ one := by
    rw [← PushoutI.of_apply_eq_base φ true]
    exact congrArg v (zpow_one b).symm
  have l : x ∉ (φ false).range := by
    rintro ⟨k,e⟩
    exact p.outside k.toAdd e.symm
  have r : y ∉ (φ true).range := by
    rintro ⟨k,e⟩
    exact q.outside k.toAdd e.symm
  refine ⟨_,_,u,v,c.trans d.symm,?_⟩
  intro i j h
  have e : (v y * u x)^i ∈ (PushoutI.base φ).range := by
    rw [eq_inv_of_mul_eq_one_left h,c]
    exact (PushoutI.base φ).range.inv_mem ((PushoutI.base φ).range.zpow_mem ⟨one,rfl⟩ _)
  have f := alternating_power t l r e
  rw [f,zpow_zero,one_mul,← map_zpow,← map_one u] at h
  exact ⟨f,p.infinite _ (PushoutI.of_injective t false h)⟩

attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [T2Space X] [T2Space Y] {D E : Set Ball}
    {C : TangleCover X D} {F : TangleCover Y E}

theorem independent_sum (s : Periods.LocalExtension X) (t : Periods.LocalExtension Y)
    (p : Independent (across C true) (around C true))
    (q : Independent (across F false) (around F false)) :
    Injects (horizontal_sum C F).embedding.continuous := by
  obtain ⟨L,_,u,v,e,k⟩ := alternating_test p q
  obtain ⟨w,l,r⟩ := annular_representation s t u v e
  apply port_injective
  apply (injective_iff_map_eq_one _).mpr
  intro z h
  obtain ⟨i,j,rfl⟩ := torus_word false z
  rw [map_mul,map_zpow,map_zpow] at h
  change across _ false ^ i * around _ false ^ j = 1 at h
  have b := congrArg w h
  rw [map_mul,map_zpow,map_zpow,map_one,l,r] at b
  obtain ⟨rfl,rfl⟩ := k i j b
  simp

end Jones.Arborescent.Pillow.Geometry.Holonomy
