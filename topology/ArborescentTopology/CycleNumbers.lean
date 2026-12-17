import ArborescentTopology.ThreeDistinct

/-!
# Counting labelled five-cycles with a chosen initial letter
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.FiveLetter

open Equiv Perm

theorem order_sym : Nat.card (Perm Letter) = 120 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin];rfl

theorem order_alt : Nat.card A5 = 60 := by
  have t := (Perm.sign (α := Letter)).ker.card_mul_index
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr (sign_surjective _),
    Subgroup.card_top,show Nat.card ℤˣ = 2 by rw [Nat.card_eq_fintype_card];decide,
    order_sym] at t
  change Nat.card A5 * 2 = 120 at t
  omega

def pointed (g : Perm Letter) : Cycles × Letter :=
  (⟨relabel g exampleCycle,by rw [← map_pow,example_full.1,map_one],
    (relabel g).map_ne_one_iff.mpr example_full.2⟩,g 0)

theorem pointed_bijective : Function.Bijective pointed := by
  constructor
  · intro g h e
    have a : MulAut.conj g exampleCycle.val = MulAut.conj h exampleCycle.val :=
      congrArg (fun t => t.1.val.val) e
    have b : g 0 = h 0 := congrArg Prod.snd e
    have r (f : Perm Letter) (k : ℤ) :
        f ((exampleCycle.val ^ k) 0) = (MulAut.conj f exampleCycle.val ^ k) (f 0) := by
      rw [← map_zpow,MulAut.conj_apply,Perm.mul_apply,Perm.mul_apply]
      simp
    apply Perm.ext
    intro i
    obtain ⟨k,rfl⟩ := example_full.transitive 0 i
    rw [r,r h,a,b]
  rintro ⟨s,i⟩
  obtain ⟨g,e⟩ := example_full.conj s.prop
  obtain ⟨k,d⟩ := s.prop.transitive (g 0) i
  refine ⟨s.val.val ^ k * g,Prod.ext (Subtype.ext (Subtype.ext ?_)) d⟩
  change (s.val.val ^ k * g) * exampleCycle.val * (s.val.val ^ k * g)⁻¹ = s.val.val
  rw [mul_inv_rev, mul_assoc (s.val.val ^ k) g, ← mul_assoc, mul_assoc (s.val.val ^ k),
    e, (Commute.self_zpow _ k).symm.eq,mul_assoc,mul_inv_cancel, mul_one]

theorem cycle_count : Nat.card Cycles = 24 := by
  have t := Nat.card_congr (Equiv.ofBijective pointed pointed_bijective)
  rw [order_sym,Nat.card_prod,Nat.card_fin] at t
  omega

theorem scale_lower : 120 ≤ scale := by
  have c := Nat.le_of_dvd choices_pos choices_dvd
  rw [scale,cycle_count]
  omega

end Jones.Arborescent.Pillow.Geometry.FiveLetter
