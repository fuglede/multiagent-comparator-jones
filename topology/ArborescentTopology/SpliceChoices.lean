import ArborescentTopology.FillingChoices

/-!
# The two splice equations force either triviality or a common five-cycle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.FiveLetter

open Equiv Perm

open Direct

variable {G H : Type} [Group G] [Group H] {u v M L : H} {m l : G}

abbrev Sync (m l : G) (M L : H) :=
  {z : (G →* A5) × (H →* A5) // z.1 l = z.2 M ∧ z.1 m = z.2 L}

theorem trivial_sync (a : ∀ f : Fix m 1, f.val = 1) (k : HandBasis false u v M L)
    (z : Sync m l M L) (e : z.val.1 m = 1) : z.val = (1,1) := by
  have t : z.val.1 = 1 := a ⟨_,e⟩
  have h : z.val.2 M = 1 := z.prop.1.symm.trans (by rw [t];rfl)
  exact Prod.ext t (hand_one k ⟨_,h⟩)

theorem nonzero_sync (k : HandBasis false u v M L) (z : Sync m l M L) (h : z.val.1 m ≠ 1) :
    Full (z.val.2 M) ∧ z.val.1 m = z.val.2 M := by
  let f : Fix M (z.val.2 M) := ⟨z.val.2,rfl⟩
  have e : z.val.1 m = Long L f := z.prop.2
  obtain ⟨a,b⟩ := hand_nonzero k f (fun w => h (e.trans w))
  exact ⟨a,e.trans b⟩

abbrev Cycles := {s : A5 // Full s}

abbrev ChoicesAt (m l : G) (M L : H) (s : Cycles) :=
  {f : Fix m s.val // Long l f = s.val} × {g : Fix M s.val // Long L g ≠ 1}

def match_choices (m l : G) (k : HandBasis false u v M L) :
    {z : Sync m l M L // z.val.1 m ≠ 1} ≃ Σ s, ChoicesAt m l M L s := by
  let t (z : {z : Sync m l M L // z.val.1 m ≠ 1}) : Σ s, ChoicesAt m l M L s :=
    ⟨⟨z.val.val.2 M,(nonzero_sync k _ z.prop).1⟩,
      ⟨⟨z.val.val.1,(nonzero_sync k _ z.prop).2⟩,z.val.prop.1⟩,
      ⟨⟨z.val.val.2,rfl⟩,fun e => z.prop (z.val.prop.2.trans e)⟩⟩
  apply Equiv.ofBijective t
  constructor
  · intro x y e
    exact Subtype.ext (Subtype.ext (congrArg (fun z => (z.2.1.val.val,z.2.2.val.val)) e))
  rintro ⟨⟨s,a⟩,⟨⟨f,b⟩,c⟩,⟨⟨g,d⟩,e⟩⟩
  change g M = s at d
  subst s
  have r : g L = g M := (hand_nonzero k ⟨g,rfl⟩ e).2
  exact ⟨⟨⟨(f,g),c,b.trans r.symm⟩,fun t => a.2 (b.symm.trans t)⟩,rfl⟩

def scale := (Nat.card Cycles:ℤ) * choices

theorem scale_pos : 0 < scale := by
  have : Nonempty Cycles := ⟨exampleCycle,example_full⟩
  have k : 0 < Nat.card Cycles := Nat.card_pos
  have := choices_pos
  unfold scale
  positivity

theorem splice_count (k : HandBasis false u v M L) (a : ∀ f : Fix m 1, f.val = 1)
    {F : Scores} (b : ∀ s, Full s →
      Finite (Fix m s) ∧ score (Long l (m := m) (a := s)) s = F) :
    (Nat.card (Sync m l M L):ℤ) = 1 + scale * F 1 := by
  classical
  let P (z : Sync m l M L) := z.val.1 m = 1
  let c : Sync m l M L := ⟨(1,1),rfl,rfl⟩
  have : Nonempty {z // P z} := ⟨c,rfl⟩
  have : Subsingleton {z // P z} := ⟨fun x y => Subtype.ext (Subtype.ext
    ((trivial_sync a k x.val x.prop).trans (trivial_sync a k y.val y.prop).symm))⟩
  have fin (s : Cycles) : Finite (ChoicesAt m l M L s) := by
    have := (b _ s.prop).1
    have := hand_finite k s.val
    infer_instance
  let e := match_choices m l k
  have : Finite {z // ¬P z} := Finite.of_equiv _ e.symm
  have h (s : Cycles) : (Nat.card (ChoicesAt m l M L s):ℤ) = F 1 * choices := by
    have r := congrFun (b _ s.prop).2 (1:ℤ)
    rw [score,zpow_one] at r
    rw [ChoicesAt,Nat.card_prod,hand_count k s.prop,Nat.cast_mul,r]
  let := Fintype.ofFinite Cycles
  rw [← Nat.card_congr (Equiv.sumCompl P),Nat.card_sum,Nat.card_unique,
    Nat.card_congr e,Nat.card_sigma,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
  unfold scale
  ring

end Jones.Arborescent.Pillow.Geometry.FiveLetter
