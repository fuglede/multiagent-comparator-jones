import ArborescentTopology.HandFibers

/-!
# Multiplying the two boundary counts in an annular sum
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.FiveLetter

open Equiv Perm

open Direct

variable {G : Type} [Group G] {b : Bool} {u v m l : G} {s : A5}

variable {X Y : Type}

def score (f : X → A5) (s : A5) (r : ℤ) := (Nat.card {x // f x = s^r} : ℤ)

theorem score_congr (e : X ≃ Y) {f : X → A5} {g : Y → A5} (h : ∀ x, f x = g (e x)) :
    score f s = score g s := by
  funext r
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquiv e fun x => by rw [h]))

theorem score_empty (t : Full s) : score (fun _ : Unit => (1:A5)) s = delta := by
  funext r
  have v : s^r = 1 ↔ 5 ∣ r := by rw [← orderOf_dvd_iff_zpow_eq_one,t.order];rfl
  by_cases a : 5 ∣ r
  · have : Nonempty {x : Unit // (1:A5) = s^r} := ⟨(),(v.mpr a).symm⟩
    rw [score,Nat.card_unique,delta,ite_eq_left a,Int.natCast_one]
  have z : IsEmpty {x : Unit // (1:A5) = s^r} := ⟨fun x => a (v.mp x.prop.symm)⟩
  rw [score,Nat.card_eq_zero.mpr (.inl z),delta,ite_eq_right a,Int.natCast_zero]

theorem hand_finite (k : HandBasis b u v m l) (s : A5) : Finite (Fix m s) :=
  Finite.of_injective (fun f : Fix m s => f.val u) (fun _ _ h => hand_unique k h)

theorem hand_exponent (b : Bool) (s : A5) : handed b s = s ^ Extremal.handSign b := by
  cases b <;> simp [handed,Extremal.handSign]

theorem combine_score [Finite Y] (a : Full s) (k : HandBasis b u v m l) (g : Y → A5) :
    score (fun p : Fix m s × Y => g p.2 * Long l p.1) s =
      step (Extremal.handSign b) (score g s) := by
  classical
  have := hand_finite k s
  funext r
  let d := Extremal.handSign b
  let P (p : Fix m s × Y) := g p.2 * Long l p.1 = s^r
  let Q (p : {p // P p}) := Long l p.val.1 = 1
  obtain ⟨f,w,j⟩ := hand_cyclic k a
  let e : {y // g y = s^r} ≃ {p // Q p} :=
    Equiv.ofBijective (fun y => ⟨⟨(f,y.val),by change g _ * Long l f = _;rw [w,mul_one,y.prop]⟩,w⟩) (by
      constructor
      · intro x y h
        exact Subtype.ext (congrArg (fun p => p.val.val.2) h)
      rintro ⟨⟨⟨x,y⟩,h⟩,v⟩
      change Long l x = 1 at v
      change g y * Long l x = s^r at h
      rw [v,mul_one] at h
      exact ⟨⟨y,h⟩,Subtype.ext (Subtype.ext (Prod.ext (j x v).symm rfl))⟩)
  have i (x : Fix m s) (h : Long l x ≠ 1) (y) : P (x,y) ↔ g y = s^(r-d) := by
    change g y * Long l x = _ ↔ _
    rw [(hand_nonzero k x h).2,hand_exponent,zpow_sub,eq_mul_inv_iff_mul_eq]
  let q : ({x : Fix m s // Long l x ≠ 1} × {y // g y = s^(r-d)}) ≃ {p // ¬Q p} :=
    Equiv.ofBijective (fun z =>
      ⟨⟨(z.1.val,z.2.val),(i _ z.1.prop _).mpr z.2.prop⟩,z.1.prop⟩) (by
      constructor
      · intro x y h
        have h' := congrArg (fun p => p.val.val) h
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))
      rintro ⟨⟨⟨x,y⟩,h⟩,v⟩
      exact ⟨⟨⟨x,v⟩,⟨y,(i _ v y).mp h⟩⟩,rfl⟩)
  have t := (Equiv.sumCongr e q).trans (Equiv.sumCompl Q)
  rw [step_apply]
  change (Nat.card {p // P p} : ℤ) = _
  rw [← Nat.card_congr t,Nat.card_sum,Nat.card_prod,hand_count k a,Nat.cast_add,Nat.cast_mul]
  rfl

theorem single_score (a : Full s) (k : HandBasis b u v m l) :
    score (Long l (m := m) (a := s)) s = step (Extremal.handSign b) delta := by
  rw [← score_empty a,← combine_score a k]
  exact score_congr (Equiv.prodUnique _ Unit).symm (by intro x;exact (one_mul _).symm)

end Jones.Arborescent.Pillow.Geometry.FiveLetter
