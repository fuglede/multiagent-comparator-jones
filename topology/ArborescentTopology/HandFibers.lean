import ArborescentTopology.HandImages

/-!
# Counting extensions with a prescribed meridian and longitude
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.FiveLetter

open Equiv Perm

open Direct

variable {G : Type} [Group G] {b : Bool} {u v m l : G} {s : A5}

theorem hand_one (k : HandBasis b u v m l) (f : Fix m 1) : f.val = 1 := by
  obtain ⟨a,h,_⟩ := hand_relations k f
  have t : f.val v = (f.val u)⁻¹ := (inv_eq_of_mul_eq_one_left (by simpa [handed] using h)).symm
  rw [t,inv_pow,inv_inv,pow_succ (f.val u) 2] at a
  have e : f.val u = 1 := mul_left_cancel (a.symm.trans (mul_one _).symm)
  exact k.ext e (by rw [t,e,inv_one];rfl)

theorem hand_nonzero (k : HandBasis b u v m l) (f : Fix m s) (h : Long l f ≠ 1) :
    Full s ∧ Long l f = handed b s := by
  have a := (hand_options k f).resolve_left (fun v => h v.2)
  have e := a.2.2
  have r := large (e ▸ h)
  exact ⟨(handed_full_iff _).mp r,e.trans r.six⟩

theorem hand_cyclic (k : HandBasis b u v m l) (a : Full s) :
    ∃! f : Fix m s, Long l f = 1 := by
  let z := handed b s
  have p := handed_full a b
  have eq : (z^3)^2 = (((z^2)⁻¹)^3)⁻¹ := by rw [inv_pow,inv_inv,← pow_mul,← pow_mul]
  obtain ⟨f,r,t⟩ := k.lift _ _ eq
  have h : f m = s := by
    rw [k.meridian,handed_map,map_mul,t,r,pow_succ z 2,inv_mul_cancel_left]
    exact handed_twice b s
  let g : Fix m s := ⟨f,h⟩
  have v (x : Fix m s) : Long l x = 1 ↔ x.val u = z^3 := by
    obtain ⟨c,l,w⟩ := hand_relations k x
    rw [w]
    exact pair_full p c l
  exact ⟨g,(v _).mpr r,fun x d => hand_unique k (((v x).mp d).trans r.symm)⟩

def noncyclic (k : HandBasis b u v m l) (a : Full s) :
    {f : Fix m s // Long l f ≠ 1} ≃ Solutions (handed b s) := by
  let g (f : {f : Fix m s // Long l f ≠ 1}) : Solutions (handed b s) := by
    obtain ⟨h,t,_⟩ := (hand_options k f.val).resolve_left (fun v => f.prop v.2)
    have e := (hand_relations k f.val).2.1
    exact ⟨f.val.val u,h,by rw [← e,mul_assoc,← pow_two,h,mul_one,t]⟩
  refine Equiv.ofBijective g ⟨fun x y h => Subtype.ext (hand_unique k (congrArg Subtype.val h)),?_⟩
  rintro ⟨x,h,t⟩
  let z := handed b s
  obtain ⟨f,d,e⟩ := k.lift x (z*x) (by rw [h,show (z*x)^3 = 1 from t,inv_one])
  have p : f m = s := by
    rw [k.meridian,handed_map,map_mul,d,e,mul_assoc,← pow_two,h,mul_one]
    exact handed_twice b s
  let w : Fix m s := ⟨f,p⟩
  have n : Long l w ≠ 1 := by
    have q := (hand_relations k w).2.2
    rw [q,show w.val u = x from d,h,inv_one,one_mul,(handed_full a b).six]
    exact (handed_full a b).2
  exact ⟨⟨w,n⟩,Subtype.ext d⟩

theorem hand_count (k : HandBasis b u v m l) (a : Full s) :
    Nat.card {f : Fix m s // Long l f ≠ 1} = choices :=
  (Nat.card_congr (noncyclic k a)).trans (choices_full (handed_full a b))

end Jones.Arborescent.Pillow.Geometry.FiveLetter
