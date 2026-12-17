import ArborescentTopology.TwoThreeBasis

/-!
# Boundary images of trefoil representations into the alternating group
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.FiveLetter

open Equiv Perm

open Direct

variable {x y s : A5}

theorem even_commute (a : x^2 = (y^3)⁻¹) (h : x^2 ≠ 1) : Commute x y := by
  have t : Commute (x^2) y := a.symm ▸ ((Commute.refl y).pow_left 3).inv_left
  rcases (powers x).resolve_left h with p|p
  · have e : (x^2)^2 = x := by rw [← pow_mul,show 2*2=3+1 from rfl,pow_succ,p,one_mul]
    exact e ▸ t.pow_left 2
  have e : (x^2)^3 = x := by rw [← pow_mul,show 2*3=5+1 from rfl,pow_succ,p,one_mul]
  exact e ▸ t.pow_left 3

theorem pair_options (t : x^2 = (y^3)⁻¹) (k : y*x = s) :
    x = s^3 ∨ (x^2 = 1 ∧ y^3 = 1) := by
  by_cases a : x^2 = 1
  · exact .inr ⟨a,inv_eq_one.mp (t.symm.trans a)⟩
  left
  rw [← k,(even_commute t a).symm.mul_pow,pow_succ x 2,t,mul_inv_cancel_left]

theorem pair_full (a : Full s) (t : x^2 = (y^3)⁻¹) (k : y*x = s) :
    (x^2)⁻¹ * s^6 = 1 ↔ x = s^3 := by
  refine ⟨fun h => ?_,fun h => by rw [h,← pow_mul,inv_mul_cancel]⟩
  rcases pair_options t k with u|u
  · exact u
  rw [u.1,inv_one,one_mul,a.six] at h
  exact (a.2 h).elim

theorem large {s : A5} (t : s^6 ≠ 1) : Full s := by
  refine ⟨?_,by rintro rfl;exact t (one_pow _)⟩
  rcases powers s with a|a|a
  · exact (t (by rw [show (6:ℕ) = 2*3 from rfl,pow_mul,a,one_pow])).elim
  · exact (t (by rw [show (6:ℕ) = 3*2 from rfl,pow_mul,a,one_pow])).elim
  exact a

theorem handed_full (a : Full s) (b) : Full (handed b s) := by
  cases b
  · exact a
  exact a.inv

theorem handed_full_iff (b) : Full (handed b s) ↔ Full s :=
  ⟨fun h => (handed_twice b s) ▸ handed_full h b,fun h => handed_full h b⟩

variable {G : Type} [Group G] {b : Bool} {u v m l : G}

abbrev Fix (m : G) (a : A5) := {f : G →* A5 // f m = a}

def Long (l : G) {m : G} {a : A5} (f : Fix m a) := f.val l

theorem hand_relations (k : HandBasis b u v m l) (f : Fix m s) :
    f.val u ^ 2 = (f.val v ^ 3)⁻¹ ∧ f.val v * f.val u = handed b s ∧
    Long l f = (f.val u ^ 2)⁻¹ * (handed b s)^6 := by
  have e : f.val v * f.val u = handed b s := by
    have p := congrArg (handed b) ((congrArg f.val k.meridian.symm).trans f.prop)
    rw [handed_map,handed_twice,map_mul] at p
    exact p
  exact ⟨by rw [← map_pow,k.relation,map_inv,map_pow],e,by rw [Long,k.longitude,map_mul,map_inv,
    map_pow,map_pow,map_mul,e]⟩

theorem hand_unique (k : HandBasis b u v m l) {f g : Fix m s} (h : f.val u = g.val u) : f = g := by
  have a := (hand_relations k f).2.1
  rw [h] at a
  exact Subtype.ext (k.ext h (mul_right_cancel (a.trans (hand_relations k g).2.1.symm)))

theorem hand_options (k : HandBasis b u v m l) (f : Fix m s) :
    (f.val u = (handed b s)^3 ∧ Long l f = 1) ∨
    (f.val u ^ 2 = 1 ∧ f.val v ^ 3 = 1 ∧ Long l f = (handed b s)^6) := by
  obtain ⟨a,e,z⟩ := hand_relations k f
  rcases pair_options a e with p|⟨p,q⟩
  · exact .inl ⟨p,by rw [z,p,← pow_mul,inv_mul_cancel]⟩
  exact .inr ⟨p,q,by rw [z,p,inv_one,one_mul]⟩

end Jones.Arborescent.Pillow.Geometry.FiveLetter
