import Proofs.ConwayCollar

/-!
# An explicit isotopy from an affine shear to a supported half twist

A point in the fundamental strip is (u,v), 0 ≤ u ≤ 1 and v modulo
two. At either boundary circle also identify v with -v. Work over
arbitrary ordered rings. Joint Lipschitz estimates for the forward
and inverse lifts supply continuity over the reals.
-/
namespace Jones.Arborescent.Pillow.Strip
open Lean.Grind Lean.Grind.OrderedRing Std
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

def interval (u : R) := 0 ≤ u ∧ u ≤ 1
def rho (u : R) : R :=
  if 3*u ≤ 1 then 0 else if 2 ≤ 3*u then 1 else 3*u-1
def slide (t u : R) := (1-t)*u + t*rho u

theorem ends (t : R) : slide t 0 = 0 ∧ slide t 1 = 1 := by
  unfold slide rho
  split <;> grind

theorem range (u : R) : interval (rho u) := by
  unfold interval rho
  split <;> grind

theorem slope {u v : R} (h : u ≤ v) :
    0 ≤ rho v-rho u ∧ rho v-rho u ≤ 3*(v-u) := by
  unfold rho
  split <;> split <;> grind

theorem along {t u v : R} (it : interval t) (h : u ≤ v) :
    0 ≤ slide t v - slide t u ∧ slide t v - slide t u ≤ 3*(v-u) := by
  obtain ⟨a,b⟩ := slope h
  have := mul_nonneg it.1 a
  have := mul_nonneg (show 0 ≤ 1-t by have := it.2; grind) (show 0 ≤ v-u by grind)
  have := mul_nonneg it.1 (show 0 ≤ 3*(v-u)-(rho v-rho u) by grind)
  unfold slide
  grind

/-- Coordinatewise sup-norm control. -/
def close (x y r : R) := -r ≤ x-y ∧ x-y ≤ r

theorem lipschitz {u v t s r : R} (it : interval t) (iv : interval v)
    (huv : close u v r) (hts : close t s r) :
    close (slide t u) (slide s v) (4*r) := by
  have d : close (slide t u) (slide t v) (3*r) := by
    unfold close at *
    by_cases h : u ≤ v
    · have := along it h; grind
    have := along it (show v ≤ u by grind)
    grind
  have time : close (slide t v) (slide s v) r := by
    obtain ⟨a,b⟩ := range v
    unfold close at hts
    unfold interval at iv
    have := mul_nonneg (show 0 ≤ 1+(rho v-v) by grind) (show 0 ≤ r+(t-s) by grind)
    have := mul_nonneg (show 0 ≤ 1-(rho v-v) by grind) (show 0 ≤ r-(t-s) by grind)
    have := mul_nonneg (show 0 ≤ 1+(rho v-v) by grind) (show 0 ≤ r-(t-s) by grind)
    have := mul_nonneg (show 0 ≤ 1-(rho v-v) by grind) (show 0 ≤ r+(t-s) by grind)
    unfold close slide; grind
  unfold close at *
  grind

/-- Both signs at once. The minus sign gives the inverse. -/
def shiftY (inv : Bool) (t : R) (z : Pt R) : Pt R :=
  (z.1,if inv then z.2-slide t z.1 else z.2+slide t z.1)

theorem uniform (inv : Bool) {x y : Pt R} {t s r : R}
    (it : interval t) (iy : interval y.1) (a : close t s r)
    (b : close x.1 y.1 r) (c : close x.2 y.2 r) :
    close (shiftY inv t x).1 (shiftY inv s y).1 (5*r) ∧
    close (shiftY inv t x).2 (shiftY inv s y).2 (5*r) := by
  have := lipschitz it iy b a
  unfold close at *
  unfold shiftY
  split <;> grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem inverse (inv : Bool) (t : R) (z : Pt R) :
    shiftY (!inv) t (shiftY inv t z) = z := by
  obtain ⟨u,v⟩ := z
  cases inv <;> simp only [shiftY,Prod.mk.injEq] <;> grind

/-- The extra reflection is available precisely on the two ends of
the strip. The first coordinates of related points coincide. -/
def Seam (x y : Pt R) := x.1 = y.1 ∧ ∃ k : Int,
   x.2 = y.2 + 2*(k:R) ∨ ((x.1 = 0 ∨ x.1 = 1) ∧ x.2 = -y.2 + 2*(k:R))

theorem respects (inv : Bool) (t : R) {x y : Pt R} (h : Seam x y) :
    Seam (shiftY inv t x) (shiftY inv t y) := by
  obtain ⟨e,k,h|⟨z,h⟩⟩ := h
  · exact ⟨e,k,Or.inl (by simp only [shiftY,e,h]; split <;> grind)⟩
  rcases z with z|z
  · exact ⟨e,k,Or.inr ⟨Or.inl z,by simp only [shiftY,← e,z,(ends t).1,h]; split <;> grind⟩⟩
  cases inv
  · exact ⟨e,k+1,Or.inr ⟨Or.inr z,by simp [shiftY,← e,z,(ends t).2,h]; grind⟩⟩
  · exact ⟨e,k-1,Or.inr ⟨Or.inr z,by simp [shiftY,← e,z,(ends t).2,h]; grind⟩⟩

theorem initial (z : Pt R) : shiftY false 0 z = affine ⟨M.twist 1,⟨0,0⟩⟩ z := by
  simp only [shiftY,affine,linear,M.twist,shift,slide,Prod.mk.injEq]; grind

theorem fixed_ends (inv : Bool) (t : R) (z : Pt R) (h : z.1 = 0 ∨ z.1 = 1) :
    shiftY inv t z = shiftY inv 0 z := by
  rcases h with h|h <;> simp only [shiftY,h,(ends t).1,(ends t).2,(ends (0:R)).1,(ends (0:R)).2]

theorem supported (z : Pt R) :
    (3*z.1 ≤ 1 → shiftY false 1 z = z) ∧
    (2 ≤ 3*z.1 → shiftY false 1 z = (z.1,z.2+1)) ∧
    (1 ≤ 3*z.1 → 3*z.1 ≤ 2 → shiftY false 1 z = (z.1,z.2+(3*z.1-1))) := by
  obtain ⟨u,v⟩ := z
  simp only [shiftY,slide,rho,Prod.mk.injEq]
  grind

/-- At every time, the left-hand twist is the reflected inverse.
Thus an inserted opposite pair cancels throughout the deformation. -/
def left (t : R) (z : Pt R) := J (shiftY true t (J z))

theorem left_start (z : Pt R) : left 0 z = affine (Collar.mk 1 0).input z := by
  rw [(formula _ _).1]
  simp only [left,J,shiftY,slide,Prod.mk.injEq]; grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem cancel (t : R) (z : Pt R) :
    left t (J (shiftY false t z)) = J z := by
  have a (x : Pt R) : J (J x) = x := by
    obtain ⟨u,v⟩ := x
    simp only [J,Prod.mk.injEq]; grind
  unfold left
  rw [a,show shiftY true t (shiftY false t z) = z from inverse false t z]

/- The strip relation is exactly the restriction of the global
period-and-reflection relation. -/
omit [DecidableLE R] in
theorem seams {x y : Pt R} (a : interval x.1) (b : interval y.1) :
    Deck x y ↔ Seam x y := by
  unfold interval at a b
  constructor
  · rintro ⟨k,e|e⟩
    · have h : x.1 = y.1+2*(k.q:R) := congrArg Prod.fst e
      have l := lt_of_intCast_lt_intCast (R := R) (-1) k.q (by grind)
      have u := lt_of_intCast_lt_intCast (R := R) k.q 1 (by grind)
      have : k.q = 0 := by omega
      exact ⟨by rw [this] at h; grind,k.p,Or.inl (congrArg Prod.snd e)⟩
    · have h : x.1 = -y.1+2*(k.q:R) := congrArg Prod.fst e
      have l := le_of_intCast_le_intCast (R := R) 0 k.q (by grind)
      have u := le_of_intCast_le_intCast (R := R) k.q 1 (by grind)
      have ends : x.1 = y.1 ∧ (x.1 = 0 ∨ x.1 = 1) := by
        rcases (show k.q = 0 ∨ k.q = 1 by omega) with f|f <;> rw [f] at h <;> grind
      exact ⟨ends.1,k.p,Or.inr ⟨ends.2,congrArg Prod.snd e⟩⟩
  · rintro ⟨e,k,h|⟨z,h⟩⟩
    · exact ⟨⟨0,k⟩,Or.inl (Prod.ext (by simp only [period]; grind) h)⟩
    rcases z with t|t
    · exact ⟨⟨0,k⟩,Or.inr (Prod.ext (by simp only [period,neg]; grind) h)⟩
    · exact ⟨⟨1,k⟩,Or.inr (Prod.ext (by simp only [period,neg]; grind) h)⟩

/-- On the real line choose k = floor(u/2). -/
def Periods (R : Type) [CommRing R] [LE R] :=
  ∀ u : R, ∃ k : Int, 0 ≤ u-2*(k:R) ∧ u-2*(k:R) ≤ 2

omit [DecidableLE R] in
theorem cover (F : Periods R) (z : Pt R) : ∃ w : Pt R, interval w.1 ∧ Deck w z := by
  obtain ⟨k,l,u⟩ := F z.1
  by_cases a : z.1-2*(k:R) ≤ 1
  · exact ⟨(z.1-2*(k:R),z.2),⟨l,a⟩,⟨-k,0⟩,Or.inl (by simp only [period,Prod.mk.injEq]; grind)⟩
  refine ⟨(2-(z.1-2*(k:R)),-z.2),⟨?_,?_⟩,⟨k+1,0⟩,Or.inr ?_⟩
  all_goals simp only [period,neg,Prod.mk.injEq] <;> grind

section DeckLaws
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

theorem symm {x y : Pt R} (h : Deck x y) : Deck y x := by
  rcases h with ⟨k,rfl|rfl⟩
  · exact ⟨⟨-k.q,-k.p⟩,Or.inl (Prod.ext (by simp only [period]; grind)
      (by simp only [period]; grind))⟩
  exact ⟨k,Or.inr (Prod.ext (by simp only [period,neg]; grind) (by simp only [period,neg]; grind))⟩

theorem trans {x y z : Pt R} (p : Deck x y) (q : Deck y z) : Deck x z := by
  rcases p with ⟨k,rfl|rfl⟩ <;> rcases q with ⟨m,rfl|rfl⟩
  · exact ⟨M.plus k m,Or.inl (by simp only [M.plus,period,Prod.mk.injEq]; grind)⟩
  · exact ⟨M.plus k m,Or.inr (by simp only [M.plus,period,Prod.mk.injEq]; grind)⟩
  · exact ⟨⟨k.q-m.q,k.p-m.p⟩,Or.inr (by simp only [period,neg,Prod.mk.injEq]; grind)⟩
  · exact ⟨⟨k.q-m.q,k.p-m.p⟩,Or.inl (by simp only [period,neg,Prod.mk.injEq]; grind)⟩
end DeckLaws

noncomputable def rep (F : Periods R) (z : Pt R) := Classical.choose (cover F z)

omit [DecidableLE R] in
theorem represents (F : Periods R) (z : Pt R) :
    interval (rep F z).1 ∧ Deck (rep F z) z :=
  Classical.choose_spec (cover F z)

noncomputable def twist (F : Periods R) (inv : Bool) (t : R) : Sphere R → Sphere R :=
  Quot.lift (fun z => proj (shiftY inv t (rep F z))) (by
    intro x y h
    obtain ⟨ix,ex⟩ := represents F x
    obtain ⟨iy,ey⟩ := represents F y
    have d := (seams ix iy).mp (trans ex (trans h (symm ey)))
    exact Quot.sound ((seams (x := shiftY inv t (rep F x)) (y := shiftY inv t (rep F y))
      ix iy).mpr (respects inv t d)))

theorem descend (F : Periods R) (inv : Bool) (t : R) (z : Pt R) (u : interval z.1) :
    twist F inv t (proj z) = proj (shiftY inv t z) := by
  obtain ⟨i,e⟩ := represents F z
  exact Quot.sound ((seams (x := shiftY inv t (rep F z)) (y := shiftY inv t z) i u).mpr
    (respects inv t ((seams i u).mp e)))

omit [DecidableLE R] in
theorem onto (F : Periods R) (x : Sphere R) :
    ∃ z : Pt R, interval z.1 ∧ proj z = x := by
  induction x using Quot.inductionOn with
  | _ y =>
    obtain ⟨z,i,e⟩ := cover F y
    exact ⟨z,i,Quot.sound e⟩

theorem reversible (F : Periods R) (inv : Bool) (t : R) (x : Sphere R) :
    twist F (!inv) t (twist F inv t x) = x := by
  obtain ⟨z,i,rfl⟩ := onto F x
  rw [descend F inv t z i,descend F (!inv) t (shiftY inv t z) i,inverse]

theorem start (F : Periods R) :
    twist F false 0 = onSphere ⟨M.twist 1,⟨0,0⟩⟩ := by
  funext x
  obtain ⟨z,i,rfl⟩ := onto F x
  rw [descend F false 0 z i,initial]
  rfl

end Jones.Arborescent.Pillow.Strip
