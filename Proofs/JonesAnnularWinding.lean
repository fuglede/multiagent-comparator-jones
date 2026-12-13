import Init.Grind

/-!
# Winding around a rotation axis

An integral list of terms c T^i X^k represents the negative normalized
annular bracket with essential weight -(X + X^-1). The test functions
below express Laurent identities coefficientwise by pairing against
arbitrary functions of the exponent. The three inputs are symmetry,
the specialization T = 1, and the lift at T = q^m, X = q modulo p.
For odd winding T is t and m = 2d. For even winding T is q and m = d.
-/

namespace Jones.Annular

structure Term where
  c : Int
  i : Int
  k : Int

def total (l : List Term) (f : Int → Int → Int) : Int :=
  (l.map fun a => a.c * f a.i a.k).sum

def Symmetric (l : List Term) : Prop :=
  ∀ f, total l (fun i k => f i (-k)) = total l f

def Winding (l : List Term) (w : Int) : Prop :=
  ∀ f : Int → Int, total l (fun _ k => f k) = f w + f (-w)

def Lift (l : List Term) (p m : Int) : Prop :=
  ∀ f : Int → Int, p ∣ total l (fun i k => f (m*i+k)) - (f 1 + f (-1))

private theorem replace_dvd {p x y : Int} (dvd : p ∣ x) (eq : x = y) : p ∣ y :=
  eq ▸ dvd

private theorem sum_congr {l : List Term} {p : Int} {f g h : Int → Int → Int}
    (term : ∀ a ∈ l, p ∣ f a.i a.k - g a.i a.k - h a.i a.k) :
    p ∣ total l f - total l g - total l h := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have step := ih (fun b hb => term b (by simp [hb]))
    have extra := Int.dvd_mul_of_dvd_right (b := a.c) (term a (by simp))
    apply replace_dvd (Int.dvd_add extra step)
    simp only [total,List.map_cons,List.sum_cons]
    grind only

private theorem collapse {l : List Term} {p m w : Int}
    (sy : Symmetric l) (wi : Winding l w) (li : Lift l p m)
    (f g h : Int → Int) (same : f 1 + f (-1) = g 1 + g (-1))
    (each : ∀ i k, p ∣ f (m*i+k) - g (m*i + -k) - h k) :
    p ∣ h w + h (-w) := by
  have t := sum_congr (l := l) (p := p) (f := fun i k => f (m*i+k))
    (g := fun i k => g (m*i + -k)) (h := fun _ k => h k)
    (fun a _ => each a.i a.k)
  rw [sy (fun i k => g (m*i+k)),wi h] at t
  have e := Int.dvd_sub (Int.dvd_sub (li f) (li g)) t
  rw [same] at e
  apply replace_dvd e
  omega

private def hit (m k : Int) : Int := if m ∣ k-1 then 1 else 0
private def weight (m : Int) (f : Int → Int) (k : Int) : Int :=
  if m ∣ k-1 then f ((k-1)/m) else 0

private theorem shift (m i k : Int) : m ∣ m*i+k-1 ↔ m ∣ k-1 := by
  rw [Int.add_sub_assoc]
  constructor
  · intro a
    have := Int.dvd_sub a (Int.dvd_mul_right m i)
    rwa [show m*i + (k-1) - m*i = k-1 by omega] at this
  · exact fun a => Int.dvd_add (Int.dvd_mul_right m i) a

private theorem choose_function {p : Int} (prime : p=2 ∨ p%2=1) :
    ∃ f : Int → Int, ∀ i r, p ∣ f (i+r) - f (i-r) - r := by
  rcases prime with rfl|odd
  · have eq (z : Int) : 2 * ((z*(1-z))/2) = z*(1-z) := by
      apply Int.mul_ediv_cancel'
      rcases (show 2 ∣ z ∨ 2 ∣ 1-z by omega) with a|a
      · exact Int.dvd_mul_of_dvd_left a
      · exact Int.dvd_mul_of_dvd_right a
    refine ⟨fun z => z*(1-z)/2,fun i r => ⟨-i*r,?_⟩⟩
    have := eq (i+r)
    have := eq (i-r)
    grind only
  · refine ⟨fun z => (p/2+1)*z,fun i r => ⟨r,?_⟩⟩
    have e : p = 2*(p/2)+1 := by omega
    grind only

private theorem weighted {p m : Int} (f : Int → Int)
    (test : ∀ i r, p ∣ f (i+r) - f (i-r) - r) (big : 2 < m) (i k : Int) :
    p ∣ weight m f (m*i+k) - weight m (fun a => f (-a)) (-(m*i + -k)) -
      weight m id k := by
  rw [show -(m*i + -k) = m*(-i)+k by grind only]
  simp only [weight, shift, id_eq]
  by_cases h : m ∣ k-1
  · have nz : m ≠ 0 := by omega
    simp only [h, ↓reduceIte,Int.add_sub_assoc]
    rw [Int.add_comm (m*i),Int.add_comm (m*(-i)),
        Int.add_mul_ediv_left _ _ nz, Int.add_mul_ediv_left _ _ nz,
        Int.add_comm ((k-1)/m) i,show -((k-1)/m + -i) = i-(k-1)/m by omega]
    exact test i _
  · simp [h]

theorem winding {l : List Term} {p d w : Int}
    (prime : p=2 ∨ p%2=1) (pos : 2 ≤ p) (large : 1 < d)
    (sy : Symmetric l) (wi : Winding l w) (li : Lift l p (2*d)) :
    2*p*d ∣ w-1 ∨ 2*p*d ∣ w+1 := by
  let m := 2*d
  have big : 2 < m := by unfold m; omega
  have no : ¬ m ∣ -2 := by
    intro h
    have e := Int.le_of_dvd (show (0:Int)<2 by decide) (Int.dvd_neg.mp h)
    omega
  have pick : m ∣ w-1 ∨ m ∣ -w-1 := by
    have e := li (hit m)
    have eq : (fun i k => hit m (m*i+k)) = (fun _ k => hit m k) := by
      funext i k; simp only [hit,shift]
    change p ∣ total l (fun i k => hit m (m*i+k)) - _ at e
    rw [eq, wi (hit m)] at e
    by_cases h : m ∣ w-1
    · exact .inl h
    by_cases h' : m ∣ -w-1
    · exact .inr h'
    simp [hit,h,h',no] at e
    have := Int.le_of_dvd (show (0:Int)<1 by decide) (by simpa using e : p ∣ 1)
    omega
  obtain ⟨f,test⟩ := choose_function prime
  have e := collapse sy wi li (weight m f) (fun x => weight m (fun a => f (-a)) (-x))
    (weight m id) (by simp [weight,no,Int.add_comm]) (weighted f test big)
  have both (a : m ∣ w-1) (b : m ∣ -w-1) : False := by
    have := Int.dvd_add a b
    rw [show w-1 + (-w-1) = -2 by omega] at this
    exact no this
  have eq : 2*p*d = m*p := by unfold m; grind only
  rw [eq]
  rcases pick with a|b
  · left
    simp [weight,a,show ¬m ∣ -w-1 from both a] at e
    exact e
  · right
    simp [weight,b,show ¬m ∣ w-1 from fun a => both a b] at e
    rw [show -w-1 = -(w+1) by omega] at e
    exact Int.dvd_neg.mp e

private def atFourth (x : Int) : Int :=
  if x%4 = 1 then x else if x%4 = 3 then -x else 0

theorem even_impossible {l : List Term} {p d : Int} (odd : 2 < p) (parity : p%2 = 1)
    (pd : p ∣ d) (sy : Symmetric l) (li : Lift l p d)
    (even : ∀ a ∈ l, 2 ∣ a.k) : False := by
  have pair (x y : Int) (div : p ∣ x) (hy : 2 ∣ y) :
      p ∣ atFourth (x+y) - (-atFourth (x + -y)) - 0 := by
    have a := Int.dvd_add div div
    unfold atFourth
    have eq : (x+y)%4 = (x + -y)%4 := by omega
    rw [eq]
    split
    · apply replace_dvd a; omega
    split
    · apply replace_dvd (Int.dvd_neg.mpr a); omega
    · simp
  have t := sum_congr (l := l) (p := p) (f := fun i k => atFourth (d*i+k))
    (g := fun i k => -atFourth (d*i + -k)) (h := fun _ _ => 0)
    (fun a ha => pair _ _ (Int.dvd_mul_of_dvd_left pd) (even a ha))
  rw [sy (fun i k => -atFourth (d*i+k))] at t
  have zero : total l (fun _ _ => 0) = 0 := by
    clear t li sy even
    induction l <;> simp [total] at * <;> assumption
  rw [zero] at t
  have e := Int.dvd_sub t (Int.dvd_sub (li atFourth) (li (fun x => -atFourth x)))
  have four : p ∣ 4 := by
    apply replace_dvd e
    change _ - ((_ - ((1:Int)+1)) - (_ - (-1 + -1))) = _
    omega
  have bound := Int.le_of_dvd (by decide) four
  have : p = 3 := by omega
  subst p
  exact (by decide : ¬ (3:Int) ∣ 4) four

end Jones.Annular
