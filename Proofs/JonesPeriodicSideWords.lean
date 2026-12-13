import Init.Grind

/-!
# Stabilizer calculation for arbitrary words of side and full twists

Use integer coefficient functions in t, with all equalities of
coefficients tested modulo p. A pair (r,s) represents z=r/s. We
implement K S^m in homogeneous coordinates. The zero test for the
original through coefficient is r+s=0. No division in the coefficient
ring is needed.
-/

namespace Jones.Periodic.SideWords

abbrev Poly := Int → Int
abbrev Pair := Poly × Poly

def Top (p : Int) (f : Poly) (h : Int) : Prop :=
  ¬ p ∣ f h ∧ ∀ i, h < i → p ∣ f i

def Balanced (p : Int) (x : Pair) : Prop :=
  ∃ h, Top p x.1 h ∧ Top p x.2 h

def Returns (p : Int) (x : Pair) : Prop :=
  ∀ i, p ∣ x.1 i + x.2 i

def shift (m : Int) (s : Poly) : Poly :=
  fun i => if m%2=0 then s (i-m) else -s (i-m)

def side (m : Int) (x : Pair) : Pair := (x.1,shift m x.2)

def left (r : Poly) : Poly := fun i => r (i-2) - r (i-1) + r i
def right (s : Poly) : Poly := fun i => s (i-2) - s (i-1)

def turn (x : Pair) : Pair :=
  let u := fun i => left x.1 i + right x.2 i
  (u, fun i => x.1 (i+1) - x.2 i - u i)

def word (x : Pair) : List Int → Pair
  | [] => x
  | m::l => turn (side m (word x l))

variable {p a b : Int} {r s : Poly} {x : Pair}

private theorem sub_nz {x y : Int} (nx : ¬ p ∣ x) (hy : p ∣ y) :
    ¬ p ∣ x-y := by
  intro h
  have := Int.dvd_add h hy
  rw [Int.sub_add_cancel] at this
  exact nx this

private theorem add_nz {x y : Int} (nx : ¬ p ∣ x) (hy : p ∣ y) :
    ¬ p ∣ x+y := by
  intro h
  have := Int.dvd_sub h hy
  rw [Int.add_sub_cancel] at this
  exact nx this

private theorem top_shift (m : Int) (h : Top p s a) : Top p (shift m s) (a+m) := by
  constructor
  · by_cases b : m%2=0 <;> simp [shift,b,h.1]
  · intro i hi
    have d := h.2 (i-m) (by omega)
    by_cases b : m%2=0 <;> simp [shift,b,d]

private theorem top_left (h : Top p r a) : Top p (left r) (a+2) := by
  constructor
  · unfold left
    apply add_nz _ (h.2 _ (by omega))
    apply sub_nz _ (h.2 _ (by omega))
    simpa using h.1
  · intro i hi
    exact Int.dvd_add (Int.dvd_sub (h.2 _ (by omega)) (h.2 _ (by omega))) (h.2 _ (by omega))

private theorem top_right (h : Top p s a) : Top p (right s) (a+2) := by
  constructor
  · unfold right
    apply sub_nz _ (h.2 _ (by omega))
    simpa using h.1
  · intro i hi
    exact Int.dvd_sub (h.2 _ (by omega)) (h.2 _ (by omega))

private theorem top_sum (hr : Top p r a) (hs : Top p s b) (ne : a ≠ b) :
    Top p (fun i => r i + s i) (max a b) := by
  constructor
  · by_cases h : a < b
    · rw [Int.max_eq_right (by omega)]
      change ¬p ∣ r b + s b
      rw [Int.add_comm]
      exact add_nz hs.1 (hr.2 _ h)
    · rw [Int.max_eq_left (by omega)]
      exact add_nz hr.1 (hs.2 _ (by omega))
  · intro i hi
    exact Int.dvd_add (hr.2 _ (by omega)) (hs.2 _ (by omega))

private theorem turn_balanced (hr : Top p r a) (hs : Top p s b) (ne : a ≠ b) :
    Balanced p (turn (r,s)) := by
  have u := top_sum (top_left hr) (top_right hs) (by omega)
  refine ⟨_,u,?_,?_⟩
  · intro d
    let m := max (a+2) (b+2)
    have := Int.dvd_sub (Int.dvd_sub (hr.2 (m+1) (by omega)) (hs.2 m (by omega))) d
    exact u.1 (by simpa [turn,m,show ∀ x y : Int, x-(x-y)=y by intros; omega] using this)
  · intro i hi
    exact Int.dvd_sub (Int.dvd_sub (hr.2 _ (by omega)) (hs.2 _ (by omega))) (u.2 _ hi)

private theorem side_return (h : Balanced p x) (m : Int) :
    Returns p (side m x) ↔ m=0 ∧ Returns p x := by
  obtain ⟨a,hr,hs⟩ := h
  by_cases z : m=0
  · subst m
    simp [Returns,side,shift]
  have u := top_sum hr (top_shift m hs) (by omega)
  exact iff_of_false (fun eq => u.1 (eq _)) (fun e => z e.1)

private theorem turn_return (h : Balanced p x) (m : Int) :
    Returns p (turn (side m x)) ↔ m = -1 ∧ Returns p x := by
  obtain ⟨a,hr,hs⟩ := h
  have reduce : Returns p (turn (side m x)) ↔
      ∀ i, p ∣ x.1 (i+1) - shift m x.2 i := by
    have help (u v : Int) : u+(v-u)=v := by omega
    simp [Returns,turn,side,help]
  rw [reduce]
  constructor
  · intro eq
    have same : m = -1 := by
      have u := top_shift m hs
      by_cases z : a+m < a-1
      · have d := Int.dvd_add (eq (a-1)) (u.2 _ z)
        simp at d
        exact (hr.1 d).elim
      by_cases z' : a-1 < a+m
      · have d := Int.dvd_sub (hr.2 (a+m+1) (by omega)) (eq (a+m))
        rw [show ∀ u v : Int, u-(u-v)=v by intros; omega] at d
        exact (u.1 d).elim
      omega
    refine ⟨same,fun i => ?_⟩
    subst m
    simpa [shift] using eq (i-1)
  · rintro ⟨rfl,eq⟩ i
    simpa [shift] using eq (i+1)

theorem stabilizer (start : Balanced p x) (atMinus : Returns p x)
    (l : List Int) (nz : 0 ∉ l) (m : Int) :
    Returns p (side m (word x l)) ↔ m=0 ∧ ∀ j ∈ l, j = -1 := by
  suffices Balanced p (word x l) ∧ (Returns p (word x l) ↔ ∀ j ∈ l, j = -1) by
    rw [side_return this.1, this.2]
  induction l with
  | nil => simp [word,start,atMinus]
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at nz
    obtain ⟨bal,ret⟩ := ih nz.2
    rw [word,turn_return bal,ret]
    constructor
    · obtain ⟨a,hr,hs⟩ := bal
      exact turn_balanced hr (top_shift j hs) (by omega)
    · simp

end Jones.Periodic.SideWords
