import Init

/-! Constructive elimination of a finite system over the integers modulo a
power of two. A failed system returns a separating linear functional. -/

namespace Jones.Khovanov.TwoPowerCongruence

/-- Sum of products indexed by the given finite list. -/
def dot (indices : List ι) (a b : ι → Int) : Int :=
  (indices.map fun i => a i * b i).sum

private abbrev Matrix (r c : Nat) := Fin r → Fin c → Int

/-- Either a vector of unknowns, or a functional on the equations. -/
abbrev Certificate (r c : Nat) := Sum (Fin c → Int) (Fin r → Int)

/-- The equations hold on the chosen rows, or the functional annihilates
all columns and has nonzero value on the right hand side. -/
def Valid (j : Nat) (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) :
    Certificate r c → Prop
  | .inl x => ∀ i ∈ rows, (2 : Int)^j ∣ b i - dot (List.finRange c) (a i) x
  | .inr w => (∀ s, (2 : Int)^j ∣ dot rows w (fun i => a i s)) ∧
      ¬ (2 : Int)^j ∣ dot rows w b

private def tabulate (f : Fin n → α) : Fin n → α :=
  let values := Array.ofFn f
  fun i => values[i.val]'(by simp [values])

private theorem tabulate_eq (f : Fin n → α) (i : Fin n) : tabulate f i = f i := by
  simp [tabulate]

private def odd (a : Int) : Bool := a % 2 == 1

private theorem even_of_not_odd (a : Int) (h : ¬ odd a = true) : a = 2 * (a / 2) := by
  simp only [odd,beq_iff_eq] at h
  omega

private def oddInRow (columns : List (Fin c)) (a : Matrix r c) (i : Fin r) : Option (Fin r × Fin c) :=
  (columns.find? fun s => odd (a i s)).map fun s => (i,s)

private def oddEntry (rows : List (Fin r)) (a : Matrix r c) : Option (Fin r × Fin c) :=
  let columns := List.finRange c
  rows.findSome? (oddInRow columns a)

private theorem oddEntry_some (h : oddEntry rows a = some (i,s)) :
    i ∈ rows ∧ a i s % 2 = 1 := by
  obtain ⟨k, hk, found⟩ := List.exists_of_findSome?_eq_some h
  unfold oddInRow at found
  cases hs : (List.finRange _).find? (fun t => odd (a k t)) with
  | none => simp [hs] at found
  | some t =>
    simp only [hs,Option.map_some,Option.some.injEq,Prod.mk.injEq] at found
    obtain ⟨rfl,rfl⟩ := found
    have entry : odd (a k t) = true := List.find?_some (p := fun s => odd (a k s)) hs
    exact ⟨hk,beq_iff_eq.mp entry⟩

private theorem oddEntry_none {rows : List (Fin r)} {a : Matrix r c}
    (h : oddEntry rows a = none) (i : Fin r) (hi : i ∈ rows)
    (s : Fin c) : a i s = 2 * (a i s / 2) := by
  have absent := List.findSome?_eq_none_iff.mp h i hi
  unfold oddInRow at absent
  have notFound : (List.finRange c).find? (fun t => odd (a i t)) = none := by
    simpa only [Option.map_eq_none_iff] using absent
  exact even_of_not_odd _ (List.find?_eq_none.mp notFound s (List.mem_finRange s))

private theorem remainder (a m : Int) : m ∣ a % m - a := by
  refine ⟨-(a / m),?_⟩
  rw [Int.mul_neg]
  have eq := Int.emod_add_mul_ediv a m
  omega

private theorem dvd_iff_sub_dvd {m x y : Int} (h : m ∣ x - y) : (m ∣ x) ↔ (m ∣ y) := by
  constructor
  · intro hx
    have d := Int.dvd_sub hx h
    rwa [show x - (x - y) = y by omega] at d
  · intro hy
    have d := Int.dvd_add h hy
    rwa [show x - y + y = x by omega] at d

/-- Successively lift the inverse of an odd integer modulo powers of two. -/
private def inverse (a : Int) : Nat → Int
  | 0 => 0
  | j + 1 =>
    let z := inverse a j
    (z + (1 - z * a)) % (2 : Int)^(j+1)

private theorem inverse_spec (a : Int) (ha : a % 2 = 1) (j : Nat) :
    (2 : Int)^j ∣ 1 - inverse a j * a := by
  induction j with
  | zero => simp
  | succ j ih =>
    let z := inverse a j
    let x := z + (1 - z * a)
    let m := (2 : Int)^(j+1)
    have even : (2 : Int) ∣ 1 - a := Int.dvd_iff_emod_eq_zero.mpr (by omega)
    have dvd : m ∣ (1 - z * a) * (1 - a) := by
      obtain ⟨k,hk⟩ := ih
      obtain ⟨l,hl⟩ := even
      refine ⟨k*l,?_⟩
      change 1 - z * a = (2 : Int)^j * k at hk
      rw [hk,hl,show m = (2 : Int)^j * 2 from Int.pow_succ ..]
      ac_rfl
    have identity : 1 - x * a = (1 - z * a) * (1 - a) := by
      simp only [x,Int.add_mul,Int.mul_sub,Int.mul_one]
      omega
    change m ∣ 1 - (x % m) * a
    apply (dvd_iff_sub_dvd (m := m) (x := 1 - (x % m) * a) (y := 1 - x * a) ?_).mpr
    · rwa [identity]
    · have h := Int.dvd_neg.mpr (Int.dvd_mul_of_dvd_left (c := a) (remainder x m))
      rw [Int.sub_mul,Int.neg_sub] at h
      rwa [show 1 - (x % m) * a - (1 - x * a) = x * a - (x % m) * a by omega]

private def update (f : Fin n → Int) (i : Fin n) (x : Int) : Fin n → Int :=
  fun k => if k = i then x else f k

private theorem update_same (f : Fin n → Int) (i : Fin n) (x : Int) :
    update f i x i = x := by simp [update]

private def liftPivot (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int)
    (i : Fin r) (s : Fin c) (q : Int) : Certificate r c → Certificate r c
  | .inl x => .inl (update x s (x s + q * (b i - dot (List.finRange c) (a i) x)))
  | .inr w => .inr (update w i (-dot (rows.erase i) w (fun k => a k s * q)))

private def pivotMatrix (m : Int) (a : Matrix r c) (i : Fin r) (s : Fin c) (q : Int) : Matrix r c :=
  tabulate fun k => tabulate fun t => (a k t - (a k s * q) * a i t) % m

private def pivotTarget (m : Int) (a : Matrix r c) (b : Fin r → Int)
    (i : Fin r) (s : Fin c) (q : Int) : Fin r → Int :=
  tabulate fun k => (b k - (a k s * q) * b i) % m

private def solveAux (fuel j : Nat) (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) :
    Certificate r c :=
  match fuel, j with
  | 0, _ | _, 0 => .inl fun _ => 0
  | fuel + 1, j + 1 =>
    let m := (2 : Int)^(j+1)
    match oddEntry rows a with
    | none =>
      match rows.find? (fun i => odd (b i)) with
      | some i => .inr (update (fun _ => 0) i ((2 : Int)^j))
      | none => solveAux fuel j rows
        (tabulate fun i => tabulate fun s => a i s / 2) (tabulate fun i => b i / 2)
    | some (i,s) =>
      let remaining := rows.erase i
      let q := inverse (a i s) (j+1)
      liftPivot rows a b i s q (solveAux fuel (j+1) remaining (pivotMatrix m a i s q) (pivotTarget m a b i s q))

private theorem dot_comm (xs : List ι) (a b : ι → Int) : dot xs a b = dot xs b a := by
  unfold dot
  rw [List.map_congr_left (fun i _ => Int.mul_comm (a i) (b i))]

private theorem dot_sub (xs : List ι) (a b w : ι → Int) :
    dot xs (fun i => a i - b i) w = dot xs a w - dot xs b w := by
  induction xs with
  | nil => simp [dot]
  | cons i xs ih =>
    change (a i - b i) * w i + dot xs (fun k => a k - b k) w =
      (a i * w i + dot xs a w) - (b i * w i + dot xs b w)
    rw [Int.sub_mul,ih]
    omega

private theorem dot_scale (xs : List ι) (t : Int) (a b : ι → Int) :
    dot xs (fun i => t * a i) b = t * dot xs a b := by
  induction xs with
  | nil => simp [dot]
  | cons i xs ih =>
    change (t * a i) * b i + dot xs (fun k => t * a k) b = t * (a i * b i + dot xs a b)
    rw [Int.mul_assoc,ih,Int.mul_add]

private theorem dot_congr (xs : List ι) (a b w : ι → Int)
    (h : ∀ i ∈ xs, a i = b i) : dot xs a w = dot xs b w := by
  unfold dot
  rw [List.map_congr_left (fun i hi => by rw [h i hi])]

private theorem dot_divisible (xs : List ι) (m : Int) (a w : ι → Int)
    (h : ∀ i ∈ xs, m ∣ a i) : m ∣ dot xs a w := by
  change m ∣ (xs.map fun i => a i * w i).sum
  induction xs with
  | nil => exact Int.dvd_zero _
  | cons i xs ih =>
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left (h i List.mem_cons_self))
      (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))

private theorem dot_mod (xs : List ι) (m : Int) (a a' w : ι → Int)
    (h : ∀ i ∈ xs, m ∣ a i - a' i) : m ∣ dot xs a w - dot xs a' w := by
  rw [← dot_sub]
  exact dot_divisible _ _ _ _ h

private theorem dot_perm {xs ys : List ι} (h : xs.Perm ys) (a b : ι → Int) :
    dot xs a b = dot ys a b := by
  induction h with
  | nil => rfl
  | cons i _ ih => exact congrArg (fun z => a i * b i + z) ih
  | swap i k xs =>
    change a k * b k + (a i * b i + dot xs a b) = a i * b i + (a k * b k + dot xs a b)
    omega
  | trans _ _ left right => exact left.trans right

private theorem dot_erase (xs : List (Fin n)) (i : Fin n) (hi : i ∈ xs)
    (a b : Fin n → Int) : dot xs a b = a i * b i + dot (xs.erase i) a b :=
  dot_perm (List.perm_cons_erase hi) a b

private theorem erased_ne {xs : List (Fin n)} (nodup : xs.Nodup) {i k : Fin n}
    (hk : k ∈ xs.erase i) : k ≠ i := fun same => nodup.not_mem_erase (same ▸ hk)

private theorem update_dot (xs : List (Fin n)) (nd : xs.Nodup) (i : Fin n) (hi : i ∈ xs)
    (a b : Fin n → Int) (d : Int) :
    dot xs a (update b i (b i + d)) = dot xs a b + a i * d := by
  rw [dot_erase xs i hi a _,dot_erase xs i hi a b]
  have equal : dot (xs.erase i) a (update b i (b i + d)) = dot (xs.erase i) a b := by
    rw [dot_comm (xs.erase i) a _,dot_comm (xs.erase i) a b]
    exact dot_congr _ _ _ _ (fun k hk => by simp [update,erased_ne nd hk])
  rw [update_same,Int.mul_add,equal]
  omega

private theorem even_multiple_iff (m x : Int) : (2 * m ∣ 2 * x) ↔ m ∣ x := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,(Int.mul_eq_mul_left_iff (by decide : (2 : Int) ≠ 0)).mp (by
      rwa [← Int.mul_assoc])⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k,(Int.mul_assoc ..).symm⟩

private theorem divides_even_dot (xs : List ι) (j : Nat) (a w : ι → Int)
    (evens : ∀ i ∈ xs, a i = 2 * (a i / 2)) :
    ((2 : Int)^(j+1) ∣ dot xs a w) ↔ (2 : Int)^j ∣ dot xs (fun i => a i / 2) w := by
  rw [dot_congr xs a (fun i => 2 * (a i / 2)) w evens,dot_scale,Int.pow_succ,Int.mul_comm _ 2]
  exact even_multiple_iff _ _

private theorem even_case {rows : List (Fin r)} {a : Matrix r c} {b : Fin r → Int}
    (j : Nat) (ea : ∀ i ∈ rows, ∀ s, a i s = 2 * (a i s / 2))
    (eb : ∀ i ∈ rows, b i = 2 * (b i / 2)) (cert : Certificate r c)
    (h : Valid j rows (fun i s => a i s / 2) (fun i => b i / 2) cert) :
    Valid (j+1) rows a b cert := by
  cases cert with
  | inl x =>
    intro i hi
    have da := dot_congr (List.finRange c) (a i) (fun s => 2 * (a i s / 2)) x (fun s _ => ea i hi s)
    rw [eb i hi,da,dot_scale,← Int.mul_sub,Int.pow_succ,Int.mul_comm _ 2,even_multiple_iff]
    exact h i hi
  | inr w =>
    refine ⟨fun s => ?_,fun hb => h.2 ?_⟩
    · rw [dot_comm rows w _,(divides_even_dot rows j _ w (fun i hi => ea i hi s)),dot_comm]
      exact h.1 s
    · rw [dot_comm rows] at hb
      rw [dot_comm rows w _]
      exact (divides_even_dot rows j _ w eb).mp hb

private theorem even_matrix_obstruction {rows : List (Fin r)} {a : Matrix r c} {b : Fin r → Int}
    (j : Nat) (nd : rows.Nodup) (ea : ∀ i ∈ rows, ∀ s, a i s = 2 * (a i s / 2))
    (i : Fin r) (hi : i ∈ rows) (hb : b i % 2 = 1) :
    Valid (j+1) rows a b (.inr (update (fun _ => 0) i ((2 : Int)^j))) := by
  have delta (v : Fin r → Int) : dot rows (update (fun _ => 0) i ((2 : Int)^j)) v = (2 : Int)^j * v i := by
    rw [dot_erase rows i hi,update_same]
    have zeroDot : dot (rows.erase i) (update (fun _ => 0) i ((2 : Int)^j)) v =
        dot (rows.erase i) (fun _ => 0) v :=
      dot_congr _ _ _ _ (fun k hk => by simp [update,erased_ne nd hk])
    rw [zeroDot]
    simp only [dot,Int.zero_mul,List.map_const',List.sum_replicate_int,Int.mul_zero,Int.add_zero]
  have cancellation (x : Int) : ((2 : Int)^(j+1) ∣ (2 : Int)^j * x) ↔ (2 : Int) ∣ x := by
    rw [Int.pow_succ]
    have nonzero : (2 : Int)^j ≠ 0 := Int.pow_ne_zero (by decide)
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k,(Int.mul_eq_mul_left_iff nonzero).mp (by rwa [← Int.mul_assoc])⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k,(Int.mul_assoc ..).symm⟩
  change (∀ s, (2 : Int)^(j+1) ∣ dot rows (update (fun _ => 0) i ((2 : Int)^j)) (fun k => a k s)) ∧
    ¬ (2 : Int)^(j+1) ∣ dot rows (update (fun _ => 0) i ((2 : Int)^j)) b
  simp only [delta,cancellation]
  exact ⟨fun s => ⟨a i s / 2,ea i hi s⟩,
    fun even => by have eq := Int.dvd_iff_emod_eq_zero.mp even; omega⟩

private theorem pivot_residual {a : Matrix r c} {b : Fin r → Int}
    (m : Int) (i : Fin r) (s : Fin c) (q : Int) (x : Fin c → Int) (k : Fin r) :
    let residual (t : Fin r) := b t - dot (List.finRange c) (a t) x
    m ∣ (pivotTarget m a b i s q k - dot (List.finRange c) (pivotMatrix m a i s q k) x) -
      (residual k - (a k s * q) * residual i) := by
  let cols := List.finRange c
  let factor := a k s * q
  have hb : m ∣ pivotTarget m a b i s q k - (b k - factor * b i) := by
    simpa only [pivotTarget,tabulate_eq] using remainder (b k - factor * b i) m
  have ha := dot_mod cols m (pivotMatrix m a i s q k) (fun t => a k t - factor * a i t) x
    (fun t _ => by simpa only [pivotMatrix,tabulate_eq] using remainder (a k t - factor * a i t) m)
  have diff := Int.dvd_sub hb ha
  simp only [dot_sub,dot_scale] at diff
  dsimp only
  rw [Int.mul_sub]
  rwa [show (pivotTarget m a b i s q k - dot cols (pivotMatrix m a i s q k) x) -
      (b k - dot cols (a k) x - (factor * b i - factor * dot cols (a i) x)) =
      pivotTarget m a b i s q k - (b k - factor * b i) -
      (dot cols (pivotMatrix m a i s q k) x -
        (dot cols (a k) x - factor * dot cols (a i) x)) by omega]

private theorem pivot_primal {rows : List (Fin r)} {a : Matrix r c} {b : Fin r → Int}
    (m : Int) (i : Fin r) (s : Fin c) (q : Int) (x : Fin c → Int)
    (inverseDvd : m ∣ 1 - q * a i s)
    (h : ∀ k ∈ rows.erase i, m ∣ pivotTarget m a b i s q k -
      dot (List.finRange c) (pivotMatrix m a i s q k) x) :
    ∀ k ∈ rows, m ∣ b k - dot (List.finRange c) (a k)
      (update x s (x s + q * (b i - dot (List.finRange c) (a i) x))) := by
  let cols := List.finRange c
  let residual (k : Fin r) := b k - dot cols (a k) x
  intro k hk
  rw [update_dot cols (List.nodup_finRange _) s (List.mem_finRange s)]
  change m ∣ b k - (dot cols (a k) x + a k s * (q * residual i))
  rw [← Int.mul_assoc,← Int.sub_sub]
  change m ∣ residual k - (a k s * q) * residual i
  by_cases same : k = i
  · subst k
    have identity : residual i - (a i s * q) * residual i = (1 - q * a i s) * residual i := by
      rw [Int.sub_mul,Int.one_mul,Int.mul_comm q]
    rw [identity]
    exact Int.dvd_mul_of_dvd_left inverseDvd
  · exact (dvd_iff_sub_dvd (pivot_residual m i s q x k)).mp (h k ((List.mem_erase_of_ne same).mpr hk))

private theorem pivot_dual_dot {rows : List (Fin r)} {a : Matrix r c}
    (m : Int) (nd : rows.Nodup) (i : Fin r) (hi : i ∈ rows) (s : Fin c) (q : Int)
    (w v : Fin r → Int) :
    m ∣ dot (rows.erase i) w (fun k => (v k - (a k s * q) * v i) % m) -
      dot rows (update w i (-dot (rows.erase i) w (fun k => a k s * q))) v := by
  let rest := rows.erase i
  let f (k : Fin r) := a k s * q
  rw [dot_erase rows i hi]
  have updated : dot rest (update w i (-dot rest w f)) v = dot rest w v :=
    dot_congr _ _ _ _ (fun k hk => by simp [update,erased_ne nd hk])
  change m ∣ dot rest w _ - (update w i (-dot rest w f) i * v i + dot rest (update w i (-dot rest w f)) v)
  rw [update_same,updated]
  have distributes : dot rest w (fun k => v k - f k * v i) =
      dot rest w v - dot rest w f * v i := by
    have scaled : (fun k => f k * v i) = (fun k => v i * f k) := funext (fun k => Int.mul_comm ..)
    rw [dot_comm rest w _,dot_sub,scaled,dot_scale,dot_comm rest v w,dot_comm rest f w,Int.mul_comm (v i)]
  have h := dot_mod rest m (fun k => (v k - f k * v i) % m) (fun k => v k - f k * v i) w
    (fun k _ => remainder _ _)
  rw [dot_comm rest _ w,dot_comm rest (fun k => v k - f k * v i) w,distributes] at h
  change m ∣ dot rest w (fun k => (v k - f k * v i) % m) -
      ((-dot rest w f) * v i + dot rest w v)
  rw [Int.neg_mul]
  exact (by
    rwa [show - (dot rest w f * v i) + dot rest w v = dot rest w v - dot rest w f * v i by omega])

private theorem pivot_case {rows : List (Fin r)} {a : Matrix r c} {b : Fin r → Int}
    (j : Nat) (nd : rows.Nodup) (i : Fin r) (hi : i ∈ rows) (s : Fin c)
    (ha : a i s % 2 = 1) (cert : Certificate r c)
    (h : Valid j (rows.erase i) (pivotMatrix ((2 : Int)^j) a i s (inverse (a i s) j))
      (pivotTarget ((2 : Int)^j) a b i s (inverse (a i s) j)) cert) :
    Valid j rows a b (liftPivot rows a b i s (inverse (a i s) j) cert) := by
  cases cert with
  | inl x => exact pivot_primal _ i s _ x (inverse_spec _ ha j) h
  | inr w =>
    have columns := h.1
    have target := h.2
    simp only [pivotMatrix,tabulate_eq] at columns
    have target_eq : pivotTarget ((2 : Int)^j) a b i s (inverse (a i s) j) =
        (fun k => (b k - (a k s * inverse (a i s) j) * b i) % (2 : Int)^j) := by
      funext k
      exact tabulate_eq _ _
    rw [target_eq] at target
    exact ⟨fun t => (dvd_iff_sub_dvd (pivot_dual_dot _ nd i hi s _ w (fun k => a k t))).mp (columns t),
      fun d => target ((dvd_iff_sub_dvd (pivot_dual_dot _ nd i hi s _ w b)).mpr d)⟩

private theorem valid_tabulate (j : Nat) (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int)
    (cert : Certificate r c)
    (h : Valid j rows (tabulate fun i => tabulate (a i)) (tabulate b) cert) :
    Valid j rows a b cert := by
  have a_eq : (tabulate fun i => tabulate (a i)) = a := by
    funext i s
    simp only [tabulate_eq]
  have b_eq : tabulate b = b := funext (tabulate_eq b)
  rwa [a_eq,b_eq] at h

private theorem solveAux_valid (fuel j : Nat) (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int)
    (nd : rows.Nodup) (size : j + rows.length < fuel) : Valid j rows a b (solveAux fuel j rows a b) := by
  induction fuel generalizing j rows a b with
  | zero => omega
  | succ fuel ih =>
    cases j with
    | zero => intro i hi; simp
    | succ j =>
      unfold solveAux
      split
      · rename_i h
        have ea := oddEntry_none h
        split
        · rename_i i found
          have oddTarget : odd (b i) = true := List.find?_some (p := fun k => odd (b k)) found
          exact even_matrix_obstruction j nd ea i (List.mem_of_find?_eq_some found) (beq_iff_eq.mp oddTarget)
        · rename_i found
          have eb (i) (hi : i ∈ rows) : b i = 2 * (b i / 2) :=
            even_of_not_odd _ (List.find?_eq_none.mp found i hi)
          apply even_case j ea eb
          apply valid_tabulate
          exact ih j rows (tabulate fun i => tabulate fun s => a i s / 2)
            (tabulate fun i => b i / 2) nd (by omega)
      · rename_i i s found
        obtain ⟨hi,ha⟩ := oddEntry_some found
        apply pivot_case (j+1) nd i hi s ha
        apply ih _ _ _ _ (nd.erase i)
        have positive := List.length_pos_of_mem hi
        rw [List.length_erase_of_mem hi]
        omega

/-- Solve the system over all the given rows and all the columns. -/
def solve (j : Nat) (r c : Nat) (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    Certificate r c :=
  solveAux (j + r + 1) j (List.finRange r) (tabulate fun i => tabulate (a i)) (tabulate b)

theorem solve_valid (j : Nat) (r c : Nat) (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    Valid j (List.finRange r) a b (solve j r c a b) := by
  unfold solve
  apply valid_tabulate
  exact solveAux_valid (j+r+1) j (List.finRange r)
    (tabulate fun i => tabulate (a i)) (tabulate b) (List.nodup_finRange r) (by simp)

end Jones.Khovanov.TwoPowerCongruence
