import Init

/-! Constructive elimination of a finite system over the integers modulo a
power of two. A failed system returns a separating linear functional.
Exact elimination also finds the largest soluble exponent, or proves
solvability over the localization at two. -/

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

/-- Store a finite function in an array for repeated evaluation. -/
def tabulate (f : Fin n → α) : Fin n → α :=
  let values := Array.ofFn f
  fun i => values[i.val]'(by simp [values])

theorem tabulate_eq (f : Fin n → α) (i : Fin n) : tabulate f i = f i := by
  simp [tabulate]

private abbrev Table (n : Nat) (α : Type) := { values : Array α // values.size = n }

private def makeTable (f : Fin n → α) : Table n α :=
  ⟨Array.ofFn f,by simp⟩

private def readTable (table : Table n α) (i : Fin n) : α :=
  table.val[i.val]'(by rw [table.property]; exact i.isLt)

private theorem readTable_makeTable (f : Fin n → α) (i : Fin n) :
    readTable (makeTable f) i = f i := by
  simp [readTable,makeTable]

/-- Materialize both parts of each equation before returning the two lookups.
The lookups share the array of equations. -/
def packSystem (f : Fin r → (Fin c → Int) × Int) : Matrix r c × (Fin r → Int) :=
  let rows := makeTable fun i =>
    let row := f i
    (makeTable row.1,row.2)
  (fun i s => readTable (readTable rows i).1 s,fun i => (readTable rows i).2)

theorem packSystem_matrix (f : Fin r → (Fin c → Int) × Int) (i : Fin r) (s : Fin c) :
    (packSystem f).1 i s = (f i).1 s := by
  simp only [packSystem,readTable_makeTable]

theorem packSystem_target (f : Fin r → (Fin c → Int) × Int) (i : Fin r) :
    (packSystem f).2 i = (f i).2 := by
  simp only [packSystem,readTable_makeTable]

theorem packSystem_eq (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    packSystem (fun i => (a i,b i)) = (a,b) :=
  Prod.ext (funext fun _ => funext (packSystem_matrix _ _)) (funext (packSystem_target _))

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

theorem dot_comm (xs : List ι) (a b : ι → Int) : dot xs a b = dot xs b a := by
  unfold dot
  rw [List.map_congr_left (fun i _ => Int.mul_comm (a i) (b i))]

theorem dot_sub (xs : List ι) (a b w : ι → Int) :
    dot xs (fun i => a i - b i) w = dot xs a w - dot xs b w := by
  induction xs with
  | nil => simp [dot]
  | cons i xs ih =>
    change (a i - b i) * w i + dot xs (fun k => a k - b k) w =
      (a i * w i + dot xs a w) - (b i * w i + dot xs b w)
    rw [Int.sub_mul,ih]
    omega

theorem dot_scale (xs : List ι) (t : Int) (a b : ι → Int) :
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

theorem dot_erase (xs : List (Fin n)) (i : Fin n) (hi : i ∈ xs)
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

theorem even_multiple_iff (m x : Int) : (2 * m ∣ 2 * x) ↔ m ∣ x := by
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

section Threshold

/-- Solvability of the given rows modulo a power of two. -/
def Soluble (j : Nat) (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) : Prop :=
  ∃ x : Fin c → Int, ∀ i ∈ rows, (2 : Int)^j ∣ b i - dot (List.finRange c) (a i) x

theorem dot_scale_right (xs : List ι) (d : Int) (a b : ι → Int) :
    dot xs a (fun i => d * b i) = d * dot xs a b := by
  rw [dot_comm, dot_scale, dot_comm xs b a]

theorem dot_add_right (xs : List ι) (a x y : ι → Int) :
    dot xs a (fun i => x i + y i) = dot xs a x + dot xs a y := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change a i * (x i + y i) + dot xs a (fun j => x j + y j) =
      (a i * x i + dot xs a x) + (a i * y i + dot xs a y)
    rw [Int.mul_add,ih]
    omega

theorem dot_add (xs : List ι) (a b w : ι → Int) :
    dot xs (fun i => a i + b i) w = dot xs a w + dot xs b w := by
  rw [dot_comm, dot_add_right, dot_comm xs w a, dot_comm xs w b]

theorem dot_mod_right (xs : List ι) (m : Int) (a x y : ι → Int)
    (congruent : ∀ i ∈ xs, m ∣ x i - y i) : m ∣ dot xs a x - dot xs a y := by
  rw [dot_comm xs a x,dot_comm xs a y]
  exact dot_mod xs m x y a congruent

private theorem dot_transpose (rows : List ι) (cols : List κ) (a : ι → κ → Int)
    (w : ι → Int) (x : κ → Int) :
    dot rows w (fun i => dot cols (a i) x) =
      dot cols (fun s => dot rows w (fun i => a i s)) x := by
  induction rows with
  | nil => simp [dot,List.map_const',List.sum_replicate_int]
  | cons i rows ih =>
    change w i * dot cols (a i) x + dot rows w (fun i => dot cols (a i) x) =
      dot cols (fun s => w i * a i s + dot rows w (fun k => a k s)) x
    rw [dot_add,dot_scale,ih]

/-- Every functional that annihilates the columns modulo the given power
of two also annihilates a soluble target. -/
theorem soluble_pairing_dvd (j : Nat) (rows : List (Fin r)) (a : Matrix r c)
    (b : Fin r → Int) (soluble : Soluble j rows a b) (w : Fin r → Int)
    (annihilates : ∀ s, (2 : Int)^j ∣ dot rows w (fun i => a i s)) :
    (2 : Int)^j ∣ dot rows w b := by
  obtain ⟨x,rowsEq⟩ := soluble
  have difference := dot_mod_right rows ((2 : Int)^j) w b (fun i => dot (List.finRange c) (a i) x) rowsEq
  have image : (2 : Int)^j ∣ dot rows w (fun i => dot (List.finRange c) (a i) x) := by
    rw [dot_transpose]
    exact dot_divisible _ _ _ _ (fun s _ => annihilates s)
  simpa only [Int.sub_add_cancel] using Int.dvd_add difference image

/-- The solver gives the converse to the annihilator test over the
integers modulo a power of two. -/
theorem soluble_iff_annihilator_dvd (j : Nat) (a : Matrix r c) (b : Fin r → Int) :
    Soluble j (List.finRange r) a b ↔
      ∀ w : Fin r → Int, (∀ s, (2 : Int)^j ∣ dot (List.finRange r) w (fun i => a i s)) →
        (2 : Int)^j ∣ dot (List.finRange r) w b := by
  refine ⟨fun h => soluble_pairing_dvd j _ a b h,fun h => ?_⟩
  have valid := solve_valid j r c a b
  cases certificate : solve j r c a b with
  | inl x =>
    rw [certificate] at valid
    exact ⟨x,valid⟩
  | inr w =>
    rw [certificate] at valid
    exact (valid.2 (h w valid.1)).elim

private theorem odd_mul_dvd (j : Nat) (a z : Int) (ha : a % 2 = 1) :
    ((2 : Int)^j ∣ a * z) ↔ (2 : Int)^j ∣ z := by
  constructor
  · intro h
    let q := inverse a j
    have d := Int.dvd_mul_of_dvd_left (c := z) (inverse_spec a ha j)
    change (2 : Int)^j ∣ (1 - q * a) * z at d
    have hq := Int.dvd_mul_of_dvd_right (b := q) h
    have sum := Int.dvd_add d hq
    simpa only [Int.sub_mul, Int.one_mul, Int.mul_assoc, Int.sub_add_cancel] using sum
  · exact Int.dvd_mul_of_dvd_right

theorem two_pow_dvd_of_le {j k : Nat} (le : j ≤ k) : (2 : Int)^j ∣ (2 : Int)^k :=
  ⟨(2 : Int)^(k - j),by rw [← Int.pow_add]; congr 1; omega⟩

/-- Cancel a coefficient known to have at most `v` factors of two
from a product divisible by `2^(v+j)`. -/
theorem two_pow_dvd_of_mul_of_not_dvd (v j : Nat) (d x : Int)
    (bounded : ¬ (2 : Int)^(v+1) ∣ d) (product : (2 : Int)^(v+j) ∣ d*x) : (2 : Int)^j ∣ x := by
  induction v generalizing d with
  | zero =>
    have oddD : d % 2 = 1 := by
      have nonzero : d % 2 ≠ 0 := fun h => bounded (by simpa using Int.dvd_iff_emod_eq_zero.mpr h)
      omega
    exact (odd_mul_dvd j d x oddD).mp (by simpa only [Nat.zero_add] using product)
  | succ v ih =>
    by_cases oddD : d % 2 = 1
    · exact Int.dvd_trans (two_pow_dvd_of_le (by omega)) ((odd_mul_dvd _ d x oddD).mp product)
    · have double := even_of_not_odd d (fun h => oddD (beq_iff_eq.mp h))
      rw [double,Int.pow_succ ((2 : Int)) (v+1),Int.mul_comm ((2 : Int)^(v+1)) 2,
        even_multiple_iff] at bounded
      rw [show v+1+j = (v+j)+1 by omega,Int.pow_succ ((2 : Int)) (v+j),
        Int.mul_comm ((2 : Int)^(v+j)) 2,double,Int.mul_assoc,even_multiple_iff] at product
      exact ih (d / 2) bounded product

private theorem zero_soluble (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) :
    Soluble 0 rows a b :=
  ⟨fun _ => 0, fun _ _ => by simp⟩

private theorem even_soluble_iff {rows : List (Fin r)} {a : Matrix r c} {b : Fin r → Int} (j : Nat)
    (ea : ∀ i ∈ rows, ∀ s, a i s = 2 * (a i s / 2))
    (eb : ∀ i ∈ rows, b i = 2 * (b i / 2)) :
    Soluble (j+1) rows a b ↔ Soluble j rows (fun i s => a i s / 2) (fun i => b i / 2) := by
  have same (x : Fin c → Int) (i : Fin r) (hi : i ∈ rows) :
      b i - dot (List.finRange c) (a i) x = 2 * (b i / 2 - dot (List.finRange c) (fun s => a i s / 2) x) := by
    conv => lhs; rw [eb i hi, dot_congr _ _ _ _ (fun s _ => ea i hi s), dot_scale, ← Int.mul_sub]
  unfold Soluble
  constructor <;> rintro ⟨x,h⟩ <;> refine ⟨x, fun i hi => ?_⟩
  · have eq := h i hi
    rwa [same x i hi, Int.pow_succ, Int.mul_comm _ 2, even_multiple_iff] at eq
  · rw [same x i hi, Int.pow_succ, Int.mul_comm _ 2, even_multiple_iff]
    exact h i hi

private def rowContent : List Int → Int
  | [] => 0
  | a :: xs => Int.gcd a (rowContent xs)

private theorem rowContent_dvd {xs : List Int} {x : Int} (hx : x ∈ xs) : rowContent xs ∣ x := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | member
    · exact Int.gcd_dvd_left ..
    · exact Int.dvd_trans (Int.gcd_dvd_right ..) (ih member)

/-- Common factor of a column, with factor one for a zero column. -/
def columnContent (a : Fin r → Fin c → Int) (s : Fin c) : Int :=
  let content := rowContent ((List.finRange r).map (fun i => a i s))
  if content = 0 then 1 else content

theorem columnContent_ne_zero (a : Fin r → Fin c → Int) (s : Fin c) :
    columnContent a s ≠ 0 := by
  dsimp only [columnContent]
  split <;> simp_all

theorem columnContent_dvd (a : Fin r → Fin c → Int) (i : Fin r) (s : Fin c) :
    columnContent a s ∣ a i s := by
  dsimp only [columnContent]
  split
  · simp
  · exact rowContent_dvd (List.mem_map_of_mem (List.mem_finRange i))

/-- Divide each column by its nonzero common factor, preserving zero columns. -/
def normalizeColumnEntries (a : Fin r → Fin c → Int) : Fin r → Fin c → Int :=
  let contents := tabulate (columnContent a)
  fun i s => a i s / contents s

theorem columnContent_mul_normalizeColumnEntries (a : Fin r → Fin c → Int)
    (i : Fin r) (s : Fin c) : columnContent a s * normalizeColumnEntries a i s = a i s := by
  simp only [normalizeColumnEntries,tabulate_eq]
  exact Int.mul_ediv_cancel' (columnContent_dvd a i s)

theorem dot_normalizeColumnEntries_mul_content (a : Fin r → Fin c → Int) (i : Fin r)
    (x : Fin c → Int) :
    dot (List.finRange c) (normalizeColumnEntries a i) (fun s => columnContent a s * x s) =
      dot (List.finRange c) (a i) x := by
  unfold dot
  congr 1
  apply List.map_congr_left
  intro s _
  rw [← Int.mul_assoc,Int.mul_comm (normalizeColumnEntries a i s),columnContent_mul_normalizeColumnEntries]

/-- Multiplying every unknown by its column factor preserves a modular solution. -/
theorem soluble_normalizeColumnEntries (j : Nat) (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (soluble : Soluble j (List.finRange r) a b) :
    Soluble j (List.finRange r) (normalizeColumnEntries a) b := by
  obtain ⟨x,eq⟩ := soluble
  exact ⟨fun s => columnContent a s * x s, fun i hi => by
    rw [dot_normalizeColumnEntries_mul_content]
    exact eq i hi⟩

private def oddContent (xs : List Int) : Int :=
  let d := rowContent xs
  if odd d then d else 1

private theorem oddContent_odd (xs : List Int) : oddContent xs % 2 = 1 := by
  dsimp only [oddContent]
  split
  · rename_i h
    exact beq_iff_eq.mp (show odd (rowContent xs) = true from h)
  · decide

private theorem oddContent_dvd {xs : List Int} {x : Int} (hx : x ∈ xs) : oddContent xs ∣ x := by
  dsimp only [oddContent]
  split
  · exact rowContent_dvd hx
  · simp

private def eliminateRow (a : Matrix r c) (b : Fin r → Int) (i : Fin r) (s : Fin c)
    (k : Fin r) : (Fin c → Int) × Int :=
  let target := a i s * b k - a k s * b i
  let entry (t : Fin c) := a i s * a k t - a k s * a i t
  let d := oddContent (target :: (List.finRange c).map entry)
  (fun t => entry t / d, target / d)

private theorem eliminateRow_spec (a : Matrix r c) (b : Fin r → Int) (i : Fin r) (s : Fin c)
    (k : Fin r) :
    ∃ d : Int, d % 2 = 1 ∧ a i s * b k - a k s * b i = d * (eliminateRow a b i s k).2 ∧
      ∀ t, a i s * a k t - a k s * a i t = d * (eliminateRow a b i s k).1 t := by
  let target := a i s * b k - a k s * b i
  let entry (t : Fin c) := a i s * a k t - a k s * a i t
  let xs := target :: (List.finRange c).map entry
  refine ⟨oddContent xs, oddContent_odd xs, ?_, fun t => ?_⟩
  · have divides : oddContent xs ∣ target := oddContent_dvd (show target ∈ xs from List.mem_cons_self)
    exact (Int.mul_ediv_cancel' divides).symm
  · simp only [eliminateRow]
    exact (Int.mul_ediv_cancel' (oddContent_dvd
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩) : entry t ∈ xs))).symm

private theorem elimination_residual (a : Matrix r c) (b : Fin r → Int) (i : Fin r) (s : Fin c)
    (k : Fin r) (x : Fin c → Int) (d ratio : Int)
    (hb : a i s * b k - a k s * b i = d * (eliminateRow a b i s k).2)
    (ha : ∀ t, a i s * a k t - a k s * a i t = d * (eliminateRow a b i s k).1 t) :
    let residual (k : Fin r) := ratio * b k - dot (List.finRange c) (a k) x
    a i s * residual k - a k s * residual i =
      d * (ratio * (eliminateRow a b i s k).2 - dot (List.finRange c) (eliminateRow a b i s k).1 x) := by
  let cols := List.finRange c
  have dots := dot_congr cols _ _ x (fun t _ => ha t)
  rw [dot_sub, dot_scale, dot_scale, dot_scale] at dots
  have scaled := congrArg (ratio * ·) hb
  have comm (z n : Int) : ratio * (z * n) = z * (ratio * n) := by ac_rfl
  dsimp only
  simp only [Int.mul_sub, comm] at scaled
  simp only [cols, Int.mul_sub] at dots ⊢
  omega

private theorem soluble_of_pivot_cross {rows : List (Fin r)} (a : Matrix r c) (b : Fin r → Int)
    (j : Nat) (i : Fin r) (s : Fin c) (ha : a i s % 2 = 1) (x : Fin c → Int)
    (cross : ∀ k ∈ rows.erase i, (2 : Int)^j ∣
      a i s * (b k - dot (List.finRange c) (a k) x) - a k s * (b i - dot (List.finRange c) (a i) x)) :
    Soluble j rows a b := by
  let cols := List.finRange c
  let m := (2 : Int)^j
  let res (k : Fin r) := b k - dot cols (a k) x
  let q := inverse (a i s) j
  refine ⟨update x s (x s + q * res i), fun k hk => ?_⟩
  rw [update_dot _ (List.nodup_finRange _) _ (List.mem_finRange s), ← Int.sub_sub]
  change m ∣ res k - a k s * (q * res i)
  have inv := inverse_spec (a i s) ha j
  have corr : m ∣ res i - a i s * (q * res i) := by
    have eq : res i - a i s * (q * res i) = (1 - q * a i s) * res i := by
      rw [Int.sub_mul, Int.one_mul]
      congr 1
      ac_rfl
    rw [eq]
    exact Int.dvd_mul_of_dvd_left inv
  by_cases same : k = i
  · simpa only [same] using corr
  · have reduced := cross k ((List.mem_erase_of_ne same).mpr hk)
    change m ∣ a i s * res k - a k s * res i at reduced
    rw [← odd_mul_dvd j _ _ ha]
    have sum := Int.dvd_add reduced (Int.dvd_mul_of_dvd_right (b := a k s) corr)
    have products : a k s * (a i s * (q * res i)) = a i s * (a k s * (q * res i)) := by ac_rfl
    simp only [Int.mul_sub, products] at sum ⊢
    rwa [show a i s * res k - a k s * res i +
        (a k s * res i - a i s * (a k s * (q * res i))) =
      a i s * res k - a i s * (a k s * (q * res i)) by omega] at sum

private theorem elimination_soluble {rows : List (Fin r)} (a : Matrix r c) (b : Fin r → Int)
    (j : Nat) (i : Fin r) (hi : i ∈ rows) (s : Fin c) (ha : a i s % 2 = 1) :
    Soluble j rows a b ↔ Soluble j (rows.erase i) (fun k => (eliminateRow a b i s k).1)
      (fun k => (eliminateRow a b i s k).2) := by
  constructor
  · rintro ⟨x, h⟩
    refine ⟨x, fun k hk => ?_⟩
    obtain ⟨d,hd,hb,entries⟩ := eliminateRow_spec a b i s k
    have residual := elimination_residual a b i s k x d 1 hb entries
    simp only [Int.one_mul] at residual
    rw [← odd_mul_dvd j d _ hd, ← residual]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right (h k (List.mem_of_mem_erase hk)))
      (Int.dvd_mul_of_dvd_right (h i hi))
  · rintro ⟨x,h⟩
    apply soluble_of_pivot_cross a b j i s ha x
    intro k hk
    obtain ⟨d,hd,hb,entries⟩ := eliminateRow_spec a b i s k
    have residual := elimination_residual a b i s k x d 1 hb entries
    simp only [Int.one_mul] at residual
    rw [residual]
    exact Int.dvd_mul_of_dvd_right (h k hk)

private def allZero (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) : Bool :=
  let cols := List.finRange c
  rows.all fun i => b i == 0 && cols.all (fun s => a i s == 0)

private theorem allZero_spec (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) :
    allZero rows a b = true ↔ ∀ i ∈ rows, b i = 0 ∧ ∀ s, a i s = 0 := by
  simp [allZero]

private def mass (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) : Nat :=
  ((rows.flatMap fun i => b i :: (List.finRange c).map (a i)).map Int.natAbs).sum

private theorem mass_pos {rows : List (Fin r)} {a : Matrix r c} {b : Fin r → Int}
    (h : ¬ allZero rows a b = true) : 0 < mass rows a b := by
  apply Nat.pos_of_ne_zero
  intro zero
  have every := List.sum_eq_zero_iff_forall_eq_nat.mp zero
  apply h
  apply (allZero_spec ..).mpr
  intro i hi
  have entry (z : Int) (hz : z ∈ b i :: (List.finRange c).map (a i)) : z = 0 := by
    have present : z ∈ rows.flatMap (fun k => b k :: (List.finRange c).map (a k)) :=
      List.mem_flatMap.mpr ⟨i,hi,hz⟩
    have mem : z.natAbs ∈ (rows.flatMap fun k => b k :: (List.finRange c).map (a k)).map Int.natAbs :=
      List.mem_map.mpr ⟨z,present,rfl⟩
    exact Int.natAbs_eq_zero.mp (every _ mem)
  exact ⟨entry (b i) List.mem_cons_self, fun s =>
    entry (a i s) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s,List.mem_finRange s,rfl⟩))⟩

private theorem mass_double {rows : List (Fin r)} {a a' : Matrix r c} {b b' : Fin r → Int}
    (ea : ∀ i ∈ rows, ∀ s, a i s = 2 * a' i s)
    (eb : ∀ i ∈ rows, b i = 2 * b' i) : mass rows a b = 2 * mass rows a' b' := by
  have data : (rows.flatMap fun i => b i :: (List.finRange c).map (a i)) =
      (rows.flatMap fun i => b' i :: (List.finRange c).map (a' i)).map (fun z => 2 * z) := by
    simp only [List.map_flatMap, List.map_cons, List.map_map]
    rw [List.flatMap, List.flatMap]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    rw [eb i hi]
    congr 1
    exact List.map_congr_left (fun s _ => ea i hi s)
  unfold mass
  simp only [data, List.map_map, Function.comp_def, Int.natAbs_mul, show (2 : Int).natAbs = 2 from rfl]
  generalize rows.flatMap (fun i => b' i :: List.map (a' i) (List.finRange c)) = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private def halfSystem (a : Matrix r c) (b : Fin r → Int) : Matrix r c × (Fin r → Int) :=
  packSystem fun i => (fun s => a i s / 2, b i / 2)

private def eliminationMatrix (a : Matrix r c) (b : Fin r → Int) (i : Fin r) (s : Fin c) :
    Matrix r c × (Fin r → Int) :=
  packSystem (eliminateRow a b i s)

private theorem threshold_halving_decreases {rows : List (Fin r)} {a : Matrix r c} {b : Fin r → Int}
    (he : oddEntry rows a = none) (hb : rows.find? (fun i => odd (b i)) = none)
    (nz : ¬ allZero rows a b = true) : mass rows (halfSystem a b).1 (halfSystem a b).2 < mass rows a b := by
  have evenTarget (i : Fin r) (hi : i ∈ rows) : b i = 2 * (halfSystem a b).2 i := by
    rw [halfSystem,packSystem_target]
    exact even_of_not_odd _ (List.find?_eq_none.mp hb i hi)
  have evenMatrix (i : Fin r) (hi : i ∈ rows) (s : Fin c) : a i s = 2 * (halfSystem a b).1 i s := by
    simp only [halfSystem,packSystem_matrix]
    exact oddEntry_none he i hi s
  have double := mass_double evenMatrix evenTarget
  have positive := mass_pos nz
  omega

private def thresholdAux (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) : Option Nat :=
  match _he : oddEntry rows a with
  | some (i,s) =>
    let reduced := eliminationMatrix a b i s
    thresholdAux (rows.erase i) reduced.1 reduced.2
  | none =>
    match _hb : rows.find? (fun i => odd (b i)) with
    | some _ => some 0
    | none =>
      if _hz : allZero rows a b then none
      else
        let half := halfSystem a b
        (thresholdAux rows half.1 half.2).map Nat.succ
termination_by (rows.length, mass rows a b)
decreasing_by
  · apply Prod.Lex.left
    have hi := (oddEntry_some _he).1
    have pos := List.length_pos_of_mem hi
    rw [List.length_erase_of_mem hi]
    omega
  · exact Prod.Lex.right _ (threshold_halving_decreases _he _hb _hz)

/-- Greatest exponent for which the equations are soluble modulo
a power of two. An absent value means every exponent works. -/
def threshold (r c : Nat) (a : Fin r → Fin c → Int) (b : Fin r → Int) : Option Nat :=
  let packed := packSystem fun i => (a i,b i)
  thresholdAux (List.finRange r) packed.1 packed.2

/-- A finite threshold permits precisely the exponents at most its
value. An unbounded threshold permits every exponent. -/
def Allows : Option Nat → Nat → Prop
  | none, _ => True
  | some k, j => j ≤ k

theorem eq_of_allows_iff {a b : Option Nat} (agree : ∀ j, Allows a j ↔ Allows b j) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some k =>
      have impossible : k+1 ≤ k := (agree (k+1)).mp trivial
      omega
  | some k =>
    cases b with
    | none =>
      have impossible : k+1 ≤ k := (agree (k+1)).mpr trivial
      omega
    | some l =>
      have kl : k ≤ l := (agree k).mp (Nat.le_refl k)
      have lk : l ≤ k := (agree l).mpr (Nat.le_refl l)
      rw [Nat.le_antisymm kl lk]

private theorem allows_map_succ (bound : Option Nat) (j : Nat) :
    Allows (bound.map Nat.succ) (j+1) ↔ Allows bound j := by
  cases bound <;> simp [Allows]

private theorem residual_impossible_of_even {rows : List (Fin r)} {a : Matrix r c}
    {b : Fin r → Int} {i : Fin r} (hi : i ∈ rows) (oddTarget : b i % 2 = 1)
    (even : ∀ s, a i s = 2 * (a i s / 2)) (j : Nat) : ¬ Soluble (j+1) rows a b := by
  rintro ⟨x,h⟩
  have two : (2 : Int) ∣ (2 : Int)^(j+1) := ⟨(2 : Int)^j, by rw [Int.pow_succ,Int.mul_comm]⟩
  have d := Int.dvd_trans two (h i hi)
  have evenDot : (2 : Int) ∣ dot (List.finRange c) (a i) x :=
    dot_divisible _ _ _ _ (fun s _ => ⟨a i s / 2, even s⟩)
  have rhsEven := Int.dvd_add d evenDot
  rw [Int.sub_add_cancel] at rhsEven
  have zero := Int.dvd_iff_emod_eq_zero.mp rhsEven
  omega

private theorem thresholdAux_valid (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int)
    (j : Nat) : Soluble j rows a b ↔ Allows (thresholdAux rows a b) j := by
  fun_induction thresholdAux rows a b generalizing j
  · rename_i rows a b i s found reduced ih
    rw [← ih]
    have a_eq : reduced.1 = fun k => (eliminateRow a b i s k).1 :=
      funext fun _ => funext (packSystem_matrix _ _)
    have b_eq : reduced.2 = fun k => (eliminateRow a b i s k).2 :=
      funext (packSystem_target _)
    rw [a_eq,b_eq]
    exact
      elimination_soluble a b j i (oddEntry_some found).1 s (oddEntry_some found).2
  · rename_i rows a b he i hb
    cases j with
    | zero => exact ⟨fun _ => Nat.le_refl _, fun _ => zero_soluble rows a b⟩
    | succ j =>
      have hi := List.mem_of_find?_eq_some hb
      have oddRhs : odd (b i) = true := List.find?_some (p := fun k => odd (b k)) hb
      exact ⟨fun h => (residual_impossible_of_even hi (beq_iff_eq.mp oddRhs)
        (oddEntry_none he i hi) j h).elim, fun h => (Nat.not_succ_le_zero j h).elim⟩
  · rename_i rows a b he hb hz
    refine ⟨fun _ => trivial, fun _ => ⟨fun _ => 0, fun i hi => ?_⟩⟩
    have zero := (allZero_spec rows a b).mp hz i hi
    simp [zero.1, dot, List.map_const', List.sum_replicate_int]
  · rename_i rows a b he hb hz half ih
    cases j with
    | zero =>
      cases thresholdAux rows half.1 half.2 <;>
        simp [Allows, zero_soluble rows a b]
    | succ j =>
      rw [allows_map_succ, ← ih]
      have evenTarget (i : Fin r) (hi : i ∈ rows) : b i = 2 * (b i / 2) :=
        even_of_not_odd _ (List.find?_eq_none.mp hb i hi)
      have a_eq : half.1 = fun i s => a i s / 2 :=
        funext fun _ => funext (packSystem_matrix _ _)
      have b_eq : half.2 = fun i => b i / 2 := funext (packSystem_target _)
      rw [a_eq,b_eq]
      exact even_soluble_iff j (oddEntry_none he) evenTarget

theorem threshold_valid (j : Nat) (r c : Nat) (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    Soluble j (List.finRange r) a b ↔ Allows (threshold r c a b) j := by
  simpa only [threshold,packSystem_eq] using thresholdAux_valid (List.finRange r) a b j

/-- The last soluble exponent can also be certified by the systems
at that exponent and its successor. -/
theorem threshold_eq_some_iff (k : Nat) (r c : Nat) (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    threshold r c a b = some k ↔
      Soluble k (List.finRange r) a b ∧ ¬ Soluble (k+1) (List.finRange r) a b := by
  rw [threshold_valid,threshold_valid]
  cases t : threshold r c a b with
  | none => simp [Allows]
  | some e => simp only [Allows,Option.some.injEq]; omega

/-- Solvability over the localization of the integers at two, expressed
by clearing a common odd denominator. -/
def SolubleWithOddDenominator (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) : Prop :=
  ∃ (m : Int) (x : Fin c → Int), m % 2 = 1 ∧ ∀ i ∈ rows, dot (List.finRange c) (a i) x = m * b i

private theorem oddDenominator_soluble {rows : List (Fin r)} {a : Matrix r c} {b : Fin r → Int}
    (j : Nat) (h : SolubleWithOddDenominator rows a b) : Soluble j rows a b := by
  obtain ⟨m,x,oddM,exactEq⟩ := h
  let q := inverse m j
  refine ⟨fun s => q * x s, fun i hi => ?_⟩
  rw [dot_scale_right,exactEq i hi,← Int.mul_assoc,
    show b i - (q * m) * b i = (1 - q * m) * b i by rw [Int.sub_mul, Int.one_mul]]
  exact Int.dvd_mul_of_dvd_left (inverse_spec m oddM j)

private theorem elimination_oddDenominator {rows : List (Fin r)} (a : Matrix r c) (b : Fin r → Int)
    (i : Fin r) (s : Fin c) (ha : a i s % 2 = 1)
    (sol : SolubleWithOddDenominator (rows.erase i) (fun k => (eliminateRow a b i s k).1)
      (fun k => (eliminateRow a b i s k).2)) : SolubleWithOddDenominator rows a b := by
  obtain ⟨m, x, hm, solution⟩ := sol
  let residual (k : Fin r) := m * b k - dot (List.finRange c) (a k) x
  refine ⟨a i s * m, update (fun t => a i s * x t) s (a i s * x s + residual i),
    by rw [Int.mul_emod, ha, hm]; decide, fun k hk => ?_⟩
  have residualZero : a i s * residual k - a k s * residual i = 0 := by
    by_cases same : k = i
    · simp [same]
    · obtain ⟨d,hd,hb,entries⟩ := eliminateRow_spec a b i s k
      have reduced := elimination_residual a b i s k x d m hb entries
      change a i s * residual k - a k s * residual i = _ at reduced
      rw [reduced, solution k ((List.mem_erase_of_ne same).mpr hk), Int.sub_self, Int.mul_zero]
  rw [update_dot _ (List.nodup_finRange _) _ (List.mem_finRange s), dot_scale_right, Int.mul_assoc]
  simp only [residual, Int.mul_sub] at residualZero ⊢
  omega

private theorem thresholdAux_none {rows : List (Fin r)} {a : Matrix r c} {b : Fin r → Int}
    (h : thresholdAux rows a b = none) : SolubleWithOddDenominator rows a b := by
  fun_induction thresholdAux rows a b
  · rename_i rows a b i s found reduced ih
    have sol := ih h
    have a_eq : reduced.1 = fun k => (eliminateRow a b i s k).1 :=
      funext fun _ => funext (packSystem_matrix _ _)
    have b_eq : reduced.2 = fun k => (eliminateRow a b i s k).2 :=
      funext (packSystem_target _)
    exact elimination_oddDenominator a b i s (oddEntry_some found).2
      (by simpa only [a_eq,b_eq] using sol)
  · contradiction
  · rename_i rows a b he hb hz
    refine ⟨1, fun _ => 0, by decide, fun i hi => ?_⟩
    have zero := (allZero_spec rows a b).mp hz i hi
    simp [zero.1, dot, List.map_const', List.sum_replicate_int]
  · rename_i rows a b he hb hz packed ih
    obtain ⟨m,x,oddM,solution⟩ := ih (Option.map_eq_none_iff.mp h)
    refine ⟨m,x,oddM,fun i hi => ?_⟩
    have evenTarget : b i = 2 * (b i / 2) := even_of_not_odd _ (List.find?_eq_none.mp hb i hi)
    have same := dot_congr (List.finRange _) (a i) (fun s => 2 * (a i s / 2)) x
      (fun s _ => oddEntry_none he i hi s)
    have half := solution i hi
    have row : packed.1 i = fun s => a i s / 2 := funext (packSystem_matrix _ _)
    have target : packed.2 i = b i / 2 := packSystem_target _ _
    rw [row,target] at half
    conv => rhs; rw [evenTarget]
    rw [same, dot_scale, half]
    ac_rfl

/-- An uncapped threshold is equivalent to an exact solution with a
common odd denominator. -/
theorem threshold_none_iff (r c : Nat) (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    threshold r c a b = none ↔ SolubleWithOddDenominator (List.finRange r) a b := by
  constructor
  · intro h
    exact thresholdAux_none (by simpa only [threshold,packSystem_eq] using h)
  · intro h
    cases t : threshold r c a b with
    | none => rfl
    | some k =>
      have allowed := (threshold_valid (k+1) r c a b).mp (oddDenominator_soluble (k+1) h)
      rw [t] at allowed
      exact (Nat.not_succ_le_self k allowed).elim

private theorem dot_single_entry {r c : Nat} (a : Matrix r c) (x : Fin c → Int)
    (i : Fin r) (s : Fin c) (off : ∀ t, t ≠ s → a i t = 0) :
    dot (List.finRange c) (a i) x = a i s * x s := by
  let cols := List.finRange c
  rw [dot_erase cols s (List.mem_finRange s)]
  have zeroDot : dot (cols.erase s) (a i) x = dot (cols.erase s) (fun _ => 0) x :=
    dot_congr _ _ _ _ (fun t ht => off t (erased_ne (List.nodup_finRange c) ht))
  rw [zeroDot]
  simp only [dot,Int.zero_mul,List.map_const',List.sum_replicate_int,Int.mul_zero,Int.add_zero]

/-- Take a cross difference of two dot products with the same weights. -/
theorem dot_cross (xs : List ι) (a b w : ι → Int) (u v : Int) :
    dot xs (fun i => a i * v - b i * u) w = dot xs a w * v - dot xs b w * u := by
  simp only [Int.mul_comm _ v,Int.mul_comm _ u,dot_sub,dot_scale]

private theorem scalarCrossIdentity (p a b t x : Int) :
    p * (b - a * x) - a * (t - p * x) = p * b - a * t := by
  simp only [Int.mul_sub]
  have same : p * (a * x) = a * (p * x) := by ac_rfl
  omega

private theorem soluble_iff_one_column_residual (j : Nat) (a : Matrix r c) (b : Fin r → Int)
    (s : Fin c) (sole : ∀ t, t = s) (i : Fin r) (oddPivot : a i s % 2 = 1) :
    Soluble j (List.finRange r) a b ↔
      ∀ k, (2 : Int)^j ∣ a i s * b k - a k s * b i := by
  have scalar (k : Fin r) (x : Fin c → Int) :
      dot (List.finRange c) (a k) x = a k s * x s :=
    dot_single_entry a x k s (fun t hn => (hn (sole t)).elim)
  constructor
  · rintro ⟨x,eq⟩ k
    have atRow := eq k (List.mem_finRange k)
    have atPivot := eq i (List.mem_finRange i)
    rw [scalar] at atRow atPivot
    rw [← scalarCrossIdentity (a i s) (a k s) (b k) (b i) (x s)]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right atRow) (Int.dvd_mul_of_dvd_right atPivot)
  · intro residual
    let q := inverse (a i s) j
    let x := q * b i
    have atPivot : (2 : Int)^j ∣ b i - a i s * x := by
      have identity : b i - a i s * x = (1 - q * a i s) * b i := by
        rw [Int.sub_mul,Int.one_mul]
        congr 1
        dsimp only [x]
        ac_rfl
      rw [identity]
      exact Int.dvd_mul_of_dvd_left (inverse_spec _ oddPivot j)
    refine ⟨fun _ => x,fun k _ => ?_⟩
    rw [scalar,← odd_mul_dvd j _ _ oddPivot]
    have cross := residual k
    rw [← scalarCrossIdentity (a i s) (a k s) (b k) (b i) x] at cross
    simpa only [Int.sub_add_cancel] using
      (Int.dvd_add cross (Int.dvd_mul_of_dvd_right (b := a k s) atPivot))

private theorem threshold_positive_unit_pivot (a : Matrix r c) (b : Fin r → Int)
    (unitTarget : ∀ i, (b i).natAbs ≤ 1) (e : Nat) (finite : threshold r c a b = some e)
    (positive : 0 < e) :
    ∃ (i : Fin r) (s : Fin c), b i ≠ 0 ∧ a i s % 2 = 1 := by
  classical
  have nonzero : ∃ i, b i ≠ 0 := by
    apply Classical.byContradiction
    intro absent
    have unlimited := (threshold_none_iff r c a b).mpr
      ⟨1,fun _ => 0,by decide,fun i _ => by
        have zero : b i = 0 := Classical.byContradiction fun h => absent ⟨i,h⟩
        simp [dot,zero,List.map_const',List.sum_replicate_int]⟩
    rw [unlimited] at finite
    contradiction
  obtain ⟨i,hi⟩ := nonzero
  suffices ∃ s, a i s % 2 = 1 by
    obtain ⟨s,hs⟩ := this
    exact ⟨i,s,hi,hs⟩
  apply Classical.byContradiction
  intro absent
  have atOne := (threshold_valid 1 r c a b).mpr (by rw [finite]; exact positive)
  obtain ⟨x,eq⟩ := atOne
  have parity := eq i (List.mem_finRange i)
  have evenDot : (2 : Int) ∣ dot (List.finRange c) (a i) x := by
    apply dot_divisible
    intro s _
    have even := even_of_not_odd (a i s) (fun h => absent ⟨s,beq_iff_eq.mp h⟩)
    exact ⟨a i s / 2,even⟩
  have evenTarget : (2 : Int) ∣ b i := by
    simpa only [Int.pow_one,Int.sub_add_cancel] using Int.dvd_add parity evenDot
  have even := Int.dvd_iff_emod_eq_zero.mp evenTarget
  have small := unitTarget i
  omega

/-- In a one-column system with unit targets and finite positive threshold,
two rows give a cross difference divisible precisely up to that threshold. -/
theorem threshold_one_column_residual (a : Matrix r c) (b : Fin r → Int) (width : c = 1)
    (unitTarget : ∀ i, (b i).natAbs ≤ 1) (e : Nat) (finite : threshold r c a b = some e)
    (positive : 0 < e) :
    ∃ (i k : Fin r) (s : Fin c), b i ≠ 0 ∧
      (2 : Int)^e ∣ a i s * b k - a k s * b i ∧
      ¬ (2 : Int)^(e+1) ∣ a i s * b k - a k s * b i := by
  obtain ⟨i,s,hi,oddPivot⟩ := threshold_positive_unit_pivot a b unitTarget e finite positive
  have sole (t : Fin c) : t = s := Fin.ext (by have := t.isLt; have := s.isLt; omega)
  have endpoint := (threshold_eq_some_iff e r c a b).mp finite
  have atEnd := (soluble_iff_one_column_residual e a b s sole i oddPivot).mp endpoint.1
  have afterEnd : ¬ ∀ k, (2 : Int)^(e+1) ∣ a i s * b k - a k s * b i :=
    fun all => endpoint.2 ((soluble_iff_one_column_residual (e+1) a b s sole i oddPivot).mpr all)
  obtain ⟨k,hk⟩ := Classical.not_forall.mp afterEnd
  exact ⟨i,k,s,hi,atEnd k,hk⟩

private theorem scalar_endpoint_witness (a : Matrix r 1) (b : Fin r → Int) (e : Nat)
    (atEnd : Soluble e (List.finRange r) a b)
    (afterEnd : ¬ Soluble (e+1) (List.finRange r) a b) :
    (∃ i, b i ≠ 0 ∧ (2 : Int)^e ∣ b i) ∨
      ∃ i k, a i 0 * b k - a k 0 * b i ≠ 0 ∧ (2 : Int)^e ∣ a i 0 * b k - a k 0 * b i := by
  classical
  have sole (t : Fin 1) : t = 0 := Subsingleton.elim _ _
  by_cases pivot : ∃ i, a i 0 % 2 = 1
  · obtain ⟨i,oddPivot⟩ := pivot
    have all := (soluble_iff_one_column_residual e a b 0 sole i oddPivot).mp atEnd
    have fails : ¬ ∀ k, (2 : Int)^(e+1) ∣ a i 0 * b k - a k 0 * b i :=
      fun h => afterEnd ((soluble_iff_one_column_residual (e+1) a b 0 sole i oddPivot).mpr h)
    obtain ⟨k,hk⟩ := Classical.not_forall.mp fails
    exact .inr ⟨i,k,fun h => hk (h ▸ Int.dvd_zero _),all k⟩
  have ea (i : Fin r) (s : Fin 1) : a i s = 2 * (a i s / 2) := by
    rw [sole s]
    exact even_of_not_odd _ (fun h => pivot ⟨i,beq_iff_eq.mp h⟩)
  by_cases oddTarget : ∃ i, b i % 2 = 1
  · obtain ⟨i,hi⟩ := oddTarget
    cases e with
    | zero => exact .inl ⟨i,by omega,by simp⟩
    | succ j =>
      obtain ⟨x,hx⟩ := atEnd
      have lower : (2 : Int) ∣ (2 : Int)^(j+1) :=
        ⟨(2 : Int)^j,by rw [Int.pow_succ,Int.mul_comm]⟩
      have evenResidual := Int.dvd_trans lower (hx i (List.mem_finRange i))
      have evenDot : (2 : Int) ∣ dot (List.finRange 1) (a i) x :=
        dot_divisible _ _ _ _ (fun s _ => ⟨_,ea i s⟩)
      have even : (2 : Int) ∣ b i := by
        simpa only [Int.sub_add_cancel] using Int.dvd_add evenResidual evenDot
      exact False.elim (by have := Int.dvd_iff_emod_eq_zero.mp even; omega)
  have eb (i : Fin r) : b i = 2 * (b i / 2) :=
    even_of_not_odd _ (fun h => oddTarget ⟨i,beq_iff_eq.mp h⟩)
  have reduce (j : Nat) :=
    even_soluble_iff (rows := List.finRange r) j (fun i _ => ea i) (fun i _ => eb i)
  cases e with
  | zero => exact (afterEnd ((reduce 0).mpr (zero_soluble ..))).elim
  | succ j =>
    have atHalf := (reduce j).mp atEnd
    have afterHalf : ¬ Soluble (j+1) (List.finRange r)
        (fun i s => a i s / 2) (fun i => b i / 2) := fun h => afterEnd ((reduce (j+1)).mpr h)
    rcases scalar_endpoint_witness (fun i s => a i s / 2) (fun i => b i / 2) j atHalf afterHalf with
      ⟨i,nonzero,divides⟩ | ⟨i,k,nonzero,divides⟩
    · refine .inl ⟨i,?_,?_⟩
      · rw [eb i]
        exact Int.mul_ne_zero (by decide) nonzero
      · conv => rhs; rw [eb i]
        rw [Int.pow_succ,Int.mul_comm ((2 : Int)^j) 2,even_multiple_iff]
        exact divides
    · let d := a i 0 / 2 * (b k / 2) - a k 0 / 2 * (b i / 2)
      have scaled : a i 0 * b k - a k 0 * b i = 2 * (2 * d) := by
        conv => lhs; rw [ea i 0,ea k 0,eb i,eb k]
        simp only [d,Int.mul_sub]
        congr 1 <;> ac_rfl
      refine .inr ⟨i,k,?_⟩
      rw [scaled,Int.pow_succ,Int.mul_comm ((2 : Int)^j) 2,even_multiple_iff]
      exact ⟨Int.mul_ne_zero (by decide) (Int.mul_ne_zero (by decide) nonzero),
        Int.dvd_mul_of_dvd_right divides⟩
termination_by e

/-- The determinant of the selected two coefficient columns and the target
column on three rows, with its sign fixed by the displayed expansion. -/
def augmentedTwoColumnMinor (a : Matrix r c) (b : Fin r → Int)
    (i j k : Fin r) (s t : Fin c) : Int :=
  a j t * (a i s * b k - a k s * b i) -
    a k t * (a i s * b j - a j s * b i) +
    a i t * (a k s * b j - a j s * b k)

/-- Integer obstruction of degree at most two in the coefficient columns. -/
def SmallColumnObstruction (a : Matrix r c) (b : Fin r → Int) (e : Nat) : Prop :=
  (∃ i k s, b i ≠ 0 ∧
    a i s * b k - a k s * b i ≠ 0 ∧ (2 : Int)^e ∣ a i s * b k - a k s * b i) ∨
  ∃ i j k s t, b i ≠ 0 ∧ s ≠ t ∧
    augmentedTwoColumnMinor a b i j k s t ≠ 0 ∧
    (2 : Int)^e ∣ augmentedTwoColumnMinor a b i j k s t

private theorem soluble_iff_two_column_cross (j : Nat) (a : Matrix r c) (b : Fin r → Int)
    (i : Fin r) (s t : Fin c) (allColumns : ∀ u, u = s ∨ u = t)
    (oddPivot : a i s % 2 = 1) :
    Soluble j (List.finRange r) a b ↔ Soluble j (List.finRange r)
      (c := 1) (fun k _ => a i s * a k t - a k s * a i t) (fun k => a i s * b k - a k s * b i) := by
  let d k := a i s * a k t - a k s * a i t
  let z k := a i s * b k - a k s * b i
  have scalar (k : Fin r) (x : Fin c → Int) :
      ((2 : Int)^j ∣ (eliminateRow a b i s k).2 -
        dot (List.finRange c) (eliminateRow a b i s k).1 x) ↔
        (2 : Int)^j ∣ z k - d k * x t := by
    obtain ⟨factor,oddFactor,hz,hd⟩ := eliminateRow_spec a b i s k
    have off (u : Fin c) (hu : u ≠ t) : (eliminateRow a b i s k).1 u = 0 := by
      obtain same | same := allColumns u
      · rw [same]
        have product : factor * (eliminateRow a b i s k).1 s = 0 := by
          simpa only [Int.mul_comm (a k s) (a i s),Int.sub_self] using (hd s).symm
        exact (Int.mul_eq_zero.mp product).resolve_left (by omega)
      · exact (hu same).elim
    rw [dot_single_entry (fun _ : Fin 1 => (eliminateRow a b i s k).1) x 0 t off]
    change _ ↔ (2 : Int)^j ∣ (a i s * b k - a k s * b i) - (a i s * a k t - a k s * a i t) * x t
    rw [hz,hd t,Int.mul_assoc,← Int.mul_sub,odd_mul_dvd _ _ _ oddFactor]
  have eval (k : Fin r) (x : Fin 1 → Int) :
      dot (List.finRange 1) (fun _ => d k) x = d k * x 0 := by
    change d k * x 0 + 0 = _
    exact Int.add_zero _
  change _ ↔ Soluble j (List.finRange r) (fun k _ => d k) z
  rw [elimination_soluble a b j i (List.mem_finRange i) s oddPivot]
  constructor
  · rintro ⟨x,h⟩
    refine ⟨fun _ => x t,fun k hk => ?_⟩
    rw [eval]
    by_cases same : k = i
    · subst k
      simp [d,z]
    · exact (scalar k x).mp (h k ((List.mem_erase_of_ne same).mpr hk))
  · rintro ⟨x,h⟩
    refine ⟨fun _ => x 0,fun k hk => (scalar k (fun _ => x 0)).mpr ?_⟩
    simpa only [eval] using h k (List.mem_of_mem_erase hk)

private theorem cross_minor_identity (a : Matrix r c) (b : Fin r → Int)
    (i j k : Fin r) (s t : Fin c) :
    (a i s * a j t - a j s * a i t) * (a i s * b k - a k s * b i) -
      (a i s * a k t - a k s * a i t) * (a i s * b j - a j s * b i) =
        a i s * augmentedTwoColumnMinor a b i j k s t := by
  simp only [augmentedTwoColumnMinor,Int.mul_sub,Int.sub_mul,Int.mul_add]
  simp only [Int.mul_comm,Int.mul_left_comm]
  omega

/-- A finite positive threshold on at most two variables is certified
by a nonzero cross difference or augmented minor divisible by its order. -/
theorem threshold_small_column_obstruction (a : Matrix r c) (b : Fin r → Int) (width : c ≤ 2)
    (unitTarget : ∀ i, (b i).natAbs ≤ 1) (e : Nat) (finite : threshold r c a b = some e)
    (positive : 0 < e) : SmallColumnObstruction a b e := by
  obtain ⟨i,s,hi,oddPivot⟩ := threshold_positive_unit_pivot a b unitTarget e finite positive
  by_cases single : c = 1
  · obtain ⟨k,l,t,hk,divides,fails⟩ := threshold_one_column_residual a b single unitTarget e finite positive
    exact .inl ⟨k,l,t,hk,fun h => fails (h ▸ Int.dvd_zero _),divides⟩
  have two : c = 2 := by have := s.isLt; omega
  let t : Fin c := ⟨1 - s.val,by omega⟩
  have different : s ≠ t := fun h => by
    have same := congrArg Fin.val h
    have := s.isLt
    change s.val = 1 - s.val at same
    omega
  have allColumns (u : Fin c) : u = s ∨ u = t := by
    by_cases same : u = s
    · exact .inl same
    · have diff : u.val ≠ s.val := fun h => same (Fin.ext h)
      have := u.isLt
      have := s.isLt
      exact .inr (Fin.ext (by change u.val = 1 - s.val; omega))
  let d : Matrix r 1 := fun k _ => a i s * a k t - a k s * a i t
  let z := fun k => a i s * b k - a k s * b i
  have reduced (j : Nat) : Soluble j (List.finRange r) a b ↔ Soluble j (List.finRange r) d z :=
    soluble_iff_two_column_cross j a b i s t allColumns oddPivot
  have endpoint := (threshold_eq_some_iff e r c a b).mp finite
  rcases scalar_endpoint_witness d z e ((reduced e).mp endpoint.1)
      (fun h => endpoint.2 ((reduced (e+1)).mpr h)) with ⟨k,nonzero,divides⟩ | ⟨j,k,nonzero,divides⟩
  · exact .inl ⟨i,k,s,hi,nonzero,divides⟩
  · have identity : d j 0 * z k - d k 0 * z j = a i s * augmentedTwoColumnMinor a b i j k s t :=
      cross_minor_identity a b i j k s t
    rw [identity] at nonzero divides
    exact .inr ⟨i,j,k,s,t,hi,different,fun h => nonzero (by rw [h,Int.mul_zero]),
      (odd_mul_dvd _ _ _ oddPivot).mp divides⟩

/-- Grouping weighted columns by a finite index gives the dot product
of the original row with the pulled-back vector. -/
theorem dot_grouped_columns (group : Fin c → Fin d) (a scale : Fin c → Int) (y : Fin d → Int) :
    dot (List.finRange d)
        (fun j => dot (List.finRange c) a (fun s => if group s = j then scale s else 0)) y =
      dot (List.finRange c) a (fun s => scale s * y (group s)) := by
  have expand (cols : List (Fin c)) :
      dot (List.finRange d) (fun j => dot cols a (fun s => if group s = j then scale s else 0)) y =
        dot cols a (fun s => scale s * y (group s)) := by
    induction cols with
    | nil =>
      simp [dot,List.map_const',List.sum_replicate_int]
    | cons s cols ih =>
      let head (j : Fin d) := a s * (if group s = j then scale s else 0)
      let tail (j : Fin d) := dot cols a (fun t => if group t = j then scale t else 0)
      have split :
          dot (List.finRange d) (fun j => head j + tail j) y =
            dot (List.finRange d) head y + dot (List.finRange d) tail y := by
        rw [dot_comm (List.finRange d) _ y,dot_add_right,dot_comm (List.finRange d) y head,
          dot_comm (List.finRange d) y tail]
      have single := dot_single_entry (fun _ : Fin 1 => head) y 0 (group s) (fun j ne => by
        simp [head,Ne.symm ne])
      change dot (List.finRange d) (fun j => head j + tail j) y =
        a s * (scale s * y (group s)) + dot cols a (fun t => scale t * y (group t))
      rw [split,single,Int.mul_assoc]
      simp only [ite_true]
      rw [show dot (List.finRange d) tail y = _ from ih]
  exact expand _

private def centeredResidueFour (x : Int) : Int :=
  if x % 4 = 3 then -1 else x % 4

private theorem centeredResidueFour_of_congruent (x y : Int) (lo : -1 ≤ y) (hi : y ≤ 1)
    (congruent : (4 : Int) ∣ y - x) : centeredResidueFour x = y := by
  obtain ⟨k,hk⟩ := congruent
  unfold centeredResidueFour
  split <;> omega

/-- For a matrix with unit entries and at most one nonzero entry per
row, a mod-four solution with unit-bounded targets lifts to an exact
integer solution. -/
theorem integral_solution_of_sparse_rows_modFour {r c : Nat} (rows : List (Fin r))
    (a : Matrix r c) (b : Fin r → Int)
    (sparse : ∀ i ∈ rows, ∀ s t, a i s ≠ 0 → a i t ≠ 0 → s = t)
    (unitMatrix : ∀ i ∈ rows, ∀ s, -1 ≤ a i s ∧ a i s ≤ 1)
    (unitTarget : ∀ i ∈ rows, -1 ≤ b i ∧ b i ≤ 1)
    (solution : Soluble 2 rows a b) :
    ∃ x : Fin c → Int, ∀ i ∈ rows, dot (List.finRange c) (a i) x = b i := by
  obtain ⟨x,modular⟩ := solution
  refine ⟨fun s => centeredResidueFour (x s),fun i hi => ?_⟩
  have congruent : (4 : Int) ∣ b i - dot (List.finRange c) (a i) x := modular i hi
  obtain ⟨bLo,bHi⟩ := unitTarget i hi
  by_cases has : ∃ s, a i s ≠ 0
  · obtain ⟨s,nonzero⟩ := has
    have off (t : Fin c) (different : t ≠ s) : a i t = 0 := by
      apply Classical.byContradiction
      intro notZero
      exact different (sparse i hi t s notZero nonzero)
    rw [dot_single_entry a x i s off] at congruent
    rw [dot_single_entry a _ i s off]
    obtain ⟨lo,upper⟩ := unitMatrix i hi s
    by_cases plus : a i s = 1
    · simp only [plus,Int.one_mul] at congruent ⊢
      exact centeredResidueFour_of_congruent (x s) (b i) bLo bHi congruent
    · have minus : a i s = -1 := by omega
      rw [minus,Int.neg_mul,Int.one_mul] at congruent ⊢
      have negTarget : (4 : Int) ∣ -b i - x s := by
        have dvd := Int.dvd_neg.mpr congruent
        rwa [show -(b i - -x s) = -b i - x s by omega] at dvd
      rw [centeredResidueFour_of_congruent (x s) (-b i) (by omega) (by omega) negTarget,Int.neg_neg]
  · have all (s : Fin c) : a i s = 0 := Classical.byContradiction (fun h => has ⟨s,h⟩)
    have zeroDot (y : Fin c → Int) : dot (List.finRange c) (a i) y = 0 := by
      rw [dot_congr _ _ (fun _ => 0) _ (fun s _ => all s)]
      simp only [dot,Int.zero_mul,List.map_const',List.sum_replicate_int,Int.mul_zero]
    rw [zeroDot x,Int.sub_zero] at congruent
    rw [zeroDot]
    have emod := Int.dvd_iff_emod_eq_zero.mp congruent
    omega

/-- A finite threshold at least two for a unit-bounded integer system
requires two nonzero entries in some row. -/
theorem exists_overlapping_row_of_threshold_at_least_two {r c : Nat}
    (a : Fin r → Fin c → Int) (b : Fin r → Int) (k : Nat)
    (thresholdEq : threshold r c a b = some k) (atLeast : 2 ≤ k)
    (unitMatrix : ∀ i s, -1 ≤ a i s ∧ a i s ≤ 1)
    (unitTarget : ∀ i, -1 ≤ b i ∧ b i ≤ 1) :
    ∃ i s t, s ≠ t ∧ a i s ≠ 0 ∧ a i t ≠ 0 := by
  apply Classical.byContradiction
  intro absent
  have sparse (i : Fin r) (_ : i ∈ List.finRange r) (s t : Fin c)
      (hs : a i s ≠ 0) (ht : a i t ≠ 0) : s = t := by
    exact Classical.byContradiction (fun ne => absent ⟨i,s,t,ne,hs,ht⟩)
  have soluble := (threshold_valid 2 r c a b).mpr (by rwa [thresholdEq])
  obtain ⟨x,exactEq⟩ := integral_solution_of_sparse_rows_modFour (List.finRange r) a b sparse
    (fun i _ s => unitMatrix i s) (fun i _ => unitTarget i) soluble
  have all := (threshold_none_iff r c a b).mpr
    ⟨1,x,by decide,fun i hi => by simpa only [Int.one_mul] using exactEq i hi⟩
  rw [thresholdEq] at all
  contradiction

private def BoundedData (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) (bits : Nat) : Prop :=
  ∀ i ∈ rows, (b i).natAbs ≤ 2^bits ∧ ∀ s, (a i s).natAbs ≤ 2^bits

private theorem elimination_abs_bound (bits : Nat) (a b c d : Int)
    (ha : a.natAbs ≤ 2^bits) (hb : b.natAbs ≤ 2^bits)
    (hc : c.natAbs ≤ 2^bits) (hd : d.natAbs ≤ 2^bits) :
    (a*b-c*d).natAbs ≤ 2^(2*bits+1) := by
  calc
    (a*b-c*d).natAbs ≤ (a*b).natAbs + (c*d).natAbs := Int.natAbs_sub_le _ _
    _ ≤ (2^bits)*(2^bits) + (2^bits)*(2^bits) := by
      simp only [Int.natAbs_mul]
      exact Nat.add_le_add (Nat.mul_le_mul ha hb) (Nat.mul_le_mul hc hd)
    _ = 2^(2*bits+1) := by
      rw [← Nat.pow_add,Nat.pow_succ,Nat.mul_two,Nat.two_mul]

private theorem bounded_elimination {rows : List (Fin r)} {a : Matrix r c} {b : Fin r → Int}
    {i : Fin r} (hi : i ∈ rows) (s : Fin c) (bits : Nat) (bounded : BoundedData rows a b bits) :
    BoundedData (rows.erase i) (eliminationMatrix a b i s).1 (eliminationMatrix a b i s).2 (2*bits+1) := by
  intro k hk
  have inRows := List.mem_of_mem_erase hk
  simp only [eliminationMatrix,packSystem_matrix,packSystem_target,eliminateRow]
  exact ⟨Nat.le_trans (Int.natAbs_ediv_le_natAbs ..)
      (elimination_abs_bound bits _ _ _ _ ((bounded i hi).2 s) (bounded k inRows).1
        ((bounded k inRows).2 s) (bounded i hi).1),
    fun t => Nat.le_trans (Int.natAbs_ediv_le_natAbs ..)
      (elimination_abs_bound bits _ _ _ _ ((bounded i hi).2 s) ((bounded k inRows).2 t)
        ((bounded k inRows).2 s) ((bounded i hi).2 t))⟩

private theorem erase_eliminated_column {rows : List (Fin r)} {columns : List (Fin c)}
    {a : Matrix r c} {b : Fin r → Int} {i : Fin r} (hi : i ∈ rows) (s : Fin c)
    (off : ∀ k ∈ rows, ∀ t, t ∉ columns → a k t = 0) :
    ∀ k ∈ rows.erase i, ∀ t, t ∉ columns.erase s → (eliminationMatrix a b i s).1 k t = 0 := by
  intro k hk t ht
  have inRows := List.mem_of_mem_erase hk
  have zeroTerm : a i s * a k t - a k s * a i t = 0 := by
    by_cases same : t = s
    · simp [same,Int.mul_comm]
    · have old : t ∉ columns := fun h => ht ((List.mem_erase_of_ne same).mpr h)
      rw [off k inRows t old,off i hi t old,Int.mul_zero,Int.mul_zero,Int.sub_self]
  obtain ⟨d,hd,_,eq⟩ := eliminateRow_spec a b i s k
  have dz : d * (eliminateRow a b i s k).1 t = 0 := (eq t).symm.trans zeroTerm
  have dNe : d ≠ 0 := by
    intro h
    rw [h] at hd
    contradiction
  simpa only [eliminationMatrix,packSystem_matrix] using (Int.mul_eq_zero.mp dz).resolve_left dNe

private theorem bounded_half {rows : List (Fin r)} {a : Matrix r c} {b : Fin r → Int}
    (j : Nat) (he : oddEntry rows a = none) (hb : rows.find? (fun i => odd (b i)) = none)
    (bounded : BoundedData rows a b (j+1)) :
    BoundedData rows (halfSystem a b).1 (halfSystem a b).2 j := by
  have half (x : Int) (even : x = 2 * (x / 2)) (h : x.natAbs ≤ 2^(j+1)) :
      (x / 2).natAbs ≤ 2^j := by
    have eq := congrArg Int.natAbs even
    rw [Int.natAbs_mul,show (2 : Int).natAbs = 2 by rfl] at eq
    rw [eq,Nat.pow_succ,Nat.mul_two] at h
    omega
  intro i hi
  simp only [halfSystem,packSystem_matrix,packSystem_target]
  exact ⟨half _ (even_of_not_odd _ (List.find?_eq_none.mp hb i hi)) (bounded i hi).1,
    fun s => half _ (oddEntry_none he i hi s) ((bounded i hi).2 s)⟩

private theorem bounded_even_zero {rows : List (Fin r)} {a : Matrix r c} {b : Fin r → Int}
    (he : oddEntry rows a = none) (hb : rows.find? (fun i => odd (b i)) = none)
    (bounded : BoundedData rows a b 0) : allZero rows a b = true := by
  have zero (x : Int) (even : x = 2 * (x / 2)) (h : x.natAbs ≤ 2^0) : x = 0 := by
    have eq := congrArg Int.natAbs even
    rw [Int.natAbs_mul,show (2 : Int).natAbs = 2 by rfl] at eq
    rw [eq,Nat.pow_zero] at h
    have hz : (x/2).natAbs = 0 := by omega
    rw [Int.natAbs_eq_zero.mp hz,Int.mul_zero] at even
    exact even
  refine (allZero_spec ..).mpr (fun i hi => ?_)
  exact ⟨zero _ (even_of_not_odd _ (List.find?_eq_none.mp hb i hi)) (bounded i hi).1,
    fun s => zero _ (oddEntry_none he i hi s) ((bounded i hi).2 s)⟩

private theorem thresholdAux_exponent_bound (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int)
    (columns : List (Fin c)) (bits e : Nat) (bounded : BoundedData rows a b bits)
    (off : ∀ i ∈ rows, ∀ s, s ∉ columns → a i s = 0)
    (finite : thresholdAux rows a b = some e) : e+1 ≤ 2^columns.length * (bits+1) := by
  fun_induction thresholdAux rows a b generalizing columns bits e
  · rename_i rows a b i s found reduced ih
    obtain ⟨hi,odd⟩ := oddEntry_some found
    have present : s ∈ columns := by
      apply Classical.byContradiction
      intro absent
      rw [off i hi s absent] at odd
      contradiction
    have inductionBound := ih (columns.erase s) (2*bits+1) e
      (bounded_elimination hi s bits bounded) (erase_eliminated_column hi s off) finite
    have lengths : columns.length = (columns.erase s).length + 1 := by
      rw [List.length_erase_of_mem present]
      have := List.length_pos_of_mem present
      omega
    have eq : 2^(columns.erase s).length * ((2*bits+1)+1) = 2^columns.length * (bits+1) := by
      rw [lengths,Nat.pow_succ,Nat.mul_assoc]
      congr 1
    exact eq ▸ inductionBound
  · have eq := Option.some.inj finite
    subst e
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
  · contradiction
  · rename_i rows a b he hb nonzero half ih
    cases t : thresholdAux rows half.1 half.2 with
    | none => simp [t] at finite
    | some k =>
      have eq : k+1 = e := Option.some.inj (by simpa only [t,Option.map_some] using finite)
      subst e
      cases bits with
      | zero => exact (nonzero (bounded_even_zero he hb bounded)).elim
      | succ j =>
        have inductionBound := ih columns j k (bounded_half j he hb bounded) (by
          intro i hi s outside
          simp [half,halfSystem,packSystem_matrix,off i hi s outside]) t
        have positive : 0 < (2 : Nat)^columns.length := Nat.pow_pos (by decide)
        rw [show j+1+1 = (j+1)+1 by rfl,Nat.mul_add,Nat.mul_one]
        omega

/-- A finite threshold for entries bounded in magnitude by 2^bits is
strictly below 2^c times (bits+1), where c is the number of columns.
An odd pivot removes a column and at most doubles the entry bit bound
plus one. A global halving consumes one unit of the bit bound. -/
theorem threshold_exponent_bound {r c : Nat} (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (bits e : Nat) (bounded : ∀ i, (b i).natAbs ≤ 2^bits ∧ ∀ s, (a i s).natAbs ≤ 2^bits)
    (finite : threshold r c a b = some e) : e+1 ≤ 2^c * (bits+1) := by
  have bound := thresholdAux_exponent_bound (List.finRange r) a b
    (List.finRange c) bits e (fun i _ => bounded i)
    (fun _ _ s outside => (outside (List.mem_finRange s)).elim)
    (by simpa only [threshold,packSystem_eq] using finite)
  simpa only [List.length_finRange] using bound

end Threshold

section RationalElimination

/-- A common denominator and integer numerators, or an integral separating functional. -/
abbrev RationalCertificate (r c : Nat) := Sum (Int × (Fin c → Int)) (Fin r → Int)

/-- The numerators solve the scaled system, or the functional kills the columns and detects the target. -/
def RationalValid (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) :
    RationalCertificate r c → Prop
  | .inl (m,x) => m ≠ 0 ∧ ∀ i ∈ rows, dot (List.finRange c) (a i) x = m * b i
  | .inr w => (∀ s, dot rows w (fun i => a i s) = 0) ∧ dot rows w b ≠ 0

private def rationalPivot (rows : List (Fin r)) (a : Matrix r c) : Option (Fin r × Fin c) :=
  rows.findSome? fun i => ((List.finRange c).find? fun s => a i s != 0).map fun s => (i,s)

private theorem rationalPivot_some {rows : List (Fin r)} {a : Matrix r c} {i : Fin r} {s : Fin c}
    (found : rationalPivot rows a = some (i,s)) : i ∈ rows ∧ a i s ≠ 0 := by
  obtain ⟨k,inside,hit⟩ := List.exists_of_findSome?_eq_some found
  cases h : (List.finRange c).find? (fun t => a k t != 0) with
  | none => simp [h] at hit
  | some t =>
    simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨inside,by simpa using List.find?_some h⟩

private theorem rationalPivot_none {rows : List (Fin r)} {a : Matrix r c}
    (absent : rationalPivot rows a = none) (i : Fin r) (hi : i ∈ rows) (s : Fin c) : a i s = 0 := by
  have missing := List.findSome?_eq_none_iff.mp absent i hi
  have noColumn : (List.finRange c).find? (fun t => a i t != 0) = none :=
    Option.map_eq_none_iff.mp missing
  simpa using List.find?_eq_none.mp noColumn s (List.mem_finRange s)

private def rationalFactors (pivot entry : Int) : Int × Int :=
  let divisor : Int := Int.gcd pivot entry
  (pivot / divisor,entry / divisor)

private def rationalRow (a : Matrix r c) (b : Fin r → Int) (i : Fin r) (s : Fin c) (k : Fin r) :
    (Fin c → Int) × Int :=
  let (p,q) := rationalFactors (a i s) (a k s)
  (fun t => p * a k t - q * a i t,p * b k - q * b i)

private theorem rationalRow_residual (a : Matrix r c) (b : Fin r → Int)
    (i : Fin r) (s : Fin c) (k : Fin r) (x : Fin c → Int) (m : Int) :
    let residual (t : Fin r) := m * b t - dot (List.finRange c) (a t) x
    let factors := rationalFactors (a i s) (a k s)
    m * (rationalRow a b i s k).2 - dot (List.finRange c) (rationalRow a b i s k).1 x =
      factors.1 * residual k - factors.2 * residual i := by
  simp only [rationalRow,dot_sub,dot_scale,Int.mul_sub]
  have commute (z t : Int) : m * (z * t) = z * (m * t) := by ac_rfl
  rw [commute,commute]
  omega

private theorem rationalRow_cross_residual (a : Matrix r c) (b : Fin r → Int)
    (i : Fin r) (s : Fin c) (k : Fin r) (x : Fin c → Int) (m : Int) :
    let residual (t : Fin r) := m * b t - dot (List.finRange c) (a t) x
    a i s * residual k - a k s * residual i =
      (Int.gcd (a i s) (a k s) : Int) *
        (m * (rationalRow a b i s k).2 - dot (List.finRange c) (rationalRow a b i s k).1 x) := by
  let p := a i s
  let q := a k s
  let d : Int := Int.gcd p q
  have left : d * (p / d) = p := Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
  have right : d * (q / d) = q := Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
  rw [rationalRow_residual]
  change let residual (t : Fin r) := m * b t - dot (List.finRange c) (a t) x
    p * residual k - q * residual i = d * ((p / d) * residual k - (q / d) * residual i)
  simp only [Int.mul_sub,← Int.mul_assoc,left,right]

private def liftRationalPivot (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int)
    (i : Fin r) (s : Fin c) : RationalCertificate r c → RationalCertificate r c
  | .inl (m,x) =>
    let p := a i s
    let residual := m * b i - dot (List.finRange c) (a i) x
    .inl (p * m,update (fun t => p * x t) s (p * x s + residual))
  | .inr w =>
    let factors k := rationalFactors (a i s) (a k s)
    .inr (update (fun k => (factors k).1 * w k) i (-dot (rows.erase i) w (fun k => (factors k).2)))

private theorem rationalPivot_primal {rows : List (Fin r)} {a : Matrix r c} {b : Fin r → Int}
    (i : Fin r) (s : Fin c) (pivot : a i s ≠ 0) (m : Int) (x : Fin c → Int)
    (nonzero : m ≠ 0)
    (solution : ∀ k ∈ rows.erase i, dot (List.finRange c) (rationalRow a b i s k).1 x =
      m * (rationalRow a b i s k).2) :
    RationalValid rows a b (liftRationalPivot rows a b i s (.inl (m,x))) := by
  let p := a i s
  let residual (k : Fin r) := m * b k - dot (List.finRange c) (a k) x
  refine ⟨Int.mul_ne_zero pivot nonzero,fun k hk => ?_⟩
  have crosses : p * residual k - a k s * residual i = 0 := by
    by_cases same : k = i
    · subst k
      exact Int.sub_self _
    · have row := solution k ((List.mem_erase_of_ne same).mpr hk)
      have combined := rationalRow_cross_residual a b i s k x m
      simpa only [row,Int.sub_self,Int.mul_zero] using combined
  change dot (List.finRange c) (a k) (update (fun t => p * x t) s (p * x s + residual i)) = (p * m) * b k
  rw [update_dot _ (List.nodup_finRange _) _ (List.mem_finRange s),dot_scale_right,Int.mul_assoc]
  simp only [residual,Int.mul_sub] at crosses ⊢
  omega

private theorem rationalPivot_pairing {rows : List (Fin r)} (nd : rows.Nodup)
    {i : Fin r} (hi : i ∈ rows) (p q w z : Fin r → Int) :
    dot rows (update (fun k => p k * w k) i (-dot (rows.erase i) w q)) z =
      dot (rows.erase i) w (fun k => p k * z k - q k * z i) := by
  let rest := rows.erase i
  rw [dot_erase rows i hi,update_same]
  have same := dot_congr rest (update (fun k => p k * w k) i (-dot rest w q))
    (fun k => p k * w k) z (fun k hk => by simp [update,erased_ne nd hk])
  rw [same]
  conv => rhs; rw [dot_comm,dot_sub]
  have forward : dot rest (fun k => p k * w k) z = dot rest (fun k => p k * z k) w := by
    unfold dot
    exact congrArg List.sum (List.map_congr_left (fun k _ => by dsimp only; ac_rfl))
  rw [forward,show (fun k => q k * z i) = (fun k => z i * q k) from funext (fun k => Int.mul_comm ..),
    dot_scale,dot_comm rest q w,Int.neg_mul,Int.mul_comm (z i)]
  dsimp only [rest]
  omega

private theorem rationalPivot_valid {rows : List (Fin r)} {a : Matrix r c} {b : Fin r → Int}
    (nd : rows.Nodup) {i : Fin r} (hi : i ∈ rows) {s : Fin c} (pivot : a i s ≠ 0)
    (cert : RationalCertificate r c)
    (valid : RationalValid (rows.erase i) (fun k => (rationalRow a b i s k).1)
      (fun k => (rationalRow a b i s k).2) cert) :
    RationalValid rows a b (liftRationalPivot rows a b i s cert) := by
  cases cert with
  | inl pair =>
    obtain ⟨m,x⟩ := pair
    exact rationalPivot_primal i s pivot m x valid.1 valid.2
  | inr w =>
    exact ⟨fun t => (rationalPivot_pairing nd hi _ _ w (fun k => a k t)).trans (valid.1 t),
      fun zero => valid.2 ((rationalPivot_pairing nd hi _ _ w b).symm.trans zero)⟩

private def rationalSolveAux (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) :
    RationalCertificate r c :=
  match _h : rationalPivot rows a with
  | some (i,s) =>
    let reduced := packSystem (rationalRow a b i s)
    liftRationalPivot rows a b i s (rationalSolveAux (rows.erase i) reduced.1 reduced.2)
  | none =>
    match rows.find? (fun i => b i != 0) with
    | some i => .inr (update (fun _ => 0) i 1)
    | none => .inl (1,fun _ => 0)
termination_by rows.length
decreasing_by
  have hi := (rationalPivot_some _h).1
  rw [List.length_erase_of_mem hi]
  have := List.length_pos_of_mem hi
  omega

private theorem rationalSolveAux_valid (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int)
    (nd : rows.Nodup) : RationalValid rows a b (rationalSolveAux rows a b) := by
  fun_induction rationalSolveAux rows a b
  · rename_i rows a b i s found reduced ih
    obtain ⟨hi,pivot⟩ := rationalPivot_some found
    have reducedValid := ih (nd.erase i)
    have unpacked : reduced = ((fun k => (rationalRow a b i s k).1),(fun k => (rationalRow a b i s k).2)) :=
      Prod.ext (funext fun k => funext (packSystem_matrix (rationalRow a b i s) k))
        (funext (packSystem_target (rationalRow a b i s)))
    rw [unpacked] at reducedValid ⊢
    exact rationalPivot_valid nd hi pivot _ reducedValid
  · rename_i rows a b absent i found
    have hi := List.mem_of_find?_eq_some found
    have nonzero : b i ≠ 0 := by simpa using List.find?_some found
    have select (z : Fin r → Int) : dot rows (update (fun _ => 0) i 1) z = z i := by
      rw [dot_erase rows i hi,update_same,Int.one_mul]
      have tail := dot_congr (rows.erase i) (update (fun _ => 0) i 1) (fun _ => 0) z
        (fun k hk => by simp [update,erased_ne nd hk])
      rw [tail]
      simp [dot,List.map_const',List.sum_replicate_int]
    exact ⟨fun s => (select (fun k => a k s)).trans (rationalPivot_none absent i hi s),
      fun zero => nonzero ((select b).symm.trans zero)⟩
  · rename_i rows a b absent missing
    refine ⟨by decide,fun i hi => ?_⟩
    have zero : b i = 0 := by simpa using List.find?_eq_none.mp missing i hi
    simp [dot,zero,List.map_const',List.sum_replicate_int]

/-- Solve an integer system over the rationals using fraction-free elimination. -/
def solveRational (r c : Nat) (a : Fin r → Fin c → Int) (b : Fin r → Int) : RationalCertificate r c :=
  let packed := packSystem (fun i => (a i,b i))
  rationalSolveAux (List.finRange r) packed.1 packed.2

theorem solveRational_valid (r c : Nat) (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    RationalValid (List.finRange r) a b (solveRational r c a b) := by
  rw [solveRational,packSystem_eq]
  exact rationalSolveAux_valid (List.finRange r) a b (List.nodup_finRange r)

section PairContraction

/-- The remaining equations after contracting columns with at most two nonzero entries. -/
structure PairContraction (r c : Nat) where
  rows : List (Fin r)
  matrix : Fin r → Fin c → Int
  target : Fin r → Int

private def pairPivot (eligible : Int → Bool) (rows : List (Fin r)) (a : Matrix r c) : Option (Fin r × Fin c) :=
  (List.finRange c).findSome? fun s =>
    let support := rows.filter (fun i => a i s != 0)
    if support.length ≤ 2 then (support.find? fun i => eligible (a i s)).map (fun i => (i,s)) else none

private theorem pairPivot_some {eligible : Int → Bool} {rows : List (Fin r)} {a : Matrix r c}
    {i : Fin r} {s : Fin c} (found : pairPivot eligible rows a = some (i,s)) :
    i ∈ rows ∧ a i s ≠ 0 ∧ (rows.filter (fun k => a k s != 0)).length ≤ 2 ∧ eligible (a i s) = true := by
  obtain ⟨t,_,hit⟩ := List.exists_of_findSome?_eq_some found
  dsimp only at hit
  split at hit
  · rename_i small
    cases picked : (rows.filter (fun k => a k t != 0)).find? (fun k => eligible (a k t)) with
    | none => simp [picked] at hit
    | some row =>
      simp only [picked,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hit
      obtain ⟨rfl,rfl⟩ := hit
      have member := List.mem_filter.mp (List.mem_of_find?_eq_some picked)
      exact ⟨member.1,by simpa using member.2,small,List.find?_some (p := fun k : Fin r => eligible (a k t)) picked⟩
  · contradiction

private def pairPivotRow (a : Matrix r c) (b : Fin r → Int)
    (i : Fin r) (s : Fin c) (k : Fin r) : (Fin c → Int) × Int :=
  if a k s = 0 then (a k,b k) else rationalRow a b i s k

private def contractPairStep (a : Matrix r c) (b : Fin r → Int)
    (i : Fin r) (s : Fin c) : Matrix r c × (Fin r → Int) :=
  let packed := tabulate fun k =>
    let (row,target) := pairPivotRow a b i s k
    if a k s = 0 then (row,target) else (tabulate row,target)
  (fun k => (packed k).1,fun k => (packed k).2)

private theorem contractPairStep_eq (a : Matrix r c) (b : Fin r → Int) (i : Fin r) (s : Fin c) :
    contractPairStep a b i s = ((fun k => (pairPivotRow a b i s k).1),
      (fun k => (pairPivotRow a b i s k).2)) := by
  apply Prod.ext
  · funext k t
    simp only [contractPairStep,tabulate_eq]
    split <;> simp [tabulate_eq]
  · funext k
    simp only [contractPairStep,tabulate_eq]
    split <;> rfl

private theorem contractPairStep_soluble {rows : List (Fin r)} (a : Matrix r c) (b : Fin r → Int)
    (i : Fin r) (s : Fin c) (hi : i ∈ rows) (j : Nat) (soluble : Soluble j rows a b) :
    Soluble j (rows.erase i) (contractPairStep a b i s).1 (contractPairStep a b i s).2 := by
  obtain ⟨x,sol⟩ := soluble
  rw [contractPairStep_eq]
  refine ⟨x,fun k hk => ?_⟩
  have row := sol k (List.mem_of_mem_erase hk)
  by_cases zero : a k s = 0
  · simpa only [pairPivotRow,zero,ite_true] using row
  · simp only [pairPivotRow,zero,ite_false]
    have eq := rationalRow_residual a b i s k x 1
    simp only [Int.one_mul] at eq
    rw [eq]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right row) (Int.dvd_mul_of_dvd_right (sol i hi))

private theorem contractPairStep_soluble_iff_of_odd {rows : List (Fin r)} (a : Matrix r c) (b : Fin r → Int)
    (i : Fin r) (s : Fin c) (hi : i ∈ rows) (j : Nat) (oddPivot : a i s % 2 = 1) :
    Soluble j rows a b ↔ Soluble j (rows.erase i) (contractPairStep a b i s).1 (contractPairStep a b i s).2 := by
  refine ⟨contractPairStep_soluble a b i s hi j,?_⟩
  rw [contractPairStep_eq]
  rintro ⟨x,sol⟩
  apply soluble_of_pivot_cross a b j i s oddPivot x
  intro k hk
  have row := sol k hk
  by_cases zero : a k s = 0
  · simp only [pairPivotRow,zero,ite_true] at row
    simpa only [zero,Int.zero_mul,Int.sub_zero] using Int.dvd_mul_of_dvd_right (b := a i s) row
  · simp only [pairPivotRow,zero,ite_false] at row
    have combined := rationalRow_cross_residual a b i s k x 1
    simp only [Int.one_mul] at combined
    rw [combined]
    exact Int.dvd_mul_of_dvd_right row

private theorem contractPairStep_rational_iff {rows : List (Fin r)} (a : Matrix r c) (b : Fin r → Int)
    (i : Fin r) (s : Fin c) (hi : i ∈ rows) (pivot : a i s ≠ 0) :
    (∃ m x, RationalValid (rows.erase i) (contractPairStep a b i s).1 (contractPairStep a b i s).2 (.inl (m,x))) ↔
    ∃ m x, RationalValid rows a b (.inl (m,x)) := by
  rw [contractPairStep_eq]
  constructor
  · rintro ⟨m,x,nonzero,eq⟩
    have next (k : Fin r) (hk : k ∈ rows.erase i) :
        dot (List.finRange c) (rationalRow a b i s k).1 x = m * (rationalRow a b i s k).2 := by
      by_cases zero : a k s = 0
      · have row : dot (List.finRange c) (a k) x = m * b k := by
          simpa only [pairPivotRow,zero,ite_true] using eq k hk
        have residual := rationalRow_residual a b i s k x m
        simp only [row,Int.sub_self,Int.mul_zero,zero,rationalFactors,Int.zero_ediv,Int.zero_mul] at residual
        exact (Int.sub_eq_zero.mp residual).symm
      · simpa only [pairPivotRow,zero,ite_false] using eq k hk
    have certificate := rationalPivot_primal (rows := rows) i s pivot m x nonzero next
    dsimp only [liftRationalPivot] at certificate
    exact ⟨_,_,certificate⟩
  · rintro ⟨m,x,nonzero,eq⟩
    refine ⟨m,x,nonzero,fun k hk => ?_⟩
    have row := eq k (List.mem_of_mem_erase hk)
    by_cases zero : a k s = 0
    · simpa only [pairPivotRow,zero,ite_true] using row
    · simp only [pairPivotRow,zero,ite_false]
      have residual := rationalRow_residual a b i s k x m
      simp only [row,eq i hi,Int.sub_self,Int.mul_zero] at residual
      exact (Int.sub_eq_zero.mp residual).symm

private def contractPairAux (eligible : Int → Bool) (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) : PairContraction r c :=
  match _h : pairPivot eligible rows a with
  | none => ⟨rows,a,b⟩
  | some (i,s) =>
    let next := contractPairStep a b i s
    contractPairAux eligible (rows.erase i) next.1 next.2
termination_by rows.length
decreasing_by
  have hi := (pairPivot_some _h).1
  rw [List.length_erase_of_mem hi]
  have := List.length_pos_of_mem hi
  omega

private theorem contractPairAux_soluble (eligible : Int → Bool) (j : Nat) (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) :
    Soluble j rows a b →
      let final := contractPairAux eligible rows a b
      Soluble j final.rows final.matrix final.target := by
  fun_induction contractPairAux eligible rows a b
  · exact id
  · rename_i rows a b i s found next ih
    exact fun h => ih (contractPairStep_soluble a b i s (pairPivot_some found).1 j h)

private theorem contractPairAux_rational_iff (eligible : Int → Bool) (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) :
    (let final := contractPairAux eligible rows a b
     ∃ m x, RationalValid final.rows final.matrix final.target (.inl (m,x))) ↔
      ∃ m x, RationalValid rows a b (.inl (m,x)) := by
  fun_induction contractPairAux eligible rows a b
  · rfl
  · rename_i rows a b i s found next ih
    obtain ⟨member,nonzero,_⟩ := pairPivot_some found
    exact ih.trans (contractPairStep_rational_iff a b i s member nonzero)

/-- Contract singleton and two-entry columns using integer row combinations. -/
def contractPairColumns (a : Fin r → Fin c → Int) (b : Fin r → Int) : PairContraction r c :=
  let input := packSystem fun i => (a i,b i)
  contractPairAux (fun _ => true) (List.finRange r) input.1 input.2

theorem contractPairColumns_soluble (j : Nat) (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (soluble : Soluble j (List.finRange r) a b) :
    let final := contractPairColumns a b
    Soluble j final.rows final.matrix final.target := by
  simpa only [contractPairColumns,packSystem_eq] using contractPairAux_soluble (fun _ => true) j (List.finRange r) a b soluble

theorem contractPairColumns_rational_iff (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    (let final := contractPairColumns a b
     ∃ m x, RationalValid final.rows final.matrix final.target (.inl (m,x))) ↔
      ∃ m x, RationalValid (List.finRange r) a b (.inl (m,x)) := by
  simpa only [contractPairColumns,packSystem_eq] using contractPairAux_rational_iff (fun _ => true) (List.finRange r) a b

private theorem contractOddPairAux_soluble_iff (j : Nat) (rows : List (Fin r))
    (a : Matrix r c) (b : Fin r → Int) :
    (let final := contractPairAux odd rows a b
     Soluble j final.rows final.matrix final.target) ↔ Soluble j rows a b := by
  fun_induction contractPairAux odd rows a b
  · rfl
  · rename_i rows a b i s found next ih
    obtain ⟨member,_,_,accepted⟩ := pairPivot_some found
    exact ih.trans (contractPairStep_soluble_iff_of_odd a b i s member j (beq_iff_eq.mp accepted)).symm

/-- Contract singleton and two-entry columns using only odd pivots. -/
def contractOddPairColumns (a : Fin r → Fin c → Int) (b : Fin r → Int) : PairContraction r c :=
  let input := packSystem fun i => (a i,b i)
  contractPairAux odd (List.finRange r) input.1 input.2

/-- Odd pivots preserve solvability at every power of two. -/
theorem contractOddPairColumns_soluble_iff (a : Fin r → Fin c → Int) (b : Fin r → Int) (j : Nat) :
    (let final := contractOddPairColumns a b
     Soluble j final.rows final.matrix final.target) ↔ Soluble j (List.finRange r) a b := by
  simpa only [contractOddPairColumns,packSystem_eq] using contractOddPairAux_soluble_iff j (List.finRange r) a b

/-- The greatest soluble exponent of the remaining equations. -/
def PairContraction.threshold (final : PairContraction r c) : Option Nat :=
  thresholdAux final.rows final.matrix final.target

theorem contractOddPairColumns_threshold (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    (contractOddPairColumns a b).threshold = threshold r c a b := by
  apply eq_of_allows_iff
  intro j
  change Allows (thresholdAux (contractOddPairColumns a b).rows
    (contractOddPairColumns a b).matrix (contractOddPairColumns a b).target) j ↔
    Allows (threshold r c a b) j
  rw [← thresholdAux_valid,← threshold_valid]
  exact contractOddPairColumns_soluble_iff a b j

private def pairPivotFactors (a : Matrix r c) (i : Fin r) (s : Fin c) (k : Fin r) : Int × Int :=
  if a k s = 0 then (1,0) else rationalFactors (a i s) (a k s)

private def liftPairPivotFunctional (rows : List (Fin r)) (a : Matrix r c)
    (i : Fin r) (s : Fin c) (w : Fin r → Int) : Fin r → Int :=
  let factors := pairPivotFactors a i s
  update (fun k => (factors k).1 * w k) i (-dot (rows.erase i) w (fun k => (factors k).2))

private theorem contractPairStep_pairing {rows : List (Fin r)} (a : Matrix r c)
    (nd : rows.Nodup) {i : Fin r} (hi : i ∈ rows) (s : Fin c) (w z : Fin r → Int) :
    dot rows (liftPairPivotFunctional rows a i s w) z = dot (rows.erase i) w (contractPairStep a z i s).2 := by
  rw [contractPairStep_eq]
  unfold liftPairPivotFunctional
  rw [rationalPivot_pairing nd hi]
  congr 1
  funext k
  by_cases zero : a k s = 0
  · simp [pairPivotFactors,pairPivotRow,zero]
  · simp [pairPivotFactors,pairPivotRow,zero,rationalRow]

private theorem contractPairStep_target_of_column (a : Matrix r c) (b : Fin r → Int)
    (i : Fin r) (s t : Fin c) :
    (contractPairStep a (fun k => a k t) i s).2 = fun k => (contractPairStep a b i s).1 k t := by
  rw [contractPairStep_eq,contractPairStep_eq]
  funext k
  by_cases zero : a k s = 0 <;> simp [pairPivotRow,zero,rationalRow]

private theorem dot_select_row {rows : List (Fin r)} (nd : rows.Nodup) {i : Fin r} (hi : i ∈ rows)
    (z : Fin r → Int) : dot rows (fun k => if k = i then 1 else 0) z = z i := by
  rw [dot_erase rows i hi]
  have tail := dot_congr (rows.erase i) (fun k => if k = i then 1 else 0) (fun _ => 0) z
    (fun k hk => by simp [erased_ne nd hk])
  rw [tail]
  simp [dot,List.map_const',List.sum_replicate_int]

private theorem contractPairAux_row_functional (eligible : Int → Bool) (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) :
    rows.Nodup →
      let final := contractPairAux eligible rows a b
      ∀ i ∈ final.rows, ∃ w : Fin r → Int,
        (∀ s, dot rows w (fun k => a k s) = final.matrix i s) ∧ dot rows w b = final.target i := by
  fun_induction contractPairAux eligible rows a b
  · intro nd
    dsimp only
    intro i hi
    exact ⟨fun k => if k = i then 1 else 0,fun s => dot_select_row nd hi _,dot_select_row nd hi _⟩
  · rename_i rows a b i s found next ih
    intro nd
    dsimp only
    intro j hj
    obtain ⟨w,columns,target⟩ := ih (nd.erase i) j hj
    have pivot := (pairPivot_some found).1
    refine ⟨liftPairPivotFunctional rows a i s w, fun t => ?_, ?_⟩
    · rw [contractPairStep_pairing a nd pivot s,contractPairStep_target_of_column a b]
      exact columns t
    · exact (contractPairStep_pairing a nd pivot s w b).trans target

/-- Each residual row is an integer linear combination of the original equations. -/
theorem contractPairColumns_row_functional (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    let final := contractPairColumns a b
    ∀ i ∈ final.rows, ∃ w : Fin r → Int,
      (∀ s, dot (List.finRange r) w (fun k => a k s) = final.matrix i s) ∧
        dot (List.finRange r) w b = final.target i := by
  simpa only [contractPairColumns,packSystem_eq] using
    contractPairAux_row_functional (fun _ => true) (List.finRange r) a b (List.nodup_finRange r)

private theorem countP_or_le_add (rows : List ι) (p q : ι → Bool) :
    rows.countP (fun k => p k || q k) ≤ rows.countP p + rows.countP q := by
  induction rows with
  | nil => simp
  | cons k rows ih =>
    simp only [List.countP_cons]
    cases p k <;> cases q k <;> simp_all <;> omega

private theorem contractPairStep_support_le {rows : List (Fin r)} (a : Matrix r c) (b : Fin r → Int)
    (i : Fin r) (s : Fin c) (hi : i ∈ rows) (pivot : a i s ≠ 0)
    (pair : (rows.filter (fun k => a k s != 0)).length ≤ 2) (t : Fin c) :
    (rows.erase i).countP (fun k => (contractPairStep a b i s).1 k t != 0) ≤
      rows.countP (fun k => a k t != 0) := by
  rw [contractPairStep_eq]
  let original (k : Fin r) := a k t != 0
  let changed (k : Fin r) := a k s != 0
  let remaining := rows.erase i
  let after (k : Fin r) := (pairPivotRow a b i s k).1 t != 0
  change remaining.countP after ≤ rows.countP original
  have perm := List.perm_cons_erase hi
  have changedCount : remaining.countP changed ≤ 1 := by
    have count := perm.countP_eq changed
    simp [changed,pivot] at count
    rw [← List.countP_eq_length_filter] at pair
    dsimp only [remaining,changed]
    omega
  by_cases removed : a i t = 0
  · have noGrowth : remaining.countP after ≤ remaining.countP original := by
      apply List.countP_mono_left
      intro k _ h
      by_cases wasZero : a k t = 0
      · have nowZero : (pairPivotRow a b i s k).1 t = 0 := by
          by_cases changedRow : a k s = 0 <;>
            simp [pairPivotRow,changedRow,wasZero,rationalRow,removed]
        simp [after,nowZero] at h
      · simp [original,wasZero]
    have count : rows.countP original = remaining.countP original := by
      simpa [List.countP_cons,original,removed,remaining] using perm.countP_eq original
    rw [count]
    exact noGrowth
  · have surviving : remaining.countP after ≤ remaining.countP (fun k => original k || changed k) := by
      apply List.countP_mono_left
      intro k _ h
      by_cases untouched : a k s = 0
      · simpa [pairPivotRow,untouched,after,original,changed] using h
      · simp [changed,untouched]
    have total := countP_or_le_add remaining original changed
    have count : rows.countP original = remaining.countP original + 1 := by
      simpa [List.countP_cons,original,removed,remaining] using perm.countP_eq original
    omega

private theorem pairPivot_none_of_support {eligible : Int → Bool} {rows : List (Fin r)} {a : Matrix r c}
    (absent : pairPivot eligible rows a = none) (s : Fin c)
    (bounded : rows.countP (fun k => a k s != 0) ≤ 2) :
    ∀ i ∈ rows, a i s ≠ 0 → eligible (a i s) = false := by
  have candidate := List.findSome?_eq_none_iff.mp absent s (List.mem_finRange s)
  rw [List.countP_eq_length_filter] at bounded
  dsimp only at candidate
  rw [ite_eq_left bounded,Option.map_eq_none_iff] at candidate
  intro i hi nonzero
  have member : i ∈ rows.filter (fun k => a k s != 0) :=
    List.mem_filter.mpr ⟨hi,by simpa using nonzero⟩
  exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp candidate i member)

private theorem contractPairAux_zero_of_support (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) :
    (∀ s, rows.countP (fun i => a i s != 0) ≤ 2) →
      let final := contractPairAux (fun _ => true) rows a b
      ∀ i ∈ final.rows, ∀ s, final.matrix i s = 0 := by
  fun_induction contractPairAux (fun _ => true) rows a b
  · rename_i rows a b absent
    intro bounded
    dsimp only
    intro i hi s
    apply Classical.byContradiction
    intro nonzero
    have noCandidate := pairPivot_none_of_support absent s (bounded s) i hi nonzero
    contradiction
  · rename_i rows a b i s found next ih
    intro bounded
    obtain ⟨hi,pivot,pair,_⟩ := pairPivot_some found
    exact ih fun t => Nat.le_trans (contractPairStep_support_le a b i s hi pivot pair t) (bounded t)

/-- Contracting a sparse column does not increase any remaining column's support.
If all columns initially have at most two nonzero entries, every remaining equation has zero coefficients. -/
theorem contractPairColumns_zero_of_support (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (bounded : ∀ s, ((List.finRange r).filter (fun i => a i s != 0)).length ≤ 2) :
    let final := contractPairColumns a b
    ∀ i ∈ final.rows, ∀ s, final.matrix i s = 0 := by
  simpa only [contractPairColumns,packSystem_eq,List.countP_eq_length_filter] using
    contractPairAux_zero_of_support (List.finRange r) a b (fun s => by
      simpa only [List.countP_eq_length_filter] using bounded s)

private theorem contractPairAux_stalled (eligible : Int → Bool) (rows : List (Fin r)) (a : Matrix r c) (b : Fin r → Int) :
    let final := contractPairAux eligible rows a b
    pairPivot eligible final.rows final.matrix = none := by
  fun_induction contractPairAux eligible rows a b <;> assumption

/-- Every nonzero column left by contraction has at least three surviving entries. -/
theorem contractPairColumns_support_of_nonzero (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    let final := contractPairColumns a b
    ∀ i ∈ final.rows, ∀ s, final.matrix i s ≠ 0 →
      3 ≤ (final.rows.filter (fun k => final.matrix k s != 0)).length := by
  let final := contractPairColumns a b
  have stalled : pairPivot (fun _ => true) final.rows final.matrix = none := by
    simpa only [final,contractPairColumns,packSystem_eq] using contractPairAux_stalled (fun _ => true) (List.finRange r) a b
  change ∀ i ∈ final.rows, ∀ s, final.matrix i s ≠ 0 →
    3 ≤ (final.rows.filter (fun k => final.matrix k s != 0)).length
  intro i hi s nonzero
  apply Nat.le_of_not_gt
  intro small
  have support : final.rows.countP (fun k => final.matrix k s != 0) ≤ 2 := by
    rw [List.countP_eq_length_filter]
    omega
  have noCandidate := pairPivot_none_of_support stalled s support i hi nonzero
  contradiction

/-- Whether all remaining equations have zero coefficients. -/
def PairContraction.hasZeroMatrix (final : PairContraction r c) : Bool :=
  final.rows.all fun i => (List.finRange c).all fun s => final.matrix i s == 0

theorem PairContraction.hasZeroMatrix_iff (final : PairContraction r c) :
    final.hasZeroMatrix = true ↔ ∀ i ∈ final.rows, ∀ s, final.matrix i s = 0 := by
  simp [PairContraction.hasZeroMatrix,List.all_eq_true]

/-- With zero coefficients, the residual target entries are the complete congruence test. -/
theorem PairContraction.soluble_iff_targetDvd (final : PairContraction r c) (j : Nat)
    (checked : final.hasZeroMatrix = true) :
    Soluble j final.rows final.matrix final.target ↔ ∀ i ∈ final.rows, (2 : Int)^j ∣ final.target i := by
  have zero := final.hasZeroMatrix_iff.mp checked
  have dotZero (i : Fin r) (hi : i ∈ final.rows) (x : Fin c → Int) :
      dot (List.finRange c) (final.matrix i) x = 0 := by
    rw [dot_congr (List.finRange c) _ (fun _ => 0) x (fun s _ => zero i hi s)]
    simp [dot,List.map_const',List.sum_replicate_int]
  constructor
  · rintro ⟨x,rows⟩ i hi
    simpa only [dotZero i hi x,Int.sub_zero] using rows i hi
  · intro rows
    exact ⟨fun _ => 0,fun i hi => by rw [dotZero i hi,Int.sub_zero]; exact rows i hi⟩

/-- If odd contractions clear the matrix, a finite threshold is attained by
one residual row and by its integral functional on the original equations. -/
theorem contractOddPairColumns_exact_residual (a : Fin r → Fin c → Int) (b : Fin r → Int) (e : Nat)
    (finite : threshold r c a b = some e) (checked : (contractOddPairColumns a b).hasZeroMatrix = true) :
    let final := contractOddPairColumns a b
    ∃ i ∈ final.rows, (2 : Int)^e ∣ final.target i ∧ ¬ (2 : Int)^(e+1) ∣ final.target i ∧
      ∃ w, RationalValid (List.finRange r) a b (.inr w) ∧ dot (List.finRange r) w b = final.target i := by
  let final := contractOddPairColumns a b
  have endpoint := (threshold_eq_some_iff e r c a b).mp finite
  have divides := (final.soluble_iff_targetDvd e checked).mp
    ((contractOddPairColumns_soluble_iff a b e).mpr endpoint.1)
  have found : ∃ i ∈ final.rows, ¬ (2 : Int)^(e+1) ∣ final.target i := by
    apply Classical.byContradiction
    intro missing
    apply endpoint.2
    apply (contractOddPairColumns_soluble_iff a b (e+1)).mp
    apply (final.soluble_iff_targetDvd (e+1) checked).mpr
    intro i hi
    exact Classical.byContradiction fun h => missing ⟨i,hi,h⟩
  obtain ⟨i,hi,fails⟩ := found
  have transport := contractPairAux_row_functional odd (List.finRange r) a b (List.nodup_finRange r)
  have witness : ∃ w : Fin r → Int,
      (∀ s, dot (List.finRange r) w (fun k => a k s) = final.matrix i s) ∧
        dot (List.finRange r) w b = final.target i := by
    simpa only [final,contractOddPairColumns,packSystem_eq] using transport i
      (by simpa only [final,contractOddPairColumns,packSystem_eq] using hi)
  obtain ⟨w,columns,target⟩ := witness
  have kills (s : Fin c) : dot (List.finRange r) w (fun k => a k s) = 0 :=
    (columns s).trans (final.hasZeroMatrix_iff.mp checked i hi s)
  refine ⟨i,hi,divides i hi,fails,w,⟨kills,?_⟩,target⟩
  intro zero
  rw [← target,zero] at fails
  exact fails (Int.dvd_zero _)

/-- A column left by odd contraction is even whenever it has at most two nonzero entries. -/
theorem contractOddPairColumns_even_of_small_support (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    let final := contractOddPairColumns a b
    ∀ s, (final.rows.filter (fun i => final.matrix i s != 0)).length ≤ 2 →
      ∀ i ∈ final.rows, final.matrix i s % 2 = 0 := by
  let final := contractOddPairColumns a b
  have stalled : pairPivot odd final.rows final.matrix = none := by
    simpa only [final,contractOddPairColumns,packSystem_eq] using contractPairAux_stalled odd (List.finRange r) a b
  change ∀ s, (final.rows.filter (fun i => final.matrix i s != 0)).length ≤ 2 →
    ∀ i ∈ final.rows, final.matrix i s % 2 = 0
  intro s small i hi
  by_cases zero : final.matrix i s = 0
  · simp [zero]
  · have bounded : final.rows.countP (fun k => final.matrix k s != 0) ≤ 2 := by
      simpa only [List.countP_eq_length_filter] using small
    have noCandidate := pairPivot_none_of_support stalled s bounded i hi zero
    have notOdd : final.matrix i s % 2 ≠ 1 := by
      intro one
      simp [odd,one] at noCandidate
    omega

/-- The largest absolute target value after the column contractions. -/
def PairContraction.maxTargetWeight (final : PairContraction r c) : Nat :=
  (final.rows.map fun i => (final.target i).natAbs).foldr max 0

private theorem target_le_pairContraction_weight (final : PairContraction r c) {i : Fin r}
    (member : i ∈ final.rows) : (final.target i).natAbs ≤ final.maxTargetWeight := by
  have le_fold_max {n : Nat} {xs : List Nat} (h : n ∈ xs) : n ≤ xs.foldr max 0 := by
    induction xs with
    | nil => simp at h
    | cons x xs ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | inside
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih inside) (Nat.le_max_right ..)
  exact le_fold_max (List.mem_map_of_mem member)

/-- If contraction leaves zero coefficients and the target is rationally excluded,
a nonzero residual target is divisible by every originally soluble modulus. -/
theorem contractPairColumns_nonzero_residual (a : Fin r → Fin c → Int) (b : Fin r → Int) (j : Nat)
    (soluble : Soluble j (List.finRange r) a b)
    (excluded : ¬ ∃ m x, RationalValid (List.finRange r) a b (.inl (m,x)))
    (checked : (contractPairColumns a b).hasZeroMatrix = true) :
    let final := contractPairColumns a b
    ∃ i ∈ final.rows, final.target i ≠ 0 ∧ (2 : Int)^j ∣ final.target i ∧
      ∃ w, RationalValid (List.finRange r) a b (.inr w) ∧
        dot (List.finRange r) w b = final.target i := by
  let final := contractPairColumns a b
  have zero := final.hasZeroMatrix_iff.mp checked
  have found : ∃ i ∈ final.rows, final.target i ≠ 0 := by
    apply Classical.byContradiction
    intro missing
    apply excluded
    apply (contractPairColumns_rational_iff a b).mp
    refine ⟨1,fun _ => 0,by decide,fun i hi => ?_⟩
    have targetZero : final.target i = 0 := Classical.byContradiction fun nonzero => missing ⟨i,hi,nonzero⟩
    change dot (List.finRange c) (final.matrix i) (fun _ => 0) = 1 * final.target i
    simp [targetZero,dot,List.map_const',List.sum_replicate_int]
  obtain ⟨i,hi,nonzero⟩ := found
  have divides := (final.soluble_iff_targetDvd j checked).mp
    (contractPairColumns_soluble j a b soluble) i hi
  obtain ⟨w,columns,target⟩ := contractPairColumns_row_functional a b i hi
  have kills (s : Fin c) : dot (List.finRange r) w (fun k => a k s) = 0 :=
    (columns s).trans (zero i hi s)
  exact ⟨i,hi,nonzero,divides,w,⟨kills,fun h => nonzero (target.symm.trans h)⟩,target⟩

/-- When contraction leaves zero coefficients, a rationally insoluble system has
an integral residual target large enough to account for every soluble modulus. -/
theorem contractPairColumns_weight_bound (a : Fin r → Fin c → Int) (b : Fin r → Int) (j : Nat)
    (soluble : Soluble j (List.finRange r) a b)
    (excluded : ¬ ∃ m x, RationalValid (List.finRange r) a b (.inl (m,x)))
    (checked : (contractPairColumns a b).hasZeroMatrix = true) :
    2^j ≤ (contractPairColumns a b).maxTargetWeight := by
  let final := contractPairColumns a b
  obtain ⟨i,hi,nonzero,divides,_⟩ := contractPairColumns_nonzero_residual a b j soluble excluded checked
  have absDivides : (2 : Nat)^j ∣ (final.target i).natAbs := by
    simpa only [Int.natAbs_pow,show (2 : Int).natAbs = 2 from rfl] using Int.natAbs_dvd_natAbs.mpr divides
  have positive : 0 < (final.target i).natAbs := Nat.pos_of_ne_zero (fun h => nonzero (Int.natAbs_eq_zero.mp h))
  exact Nat.le_trans (Nat.le_of_dvd positive absDivides) (target_le_pairContraction_weight final hi)

/-- A modulus larger than all the residual targets certifies rational solvability
when every remaining equation has zero coefficients. -/
theorem rationallySoluble_of_pairContraction (a : Fin r → Fin c → Int) (b : Fin r → Int) (j : Nat)
    (soluble : Soluble j (List.finRange r) a b)
    (checked : (contractPairColumns a b).hasZeroMatrix = true)
    (weight : (contractPairColumns a b).maxTargetWeight < 2^j) :
    ∃ m x, RationalValid (List.finRange r) a b (.inl (m,x)) := by
  apply Classical.byContradiction
  intro excluded
  exact (Nat.not_le_of_lt weight) (contractPairColumns_weight_bound a b j soluble excluded checked)

end PairContraction

end RationalElimination

end Jones.Khovanov.TwoPowerCongruence
