import Init.Grind

/-!
# Collision counting for Jones traces of powers

The indices of active higher-block endpoints are paired by reflection
in (N-1)/2. After passing to residues each must also have a distinct
partner under reflection in (d-1)/2, possibly among the two special
indices N-1,N. The following argument rules out every nonempty support.
-/

namespace Jones.PowerResidues

private def total (f : Int → Int) (l : List Int) := (l.map f).sum

private theorem sum_perm {l t : List Int} (h : l.Perm t) (f : Int → Int) :
    total f l = total f t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [total] at *; omega
  | swap => simp [total]; omega
  | trans _ _ left right => exact left.trans right

private theorem mirror_perm (k : Int) (l : List Int) (nd : l.Nodup)
    (closed : ∀ i ∈ l, k-i ∈ l) : (l.map (k - ·)).Perm l := by
  have hn : (l.map (k - ·)).Nodup := by
    clear closed
    induction l with
    | nil => exact List.nodup_nil
    | cons i l ih =>
      rw [List.nodup_cons] at nd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_,ih nd.2⟩
      intro h
      obtain ⟨j,hj,e⟩ := List.mem_map.mp h
      exact nd.1 ((show j=i by omega) ▸ hj)
  apply (List.perm_ext_iff_of_nodup hn nd).mpr
  intro i
  rw [List.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact closed j hj
  · intro hi
    exact ⟨k-i,closed _ hi,by omega⟩

private theorem mirror_sum (k c : Int) (l : List Int) (nd : l.Nodup)
    (closed : ∀ i ∈ l, k-i ∈ l) (f : Int → Int)
    (pair : ∀ i ∈ l, f i + f (k-i) = c) :
    2*total f l = (l.length : Int)*c := by
  have eq := sum_perm (mirror_perm k l nd closed) f
  suffices total f l + total f (l.map (k - ·)) = (l.length : Int)*c by omega
  clear eq closed nd
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    have step := ih (fun j hj => pair j (by simp [hj]))
    have h := pair i (by simp)
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,
      Int.add_mul,Int.one_mul] at step ⊢
    omega

private theorem even (k : Int) (l : List Int) (nd : l.Nodup)
    (closed : ∀ i ∈ l, k-i ∈ l) (distinct : ∀ i ∈ l, k-i ≠ i) :
    2 ∣ (l.length : Int) := by
  let f := fun i : Int => if i < k-i then (1 : Int) else 0
  have c := mirror_sum k 1 l nd closed f (by
    intro i hi
    have := distinct i hi
    unfold f
    split <;> split <;> omega)
  exact ⟨total f l,by omega⟩

def label (i : Int) := i*(i+1)

def CollisionRule (N d : Int) : Prop :=
  ∀ i k, 0 ≤ i → i ≤ N → 0 ≤ k → k ≤ N → i ≠ k →
    d ∣ label i - label k → i+k = d-1

theorem no_endpoints (N d : Int) (big : N+1 < d) (cop : ¬ (d-N) ∣ N)
    (rule : CollisionRule N d) (l : List Int) (nd : l.Nodup)
    (inside : ∀ i ∈ l, 1 ≤ i ∧ i ≤ N-2)
    (block : ∀ i ∈ l, N-1-i ∈ l ∧ N-1-i ≠ i)
    (meets : ∀ i ∈ l, ∃ k, (k ∈ l ∨ k = N ∨ k = N-1 ∨ k = 0) ∧
        k ≠ i ∧ d ∣ label i - label k) :
    l = [] := by
  have pair := fun i hi => (block i hi).1
  obtain ⟨u,hu⟩ := even (N-1) l nd pair (fun i hi => (block i hi).2)
  have old := mirror_sum (N-1) (N-1) l nd pair id (by intro i _; change i + (_ - i) = _; omega)
  have closed (i : Int) (hi : i ∈ l) :
      (d-1-i ∈ l ∨ d-1-i=N ∨ d-1-i=N-1) ∧ d-1-i ≠ i := by
    obtain ⟨k,hk,hne,hd⟩ := meets i hi
    have := inside i hi
    have bounds : 0 ≤ k ∧ k ≤ N := by
      rcases hk with h|h|h|h
      · have := inside k h; omega
      all_goals omega
    have eq := rule i k (by omega) (by omega) bounds.1 bounds.2 (by omega) hd
    rw [show d-1-i=k by omega]
    refine ⟨?_,hne⟩
    rcases hk with h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · omega
  have noN : N ∉ l := fun h => by have := inside N h; omega
  have noM : N-1 ∉ l := fun h => by have := inside (N-1) h; omega
  by_cases x : d-1-N ∈ l
  · by_cases y : d-1-(N-1) ∈ l
    · have hnd : (N::(N-1)::l).Nodup := by simp [nd,noN,noM]; omega
      have hclosed (i : Int) (hi : i ∈ N::(N-1)::l) : d-1-i ∈ N::(N-1)::l := by
        simp only [List.mem_cons] at *
        rcases hi with rfl|rfl|h
        · exact .inr (.inr x)
        · exact .inr (.inr y)
        · have := (closed i h).1; grind
      have hw := mirror_sum (d-1) (d-1) _ hnd hclosed id (by intro i _; change i + (_ - i) = _; omega)
      simp only [total,List.map_cons,List.sum_cons,id_eq,List.length_cons,Int.natCast_succ] at hw old
      exact (cop ⟨u+1,by grind only⟩).elim
    · have hnd : (N::l).Nodup := by simp [nd,noN]
      have nx : d-1-N ≠ N := fun h => noN (h ▸ x)
      have ev := even (d-1) _ hnd (by
        intro i hi
        simp only [List.mem_cons] at hi ⊢
        rcases hi with rfl | hi
        · exact .inr x
        · rcases (closed i hi).1 with h|h|h
          · exact .inr h
          · exact .inl h
          · exact (y ((show i=d-1-(N-1) by omega) ▸ hi)).elim)
        (by intro i hi; rcases List.mem_cons.mp hi with rfl|h; exact nx; exact (closed i h).2)
      simp only [List.length_cons,Int.natCast_succ] at ev
      omega
  · by_cases y : d-1-(N-1) ∈ l
    · have hnd : ((N-1)::l).Nodup := by simp [nd,noM]
      have ny : d-1-(N-1) ≠ N-1 := fun h => noM (h ▸ y)
      have ev := even (d-1) _ hnd (by
        intro i hi
        simp only [List.mem_cons] at hi ⊢
        rcases hi with rfl | hi
        · exact .inr y
        · rcases (closed i hi).1 with h|h|h
          · exact .inr h
          · exact (x ((show i=d-1-N by omega) ▸ hi)).elim
          · exact .inl h)
        (by intro i hi; rcases List.mem_cons.mp hi with rfl|h; exact ny; exact (closed i h).2)
      simp only [List.length_cons,Int.natCast_succ] at ev
      omega
    · have hw := mirror_sum (d-1) (d-1) l nd (by
        intro i hi
        rcases (closed i hi).1 with h|h|h
        · exact h
        · exact (x ((show i=d-1-N by omega) ▸ hi)).elim
        · exact (y ((show i=d-1-(N-1) by omega) ▸ hi)).elim) id (by intro i _; change i + (_ - i) = _; omega)
      have h := Int.mul_le_mul_of_nonneg_left (show N-1+1 ≤ d-1 by omega)
        (show 0 ≤ (l.length : Int) by omega)
      rw [Int.mul_add,Int.mul_one] at h
      apply List.length_eq_zero_iff.mp
      omega

private theorem odd_cancel (e : Nat) (a b : Int) (odd : a % 2 = 1)
    (div : (2 : Int)^e ∣ a*b) : (2 : Int)^e ∣ b := by
  induction e generalizing b with
  | zero => simp
  | succ e ih =>
    rw [Int.pow_succ] at div ⊢
    have two : (2 : Int) ∣ a*b := Int.dvd_trans ⟨2^e, Int.mul_comm ..⟩ div
    rw [Int.dvd_iff_emod_eq_zero,Int.mul_emod,odd,Int.one_mul] at two
    obtain ⟨c,hc⟩ : (2 : Int) ∣ b := by omega
    rw [hc,← Int.mul_assoc] at div
    rw [hc, Int.mul_comm (2 : Int) c]
    rw [Int.mul_right_comm] at div
    exact Int.mul_dvd_mul_right 2 (ih c (Int.dvd_of_mul_dvd_mul_right (by decide : (2:Int) ≠ 0) div))

private theorem factor_rule (N d : Int) (big : N+1 < d)
    (factor : ∀ a b : Int, (a+b)%2=1 → d ∣ a*b → d ∣ a ∨ d ∣ b) :
    CollisionRule N d := by
  intro i k hi ui hk uk ne h
  have div : d ∣ (i-k)*(i+k+1) := by
    rw [show (i-k)*(i+k+1) = label i - label k by unfold label; grind]
    exact h
  rcases factor (i-k) (i+k+1) (by omega) div with small|large
  · by_cases less : i < k
    · have := Int.le_of_dvd (show 0 < -(i-k) by omega) (Int.dvd_neg.mpr small)
      omega
    · have := Int.le_of_dvd (show 0 < i-k by omega) small
      omega
  · have := Int.le_of_dvd (show 0 < i+k+1 by omega) large
    by_cases h : i+k+1 = d
    · omega
    · have := Int.le_of_dvd (show 0 < i+k+1-d by omega)
        (Int.dvd_sub large (Int.dvd_refl d))
      omega

theorem prime_rule (N d : Int) (big : N+1 < d)
    (prime : ∀ a b : Int, d ∣ a*b → d ∣ a ∨ d ∣ b) : CollisionRule N d :=
  factor_rule N d big (fun a b _ => prime a b)

theorem power_two_rule (N : Int) (e : Nat) (big : N+1 < (2 : Int)^e) :
    CollisionRule N (2^e) := by
  apply factor_rule _ _ big
  intro a b odd h
  by_cases ha : a % 2 = 1
  · exact Or.inr (odd_cancel e a b ha h)
  · exact Or.inl (odd_cancel e b a (by omega) (by rw [Int.mul_comm]; exact h))

private theorem strict_label (i k : Int) (hi : 0 ≤ i) (lt : i < k) : label i < label k := by
  have := Int.mul_pos (show 0 < k-i by omega) (show 0 < k+i+1 by omega)
  rw [show (k-i)*(k+i+1) = label k - label i by unfold label; grind] at this
  omega

theorem large_rule (N d : Int) (big : N*(N+1) < d) : CollisionRule N d := by
  have impossible (i k : Int) (hi : 0 ≤ i) (ik : i < k) (uk : k ≤ N)
      (h : d ∣ label k - label i) : False := by
    have pos := strict_label i k hi ik
    have := Int.le_of_dvd (show 0 < label k - label i by omega) h
    have hi0 : 0 ≤ label i := by
      by_cases hh : i = 0
      · subst i; decide
      · have : label 0 < label i := strict_label _ _ (by decide) (by omega)
        rw [show label 0 = 0 by decide] at this
        omega
    have hn : label k ≤ label N := by
      by_cases hh : k = N
      · rw [hh]; omega
      · have := strict_label k N (by omega) (by omega)
        omega
    change label N < d at big
    omega
  intro i k hi ui hk uk ne h
  by_cases less : i < k
  · exact (impossible i k hi less uk (by rw [← Int.neg_sub]; exact Int.dvd_neg.mpr h)).elim
  · exact (impossible k i hk (by omega) ui h).elim

end Jones.PowerResidues
