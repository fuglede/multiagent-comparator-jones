import ArborescentTopology.GaussSwitches

/-!
# Switching cube estimates for rectangular diagrams with arbitrary heights
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

variable {N : ℕ} {P Q : Index N → Space} {i j : Index N} {t u : I} {d : ℝ}

open Screen.Bracket Screen.Bracket.Model

variable {S : Set Bool} {b : Bool}

variable [NeZero N] {n : ℕ}

def cube (v : 1 < N) (p : Generic P) (c : Cell N → Bool) (L : List (Cell N)) : Family :=
  fun s => data v p (resolve c L s)

theorem reading_cube (P : Index N → Space) (S : Set Bool) (c : Cell N → Bool) (L : List (Cell N)) :
    ReadsCube L.length (fun s => reading P S (resolve c L s)) :=
  gauss_switches S (marks P S) Subtype.val_injective c L

theorem cube_switches (v : 1 < N) (p : Generic P) (c : Cell N → Bool) (L : List (Cell N)) :
    Switches L.length (cube v p c L) :=
  ⟨reading_cube P _ c L,fun _ => reading_cube P _ c L⟩

theorem switches_congr {F G : Family} (w : Switches n F)
    (h : ∀ s : List Bool, s.length = n → G s = F s) : Switches n G := by
  have t (f : PairData → Network) (p : ReadsCube n (fun s => f (F s))) :
      ReadsCube n (fun s => f (G s)) := by
    obtain ⟨ι,w,L,A,v,e⟩ := p
    exact ⟨ι,w,L,A,v,fun s j => by simpa only [h s j] using e s j⟩
  exact ⟨t _ w.1,fun i => t (fun d => d.part i) (w.2 i)⟩

theorem resolve_at {α : Type} (f g : α → Bool) (L : List α) {s : List Bool}
    (l : s.length = L.length) {a} (h : a ∈ L) :
    resolve f L s a = resolve g L s a := by
  induction L generalizing s with
  | nil => simp at h
  | cons y L ih =>
    cases s with
    | nil => simp at l
    | cons b s =>
      rw [resolve,resolve]
      by_cases p : a = y
      · simp [p]
      rw [Function.update_of_ne p,Function.update_of_ne p]
      exact ih (by simpa using l) ((List.mem_cons.mp h).resolve_left p)

theorem resolve_update {α : Type} [DecidableEq α] (f : α → Bool) (L : List α) {s : List Bool} (k : s.length = L.length)
    {a} (h : a ∉ L) (b : Bool) :
    resolve (Function.update f a b) L s = resolve f (a::L) (b::s) := by
  rename_i inst
  have t : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst inst
  funext i
  rw [resolve]
  by_cases q : i = a
  · subst i
    rw [resolve_off _ _ _ h,Function.update_self,Function.update_self]
  rw [Function.update_of_ne q]
  by_cases j : i ∈ L
  · exact resolve_at _ _ _ k j
  rw [resolve_off _ _ _ j,resolve_off _ _ _ j,Function.update_of_ne q]

theorem switch_top (v : 1 < N) (p : Generic P) (c : Cell N → Bool) (L : List (Cell N))
    (y : Cell N) (a : n ≤ L.length+1) :
    Compare n L.length (cube v p (Function.update c y true) L)
      (cube v p (Function.update c y false) L) := by
  by_cases j : y ∈ L
  · apply Compare.localChange
    intro s t
    have q (b : Bool) : resolve (Function.update c y b) L s = resolve c L s := by
      funext i
      by_cases w : i ∈ L
      · exact resolve_at _ _ _ t w
      rw [resolve_off _ _ _ w,resolve_off _ _ _ w,
        Function.update_of_ne (show i ≠ y from fun e => w (e.symm ▸ j))]
    simp only [cube,q]
    exact .refl _
  apply Compare.enough a
  apply switches_congr (cube_switches v p c (y::L))
  rintro (_|⟨b,s⟩) h
  · simp at h
  have w : s.length = L.length := by simpa using h
  cases b <;> simp only [cube,Model.halves,resolve_update _ _ w j]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
