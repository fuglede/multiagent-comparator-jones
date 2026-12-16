import Proofs.ConwayCoefficients

/-!
Bound the *data* of drawings despite the arbitrarily many free
rotations, inverse letters, and different parenthesizations allowed
by the word syntax. Matrices grow at most by two per paid letter.
-/
namespace Jones.Arborescent.Catalogue
open Lean.Grind Tree Assembly

def radius (n : Int) : Int := 2^n.toNat

theorem mono {i j : Int} (h : i ≤ j) : radius i ≤ radius j := by
  have aux (n m : Nat) (k : n ≤ m) : (2:Int)^n ≤ 2^m := by
    induction m with
    | zero => have : n = 0 := by omega
              rw [this]; omega
    | succ m ih =>
      by_cases a : n = m+1
      · rw [a]; omega
      have := ih (by omega)
      have : 0 ≤ (2:Int)^m := Int.pow_nonneg (by decide)
      rw [Int.pow_succ]
      omega
  exact aux _ _ (by omega)

theorem one (n : Int) : 1 ≤ radius n := by
  have := mono (i:=0) (j:=n.toNat) (by omega)
  unfold radius at *
  rw [Int.toNat_natCast] at this
  exact this

theorem act (w : M.Word) (r : Bool) (x : V) {k : Int} (hx : x.Fits k) :
    ((if r then w.val.inv else w.val).act x).Fits (k * 2^w.cost) := by
  induction w generalizing r x k with
  | empty | S | T =>
    cases r <;> simp [M.Word.val,M.Word.cost,M.one,M.turn,M.twist,M.inv,M.act,V.Fits] at * <;> omega
  | rev w ih =>
    cases r
    · exact ih true x hx
    · rw [M.Word.val,show w.val.inv.inv = w.val by apply M.eq <;> simp [M.inv]]
      exact ih false x hx
  | cat u v a b =>
    cases r
    · have h := a false _ (b false x hx)
      simp only [Bool.false_eq_true,ite_false] at *
      rw [M.Word.val,Raw.action,M.Word.cost,Int.pow_add,
        Int.mul_comm ((2:Int)^u.cost),← Int.mul_assoc]
      exact h
    · have h := b true _ (a true x hx)
      simp only [ite_true] at *
      have e : (u.val.mul v.val).inv = v.val.inv.mul u.val.inv := by
        apply M.eq <;> simp only [M.inv,M.mul] <;> grind
      rw [M.Word.val,e,Raw.action,M.Word.cost,Int.pow_add,← Int.mul_assoc]
      exact h

theorem entries (w : M.Word) :
    let k := radius w.cost;     -k ≤ w.val.a ∧ w.val.a ≤ k ∧ -k ≤ w.val.b ∧ w.val.b ≤ k ∧
    -k ≤ w.val.c ∧ w.val.c ≤ k ∧ -k ≤ w.val.d ∧ w.val.d ≤ k := by
  have u := act w false ⟨1,0⟩ (k:=1) (by unfold V.Fits; decide)
  have v := act w false ⟨0,1⟩ (k:=1) (by unfold V.Fits; decide)
  simp [M.act,V.Fits,radius] at *
  omega

/-- At least l spare entries in the budget of 12 per crossing. -/
structure Account (l : Int) (p : List Int) (c : Int) : Prop where
  pos : 0 ≤ c
  length : (p.length:Int)+l ≤ 12*c
  letters : ∀ i ∈ p, -radius c ≤ i ∧ i ≤ radius c

variable {l m c d : Int} {p q : List Int}

theorem Account.join (h : Account l p c) (k : Account m q d) :
    Account (l+m) (p++q) (c+d) := by
  have := h.pos
  have := k.pos
  refine ⟨by omega,?_,?_⟩
  · have := h.length
    have := k.length
    rw [List.length_append]; omega
  · intro i e
    have := mono (show c ≤ c+d by omega)
    have := mono (show d ≤ c+d by omega)
    rcases List.mem_append.mp e with e|e
    · have := h.letters i e; omega
    · have := k.letters i e; omega

theorem Account.lower (h : Account l p c) (k : m ≤ l) : Account m p c :=
  ⟨h.pos,by have := h.length; omega,h.letters⟩

def leaf (a : Slot) : List Int := [0,(a.x.shift a.n).q,(a.x.shift a.n).p]
def edge {a b : Slot} (e : Edge a b) : List Int :=
  let g := e.marking.linearPart
  [1,g.a,g.b,g.c,g.d,e.r.q%2,e.r.p%2]

theorem leaf_cost {a : Slot} (u : 2 ≤ a.x.q) (h : LeafWords a c) :
    Account 8 (leaf a) c := by
  obtain ⟨w,j,rfl⟩ := h
  have t := act w false ⟨1,0⟩ (k:=1) (by unfold V.Fits; decide)
  change (w.val.act ⟨1,0⟩).Fits _ at t
  rw [j,Int.one_mul] at t
  have nz : 1 ≤ w.cost := by
    by_cases v : w.cost = 0
    · simp [v,V.Fits,V.shift] at t; omega
    omega
  have := one w.cost
  refine ⟨by omega,by simp [leaf]; omega,?_⟩
  intro i e
  have z : (a.x.shift a.n).Fits (radius w.cost) := by simpa [radius] using t
  simp [leaf] at e
  unfold V.Fits at z
  omega

theorem edge_cost {s t : V} {a b : Slot} {e : Edge a b} (h : e.Words s t c) :
    Account (-7) (edge e) c := by
  obtain ⟨d,⟨j,_⟩,rfl⟩ := h
  have u := entries d.word
  have := one d.word.cost
  refine ⟨by omega,by simp [edge]; omega,?_⟩
  intro i e'
  unfold edge at e'
  rw [← j] at e'
  simp at e'
  dsimp only at u
  omega

end Jones.Arborescent.Catalogue
