import Proofs.ConwayWordPath

/-!
# Quantitative continuity on the quotient, including the folds

Near means that some representatives lie at sup distance at most r.
It induces the quotient uniformity of the real pillowcase. All estimates
are on pairs of actual quotient points. No continuity of a chosen
fundamental-domain representative is assumed.
-/
namespace Jones.Arborescent.Pillow.Path
open Lean.Grind Lean.Grind.OrderedRing Std Strip
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

def Near (p q : Sphere R) (r : R) : Prop :=
  ∃ x y : Pt R, proj x = p ∧ proj y = q ∧ close x.1 y.1 r ∧ close x.2 y.2 r

omit [DecidableLE R] in
private theorem choose (F : Periods R) {p q : Sphere R} {r : R} (h : Near p q r) :
    ∃ x y : Pt R, proj x = p ∧ proj y = q ∧ interval x.1 ∧ close x.1 y.1 r ∧
      close x.2 y.2 r := by
  obtain ⟨x,y,rfl,rfl,u,v⟩ := h
  obtain ⟨w,i,k,e|e⟩ := cover F x
  · refine ⟨w, period y k,Quot.sound ⟨k,Or.inl e⟩,Quot.sound ⟨k,Or.inl rfl⟩,i,?_⟩
    simp only [e,period,close] at *
    grind
  · refine ⟨w,period (neg y) k,Quot.sound ⟨k,Or.inr e⟩,Quot.sound ⟨k,Or.inr rfl⟩,i,?_⟩
    simp only [e,period,neg,close] at *
    grind

omit [DecidableLE R] in
private theorem diameter (F : Periods R) (p q : Sphere R) {r : R} (h : 1 ≤ r) :
    Near p q r := by
  obtain ⟨x,_,rfl⟩ := onto F p
  obtain ⟨y,_,rfl⟩ := onto F q
  obtain ⟨i,a,b⟩ := F (x.1-y.1+1)
  obtain ⟨j,c,d⟩ := F (x.2-y.2+1)
  refine ⟨x,period y ⟨i,j⟩,rfl,Quot.sound ⟨⟨i,j⟩,Or.inl rfl⟩,?_⟩
  simp only [period,close]
  grind

/-- At either fold the two signed displacements must be added after
subtracting the common endpoint value. -/
private theorem across {t s u v r : R} (a : interval t) (b : interval s)
    (i : interval u) (j : interval v) (d : Int)
    (e : (d = 0 ∧ u+v ≤ r) ∨ (d = 1 ∧ 2-u-v ≤ r)) :
    close (slide t u + slide s v) (2*(d:R)) (3*r) := by
  obtain ⟨l,m⟩ := i
  obtain ⟨o,p⟩ := j
  rcases e with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · have x := along a l
    have y := along b o
    rw [(ends t).1] at x
    rw [(ends s).1] at y
    unfold close; grind
  · have x := along a m
    have y := along b p
    rw [(ends t).2] at x
    rw [(ends s).2] at y
    unfold close; grind

private theorem crossing (F : Periods R) (inv : Bool) {x y : Pt R} {t s r : R}
    (a : interval t) (b : interval s) (i : interval x.1)
    (u : close x.1 y.1 r) (v : close x.2 y.2 r)
    (d : Int) (j : interval (2*(d:R)-y.1))
    (e : (d = 0 ∧ x.1+(2*(d:R)-y.1) ≤ r) ∨
      (d = 1 ∧ 2-x.1-(2*(d:R)-y.1) ≤ r)) :
    Near (twist F inv t (proj x)) (twist F inv s (proj y)) (5*r) := by
  let z : Pt R := (2*d-y.1,-y.2)
  have f : proj z = proj y := Quot.sound ⟨⟨d,0⟩,Or.inr (by
    simp only [z,period,neg,Prod.mk.injEq]; grind)⟩
  rw [← f,descend F inv t x i,descend F inv s z j]
  have k := across a b i j d e
  let l : V := ⟨d,if inv then -d else d⟩
  refine ⟨_,period (neg (shiftY inv s z)) l,rfl,Quot.sound ⟨l,Or.inr rfl⟩,?_⟩
  cases inv <;> simp only [z,l,period,neg,shiftY,close,Bool.false_eq_true,ite_false,ite_true] at *
  all_goals grind

theorem twist_near (F : Periods R) (inv : Bool) {p q : Sphere R} {t s r : R}
    (a : interval t) (b : interval s) (c : close t s r) (h : Near p q r) :
    Near (twist F inv t p) (twist F inv s q) (5*r) := by
  by_cases small : r ≤ 1
  · obtain ⟨x,y,rfl,rfl,i,u,v⟩ := choose F h
    by_cases j : interval y.1
    · rw [descend F inv t x i,descend F inv s y j]
      exact ⟨_,_,rfl,rfl,uniform inv a j c u v⟩
    by_cases m : y.1 < 0
    · apply crossing F inv a b i u v 0
      · unfold interval at *; unfold close at u; grind
      · exact Or.inl ⟨rfl,by unfold close at u; grind⟩
    apply crossing F inv a b i u v 1
    · unfold interval at *; unfold close at u; grind
    · exact Or.inr ⟨rfl,by unfold close at u; grind⟩
  exact diameter F _ _ (by grind)


/-- Multiplication by five once per shear. -/
def bound : Nat → R → R
  | 0, r => r
  | n+1, r => 5 * bound n r

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem bound_add (m n : Nat) (r : R) :
    bound (m+n) r = bound n (bound m r) := by
  induction n with
  | zero => rfl
  | succ n ih => change 5*bound (m+n) r = 5*bound n (bound m r); rw [ih]

omit [DecidableLE R] in
theorem bound_time (n : Nat) {s t r : R} (c : close s t r) :
    close s t (bound n r) := by
  induction n with
  | zero => exact c
  | succ n ih =>
    rw [bound]
    unfold close at *
    grind

theorem word_near (F : Periods R) {t s : R} (a : interval t) (b : interval s)
    (w : M.Word) (inv : Bool) {p q : Sphere R} {r : R} (c : close t s r) (h : Near p q r) :
    Near (act F t w inv p) (act F s w inv q) (bound w.cost r) := by
  induction w generalizing inv p q r with
  | empty => exact h
  | S =>
    obtain ⟨x,y,rfl,rfl,u,v⟩ := h
    cases inv
    · refine ⟨move S T .S x,move S T .S y,rfl,rfl,?_⟩
      simp only [close,move,affine,shift,linear,M.Word.val,M.turn,M.Word.cost,bound] at *
      grind
    · refine ⟨move S T (.rev .S) x,move S T (.rev .S) y,rfl,rfl,?_⟩
      simp only [close,move,affine,shift,linear,M.Word.val,M.inv,M.turn,M.Word.cost,bound] at *
      grind
  | T => exact twist_near F inv a b c h
  | rev w ih => exact ih (!inv) c h
  | cat u v x y =>
    cases inv
    · rw [M.Word.cost,Nat.add_comm,bound_add]
      exact x false (bound_time v.cost c) (y false c h)
    · rw [M.Word.cost,bound_add]
      exact y true (bound_time u.cost c) (x true c h)

def flip (k : V) : Sphere R → Sphere R := onSphere ⟨M.one,k⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem flip_twice (k : V) (x : Sphere R) : flip k (flip k x) = x := by
  induction x using Quot.inductionOn with
  | _ y =>
    apply Quot.sound
    refine ⟨k,Or.inl ?_⟩
    simp only [affine,period,shift,linear,M.one,Prod.mk.injEq]
    grind

omit [DecidableLE R] in
theorem flip_near (k : V) {p q : Sphere R} {r : R} (h : Near p q r) :
    Near (flip k p) (flip k q) r := by
  obtain ⟨x,y,rfl,rfl,u,v⟩ := h
  refine ⟨affine ⟨M.one,k⟩ x,affine ⟨M.one,k⟩ y,rfl,rfl,?_⟩
  simp only [affine,shift,linear,M.one,close] at *
  grind

noncomputable def backwards (F : Periods R) (t : R) (d : M.Drawing) (p : Sphere R) :=
  act F t d.word true (flip (M.translation d.halfTurn) p)

theorem inverse_drawing (F : Periods R) (t : R) (d : M.Drawing) (p : Sphere R) :
    backwards F t d (drawing F t d p) = p ∧ drawing F t d (backwards F t d p) = p := by
  let k := M.translation d.halfTurn
  change act F t d.word true (flip k (flip k (act F t d.word false p))) = p ∧
    flip k (act F t d.word false (act F t d.word true (flip k p))) = p
  have v : act F t d.word false (act F t d.word true (flip k p)) = flip k p :=
    reversible F t d.word true (flip k p)
  rw [flip_twice,v,flip_twice]
  exact ⟨reversible F t d.word false p,rfl⟩

theorem joint (F : Periods R) (d : M.Drawing) {p q : Sphere R} {t s r : R}
    (a : interval t) (b : interval s) (c : close t s r) (h : Near p q r) :
    Near (drawing F t d p) (drawing F s d q) (bound d.word.cost r) ∧
    Near (backwards F t d p) (backwards F s d q) (bound d.word.cost r) :=
  ⟨flip_near _ (word_near F a b d.word false c h),
    word_near F a b d.word true c (flip_near _ h)⟩

end Jones.Arborescent.Pillow.Path
