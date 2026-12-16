import Proofs.ConwayIsotopy

/-!
# An invertible family for each shortened boundary word

At time zero we have exactly the desired map on the quotient.
At time one every shear has become a local half twist or its inverse.
The images of the four ramification points do not change with time.
-/
namespace Jones.Arborescent.Pillow.Path
open Lean.Grind Lean.Grind.OrderedRing Std Strip
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R]

def S : V := ⟨0,1⟩
def T : V := ⟨0,0⟩

def aff (w : M.Word) : Sphere R → Sphere R :=
  onSphere ⟨w.val,M.Word.offset S T w⟩

theorem undo (w : M.Word) (x : Sphere R) :
    aff w.rev (aff w x) = x ∧ aff w (aff w.rev x) = x := by
  induction x using Quot.inductionOn with
  | _ y =>
    exact ⟨congrArg proj (rev S T w y).1,congrArg proj (rev S T w y).2⟩

def Corner (x : Sphere R) :=
  ∃ u v : R, (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1) ∧ x = proj (u,v)

private theorem turn_corner {x : Sphere R} (h : Corner x) :
    Corner (aff .S x) ∧ Corner (aff (.rev .S) x) := by
  obtain ⟨u,v,p,q,rfl⟩ := h
  have a : aff .S (proj (u,v)) = proj (v,1-u) := (quarter u v).1
  have b : aff .S (proj (1-v,u)) = proj (u,v) := by
    have := (quarter (1-v) u).1
    rw [show 1-(1-v) = v by grind] at this
    exact this
  have c := (undo .S (proj (1-v,u))).1
  rw [b] at c
  exact ⟨⟨v,1-u,q,by grind,a⟩,⟨1-v,u,by grind,p,c⟩⟩

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

noncomputable def act (F : Periods R) (t : R) : M.Word → Bool → Sphere R → Sphere R
  | .empty, _, x => x
  | .S, false, x => aff .S x
  | .S, true, x => aff (.rev .S) x
  | .T, r, x => twist F r t x
  | .rev w, r, x => act F t w (!r) x
  | .cat u v, false, x => act F t u false (act F t v false x)
  | .cat u v, true, x => act F t v true (act F t u true x)

theorem reversible (F : Periods R) (t : R) (w : M.Word) (r : Bool) (x : Sphere R) :
    act F t w (!r) (act F t w r x) = x := by
  induction w generalizing r x with
  | empty => rfl
  | S => cases r; exact (undo .S x).1; exact (undo .S x).2
  | T => exact Strip.reversible F r t x
  | rev w ih => exact ih (!r) x
  | cat u v a b =>
    cases r
    · change act F t v true (act F t u true (act F t u false (act F t v false x))) = x
      exact (congrArg (act F t v true) (a false (act F t v false x))).trans (b false x)
    · change act F t u false (act F t v false (act F t v true (act F t u true x))) = x
      exact (congrArg (act F t u false) (b true (act F t u true x))).trans (a true x)

theorem initial (F : Periods R) (w : M.Word) (x : Sphere R) :
    act F 0 w false x = aff w x := by
  induction w generalizing x with
  | empty =>
    obtain ⟨⟨a,b⟩,_,rfl⟩ := onto F x
    change proj (a,b) = proj (move S T .empty (a,b))
    apply congrArg proj
    simp only [move,affine,linear,shift,M.Word.val,M.one,M.Word.offset,Prod.mk.injEq]; grind
  | S => rfl
  | T => exact congrFun (Strip.start F) x
  | rev w ih =>
    have u := reversible F 0 w false (aff w.rev x)
    rw [ih,(undo w x).2] at u
    exact u
  | cat u v a b =>
    rw [act,b,a]
    induction x using Quot.inductionOn with
    | _ y => exact congrArg proj (cat S T u v y).symm

private theorem twist_corner (F : Periods R) (t : R) (r : Bool)
    {x : Sphere R} (h : Corner x) :
    Corner (twist F r t x) ∧ twist F r t x = twist F r 0 x := by
  obtain ⟨u,v,p,q,rfl⟩ := h
  have hu : interval (u,v).1 := by change interval u; unfold interval; grind
  rw [descend F r t _ hu,descend F r 0 _ hu,fixed_ends r t _ p]
  refine ⟨?_,rfl⟩
  rcases p with p|p
  · subst u
    exact ⟨0,v,Or.inl rfl,q,congrArg proj (by simp only [shiftY,(ends (0:R)).1,Prod.mk.injEq]; grind)⟩
  subst u
  refine ⟨1,1-v,Or.inr rfl,by grind,Quot.sound ?_⟩
  rcases q with rfl|rfl <;> cases r
  · exact ⟨⟨0,0⟩,Or.inl (by simp only [period,shiftY,(ends (0:R)).2,Prod.mk.injEq]; grind)⟩
  · exact ⟨⟨0,-1⟩,Or.inl (by simp only [period,shiftY,(ends (0:R)).2,Prod.mk.injEq]; grind)⟩
  · exact ⟨⟨0,1⟩,Or.inl (by simp only [period,shiftY,(ends (0:R)).2,Prod.mk.injEq]; grind)⟩
  · exact ⟨⟨0,0⟩,Or.inl (by simp only [period,shiftY,(ends (0:R)).2,Prod.mk.injEq]; grind)⟩

theorem marked (F : Periods R) (t : R) (w : M.Word) (r : Bool)
    {x : Sphere R} (h : Corner x) :
    Corner (act F t w r x) ∧ act F t w r x = act F 0 w r x := by
  induction w generalizing r x with
  | empty => exact ⟨h,rfl⟩
  | S => cases r; exact ⟨(turn_corner h).1,rfl⟩; exact ⟨(turn_corner h).2,rfl⟩
  | T => exact twist_corner F t r h
  | rev w ih => exact ih (!r) h
  | cat u v a b =>
    cases r
    · obtain ⟨j,e⟩ := b false h
      obtain ⟨k,d⟩ := a false j
      exact ⟨k,d.trans (congrArg (act F 0 u false) e)⟩
    · obtain ⟨j,e⟩ := a true h
      obtain ⟨k,d⟩ := b true j
      exact ⟨k,d.trans (congrArg (act F 0 v true) e)⟩

noncomputable def drawing (F : Periods R) (t : R) (d : M.Drawing) (x : Sphere R) :=
  onSphere ⟨M.one,M.translation d.halfTurn⟩ (act F t d.word false x)

theorem realizes (F : Periods R) {d : M.Drawing} {g : M.Marking}
    (h : M.Drawing.realizes S T d g) :
    drawing F 0 d = onSphere g ∧
    ∀ x : Sphere R, Corner x → ∀ t : R, drawing F t d x = onSphere g x := by
  have a : drawing F 0 d = onSphere g := by
    rw [← full h]
    funext x
    unfold drawing
    rw [initial]
    induction x using Quot.inductionOn with
    | _ y =>
      change proj (affine _ (move S T d.word y)) = proj (affine (drawn S T d) y)
      apply congrArg proj
      rw [postcompose]
      simp only [affine,shift,linear,M.one,Prod.mk.injEq]
      grind
  refine ⟨a,fun x c t => ?_⟩
  rw [← a]
  unfold drawing
  rw [(marked F t d.word false c).2]

/-- A bounded drawing starts at the recharted original gluing on every
point, with the same marked values at all subsequent times. -/
theorem original (F : Periods R) {x y : Assembly.Slot} (g : M.Marking)
    (a b : Collar) (ha : a.n = x.n) (hb : b.n = y.n)
    (hd : g.linearPart.det = 1)
    (e : V.Projective (g.linearPart.act y.w) x.x)
    (f : V.Projective (g.linearPart.adj.act x.w) y.x) :
    ∃ d : M.Drawing, (d.word.cost : Int) ≤ x.fee + y.fee ∧
      (∀ z : Pt R, drawing F 0 d (proj (affine b.output z)) =
        proj (affine a.input (affine g z))) ∧
      ∀ p : Sphere R, Corner p → ∀ t : R, drawing F t d p = drawing F 0 d p := by
  let e' : Assembly.Edge x y := ⟨g.linearPart,(adjust a b g).offset,hd,e,f⟩
  have ed : e'.marking = adjust a b g := by
    simp only [e',Assembly.Edge.marking,adjust,compose,Collar.input,Collar.undo,ha,hb]
  obtain ⟨_,⟨d,r,rfl⟩,h⟩ := e'.draw S T
  have w := realizes F r
  refine ⟨d,h,fun z => ?_,fun p hp t => ?_⟩
  · rw [w.1,ed,← commute a b g z]
    rfl
  · rw [w.1,w.2 p hp t]

end Jones.Arborescent.Pillow.Path
