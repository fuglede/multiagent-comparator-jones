import ArborescentTopology.SheetCover

/-!
# Integrating a cocycle by Mathlib path and homotopy lifting
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]
variable {c : Cochain X G} {x y z : X}

/-- A cocycle acquires a global primitive on a contractible domain.
The contraction only needs to be specified for the given map. -/
theorem Closed.contract (h : Closed c) (F : C(I × Y,X))
    (p : X) (e : ∀ y, F (0,y) = p) : Exact (pull c (fun y => F (1,y))) := by
  let f : C(Y,Sheet c) := .const _ ⟨p,0⟩
  let H := (Sheet.cover h).liftHomotopy F f e
  have t := Sheet.potential h H.continuous
  rw [(Sheet.cover h).liftHomotopy_lifts F f e] at t
  exact ⟨_,t.pullback (show Continuous (fun y : Y => ((1:I),y)) from
    continuous_const.prodMk continuous_id)⟩

theorem Closed.path (h : Closed c) (γ : C(I,X)) : Exact (pull c γ) := by
  let e : Sheet c := ⟨γ 0,0⟩
  have t := Sheet.potential h ((Sheet.cover h).liftPath γ e rfl).continuous
  rw [(Sheet.cover h).liftPath_lifts] at t
  exact ⟨_,t⟩

abbrev Route {X : Type} [TopologicalSpace X] (x y : X) :=
  _root_.Path.Homotopic.Quotient x y

def integral (h : Closed c) (γ : Route x y) : G :=
  ((Sheet.cover h).monodromy γ ⟨⟨x,0⟩,rfl⟩).val.label

theorem monodromy_label (h : Closed c) (γ : _root_.Path x y)
    (e : (Sheet.base (c := c) ⁻¹' {x})) {f : I → G} (a : Potential (pull c γ) f) :
    ((Sheet.cover h).monodromy (.mk γ) e).val.label = e.val.label + (f 1 - f 0) := by
  let p := Sheet.cover h
  let u := p.liftPath (γ : C(I,X)) e.val (γ.source.trans (Eq.symm e.prop))
  have g : Potential (pull c γ) (Sheet.label ∘ u) := by
    have d := Sheet.potential h u.continuous
    rw [show Sheet.base ∘ u = γ from p.liftPath_lifts ..] at d
    exact d
  have s := g.unique a 0 1
  change (u 1).label - (u 0).label = _ at s
  rw [show u 0 = e.val from p.liftPath_zero ..] at s
  rw [IsCoveringMap.coe_monodromy_mk,← s]
  exact (add_sub_cancel _ _).symm

theorem integrate (h : Closed c) (γ : _root_.Path x y) {f : I → G} (a : Potential (pull c γ) f) :
    integral h (.mk γ) = f 1 - f 0 :=
  (monodromy_label h γ ⟨⟨x,0⟩,rfl⟩ a).trans (zero_add _)

theorem transport (h : Closed c) (γ : Route x y) (e : (Sheet.base (c := c) ⁻¹' {x})) :
    ((Sheet.cover h).monodromy γ e).val.label = e.val.label + integral h γ := by
  induction γ using _root_.Path.Homotopic.Quotient.ind with
  | mk γ =>
    obtain ⟨f,a⟩ := h.path γ
    rw [integrate h γ a,monodromy_label h γ e a]

theorem integral_trans (h : Closed c) (γ : Route x y) (δ : Route y z) :
    integral h (γ.trans δ) = integral h γ + integral h δ := by
  unfold integral
  rw [IsCoveringMap.monodromy_trans_apply,transport h δ]
  rfl

theorem integral_refl (h : Closed c) (x) : integral h (.refl x) = 0 := by
  rw [integral,IsCoveringMap.monodromy_refl]
  rfl

def character (h : Closed c) (x : X) : FundamentalGroup X x →* Multiplicative G where
  toFun p := Multiplicative.ofAdd (integral h p.toPath)
  map_one' := congrArg Multiplicative.ofAdd (integral_refl h x)
  map_mul' p q := by
    change Multiplicative.ofAdd (integral h (q.toPath.trans p.toPath)) =
      Multiplicative.ofAdd (integral h p.toPath + integral h q.toPath)
    rw [integral_trans,add_comm]

theorem integral_symm (h : Closed c) (γ : Route x y) :
    integral h γ.symm = -integral h γ := by
  have e := integral_trans h γ γ.symm
  rw [_root_.Path.Homotopic.Quotient.trans_symm,integral_refl] at e
  exact eq_neg_of_add_eq_zero_right e.symm

theorem integral_pull (h : Closed c) (γ : Route x y) {d : Cochain Y G}
    (a : Closed d) (f : C(X,Y)) (e : c = pull d f) :
    integral h γ = integral a (γ.map f) := by
  subst c
  induction γ using _root_.Path.Homotopic.Quotient.ind with
  | mk γ =>
    obtain ⟨g,p⟩ := h.path γ
    rw [← _root_.Path.Homotopic.Quotient.mk_map]
    exact (integrate h γ p).trans (integrate a (γ.map f.continuous) p).symm

theorem integral_sub {a b : Cochain X G} (h : Closed a) (k : Closed b) (γ : Route x y) :
    integral (h.sub k) γ = integral h γ - integral k γ := by
  induction γ using _root_.Path.Homotopic.Quotient.ind with
  | mk γ =>
    obtain ⟨f,p⟩ := h.path γ
    obtain ⟨g,q⟩ := k.path γ
    rw [integrate h γ p,integrate k γ q,integrate (h.sub k) γ (p.sub q)]
    simp only [Pi.sub_apply]
    abel

theorem integral_potential (h : Closed c) {f} (p : Potential c f) (γ : Route x y) :
    integral h γ = f y - f x := by
  induction γ using _root_.Path.Homotopic.Quotient.ind with
  | mk γ =>
    rw [integrate h γ (p.pullback γ.continuous)]
    simp [γ.source,γ.target]

theorem Exact.vanish (p : Exact c) (h : Closed c) (γ : Route x x) : integral h γ = 0 := by
  obtain ⟨_,q⟩ := p
  rw [integral_potential h q,sub_self]

end Jones.Arborescent.Pillow.Geometry.Periods
