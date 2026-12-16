import ArborescentTopology.SwitchBall

/-!
# Paths in the cyclic cover and the test for lifting a loop
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {X : Type} [TopologicalSpace X] {c : Cochain X ℤ}

def move (n : ℤ) (p : Sheet c) : Sheet c := ⟨p.base,p.label + n⟩

theorem move_continuous (h : Closed c) (n : ℤ) : Continuous (move (c := c) n) :=
  Sheet.continuous Sheet.base_continuous
    ((Sheet.potential h (continuous_id (X := Sheet c))).translate n)

def deck (h : Closed c) (n : ℤ) : Sheet c ≃ₜ Sheet c where
  toFun := move n
  invFun := move (-n)
  left_inv p := by simp [move]
  right_inv p := by simp [move]
  continuous_toFun := move_continuous h _
  continuous_invFun := move_continuous h _

omit [TopologicalSpace X] in
theorem move_add (n m : ℤ) (p : Sheet c) : move n (move m p) = move (n+m) p := by
  simp [move,add_assoc,add_comm m n]

/-- Endpoints of the actual lifted path. -/
theorem lift_route (h : Closed c) {x y : X} (p : Route x y) (m n : ℤ)
    (e : integral h p = n-m) :
    ∃ γ : _root_.Path (⟨x,m⟩ : Sheet c) ⟨y,n⟩,
      (_root_.Path.Homotopic.Quotient.mk γ).map ⟨Sheet.base,Sheet.base_continuous⟩ = p := by
  induction p using _root_.Path.Homotopic.Quotient.ind with
  | mk p =>
    obtain ⟨f,t⟩ := h.path p
    have q := (integrate h p t).symm.trans e
    let u : I → Sheet c := fun v => ⟨p v,f v + (m - f 0)⟩
    have a : Continuous u := Sheet.continuous p.continuous (t.translate _)
    have b : u 0 = ⟨x,m⟩ := by simp [u]
    have d : u 1 = ⟨y,n⟩ := by simp [u];omega
    let γ : _root_.Path (⟨x,m⟩ : Sheet c) ⟨y,n⟩ := ⟨⟨u,a⟩,b,d⟩
    exact ⟨γ,rfl⟩

theorem projects (h : Closed c) {p q : Sheet c} (γ : Route p q) :
    integral h (γ.map ⟨Sheet.base,Sheet.base_continuous⟩) = q.label - p.label := by
  induction γ using _root_.Path.Homotopic.Quotient.ind with
  | mk γ =>
    have t := Sheet.potential h γ.continuous
    change integral h (.mk (γ.map Sheet.base_continuous)) = _
    rw [integrate h _ t]
    simp

theorem joined_iff (h : Closed c) (p q : Sheet c) :
    Joined p q ↔ ∃ γ : Route p.base q.base, integral h γ = q.label - p.label := by
  constructor
  · rintro ⟨γ⟩
    exact ⟨_,projects h (.mk γ)⟩
  rintro ⟨γ,e⟩
  exact ⟨(lift_route h γ _ _ e).choose⟩

abbrev projection (c : Cochain X ℤ) : C(Sheet c,X) := ⟨Sheet.base,Sheet.base_continuous⟩

theorem loop_lifts (h : Closed c) (x : X) (m : ℤ) (p : FundamentalGroup X x) :
    p ∈ (FundamentalGroup.map (projection c) ⟨x,m⟩).range ↔
      evaluate h x (classOf p) = 0 := by
  rw [evaluate_class,MonoidHom.mem_range]
  constructor
  · rintro ⟨g,rfl⟩
    exact (projects h g.toPath).trans (sub_self m)
  intro k
  obtain ⟨γ,e⟩ := lift_route h p.toPath m m (by rw [k,sub_self])
  exact ⟨.of (.mk γ),congrArg (fun q : Route x x => (show FundamentalGroup X x from .of q)) e⟩

theorem commutator_image (h : Closed c) {x : X} (k : Function.Injective (evaluate h x))
    (m : ℤ) :
    (FundamentalGroup.map (projection c) ⟨x,m⟩).range = commutator (FundamentalGroup X x) := by
  apply Subgroup.ext
  intro p
  rw [loop_lifts h,← Group.Abelianization.ker_of,MonoidHom.mem_ker,← map_zero (evaluate h x),
    k.eq_iff]
  rfl

theorem connected_lift [PathConnectedSpace X] (h : Closed c) {x : X}
    (k : Function.Surjective (evaluate h x)) : PathConnectedSpace (Sheet c) := by
  have t (p : Sheet c) : Joined (⟨x,0⟩ : Sheet c) p := by
    obtain ⟨γ⟩ := PathConnectedSpace.joined x p.base
    obtain ⟨a,u⟩ := k (p.label - integral h (.mk γ))
    obtain ⟨v,rfl⟩ := class_onto x a
    rw [evaluate_class] at u
    apply (joined_iff h _ _).mpr
    exact ⟨v.toPath.trans (.mk γ),by rw [integral_trans,u,sub_add_cancel,sub_zero]⟩
  exact ⟨⟨⟨x,0⟩⟩,fun p q => (t p).symm.trans (t q)⟩

theorem all_deck [PreconnectedSpace (Sheet c)] (h : Closed c) (x : X) (f : Sheet c → Sheet c)
    (u : Continuous f) (p : Sheet.base ∘ f = Sheet.base) : ∃! n : ℤ, f = move n := by
  let a : Sheet c := ⟨x,0⟩
  have v : f a = move (f a).label a := by
    have e : (f a).base = x := congrFun p a
    conv => lhs;rw [← show (⟨(f a).base,(f a).label⟩ : Sheet c) = f a by rfl]
    simp [move,a,e]
  refine ⟨_,(Sheet.cover h).eq_of_comp_eq u (move_continuous h _) p a v,?_⟩
  intro n d
  rw [d]
  simp [a,move]

end Jones.Arborescent.Pillow.Geometry.Alexander
