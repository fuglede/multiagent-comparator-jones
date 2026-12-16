import ArborescentTopology.CyclicCompare

/-!
# Independence of the unmarked exterior and the choice of generator
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {c : Cochain X ℤ} {d : Cochain Y ℤ}

theorem loop_onto (f : X ≃ₜ Y) (x : X) (q : Route (f x) (f x)) :
    ∃ p : Route x x, p.map ⟨f,f.continuous⟩ = q := by
  induction q using _root_.Path.Homotopic.Quotient.ind with
  | mk q =>
    let p : _root_.Path x x := (q.map f.symm.continuous).cast
      (f.symm_apply_apply _).symm (f.symm_apply_apply _).symm
    have e : p.map f.continuous = q := _root_.Path.ext (funext fun _ => f.apply_symm_apply _)
    exact ⟨.mk p,congrArg _root_.Path.Homotopic.Quotient.mk e⟩

theorem induced_onto (f : X ≃ₜ Y) (x : X) : Function.Surjective (induced f.continuous x) := by
  intro a
  obtain ⟨q,rfl⟩ := class_onto _ a
  obtain ⟨p,e⟩ := loop_onto f x q.toPath
  refine ⟨classOf (.of p),?_⟩
  rw [induced_class]
  exact congrArg (fun r : Route (f x) (f x) => classOf (.of r)) e

theorem unit_value (v : ℤ →+ ℤ) (t : Function.Surjective v) :
    v 1 = 1 ∨ v 1 = -1 := by
  obtain ⟨n,k⟩ := t 1
  rw [AddMonoidHom.apply_int _ v n,zsmul_eq_mul,Int.cast_id,mul_comm] at k
  exact Int.eq_one_or_neg_one_of_mul_eq_one k

theorem integer_bijective (v : ℤ →+ ℤ) (t : Function.Surjective v) : Function.Bijective v := by
  refine ⟨fun a b e => ?_,t⟩
  rw [AddMonoidHom.apply_int _ v a,AddMonoidHom.apply_int _ v b] at e
  rcases unit_value v t with u|u <;> simpa [u] using e

variable [LocallyPathConnectedSpace X] [PathConnectedSpace X]

theorem period_change (h : Closed c) (k : Closed d) (p : Generator h) (q : Generator k)
    (f : X ≃ₜ Y) :
    ∃ u : ℤ ≃+ ℤ, Exact (pull d f - change u.toAddMonoidHom c) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let a := AddEquiv.ofBijective _ (p x)
  let v := (evaluate (k.pullback f.continuous) x).comp a.symm.toAddMonoidHom
  have t : Function.Surjective v := by
    intro n
    obtain ⟨b,e⟩ := (q (f x)).2 n
    obtain ⟨w,rfl⟩ := induced_onto f x b
    rw [evaluate_induced] at e
    exact ⟨a w,by simpa [v] using e⟩
  let u := AddEquiv.ofBijective v (integer_bijective v t)
  refine ⟨u,(same_evaluation (k.pullback f.continuous) (h.map u.toAddMonoidHom) x).mpr ?_⟩
  rw [evaluate_map]
  apply AddMonoidHom.ext
  intro b
  change _ = evaluate _ _ (a.symm (a b))
  rw [a.symm_apply_apply]

theorem unmarked (h : Closed c) (k : Closed d) (p : Generator h) (q : Generator k)
    (f : X ≃ₜ Y) :
    ∃ F : Sheet c ≃ₜ Sheet d, Sheet.base ∘ F = f ∘ Sheet.base ∧
      ∃ s : ℤ, V.UnitVal s ∧ ∀ z n, F (move n z) = move (n*s) (F z) := by
  obtain ⟨u,e⟩ := period_change h k p q f
  obtain ⟨F,b,t⟩ := compare h k f u e
  refine ⟨F,b,u 1,unit_value u.toAddMonoidHom u.surjective,fun z n => ?_⟩
  have a : u n = n * u 1 := by
    simpa using AddMonoidHom.apply_int ℤ u.toAddMonoidHom n
  rw [t,a]

end Jones.Arborescent.Pillow.Geometry.Alexander
