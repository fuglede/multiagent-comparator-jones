import ArborescentTopology.Integrals

/-!
# The period character detects exactness
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

variable {X G : Type} [TopologicalSpace X] [AddCommGroup G]
variable {c : Cochain X G} {x y : X}

theorem paths_agree (h : Closed c) (a : ∀ γ : Route x x, integral h γ = 0)
    (γ δ : Route x y) : integral h γ = integral h δ := by
  have t := a (γ.trans δ.symm)
  rw [integral_trans,integral_symm,← sub_eq_add_neg,sub_eq_zero] at t
  exact t

theorem lift_label (h : Closed c) (g : _root_.Path x y) (L : C(I,Sheet c))
    (p : Sheet.base ∘ L = g) : integral h (.mk g) = (L 1).label - (L 0).label := by
  have a := Sheet.potential h L.continuous
  rw [p] at a
  exact integrate h g a

theorem unique_end (h : Closed c) (a : ∀ γ : Route x x, integral h γ = 0)
    (g d : _root_.Path x y) (L M : C(I,Sheet c)) (u : L 0 = M 0)
    (p : Sheet.base ∘ L = g) (q : Sheet.base ∘ M = d) : L 1 = M 1 := by
  have t := paths_agree h a (.mk g) (.mk d)
  rw [lift_label h g L p,lift_label h d M q,u,sub_left_inj] at t
  have b : (L 1).base = (M 1).base :=
    ((congrFun p 1).trans g.target).trans ((congrFun q 1).trans d.target).symm
  exact (show ∀ l m : Sheet c, l.base = m.base → l.label = m.label → l = m by
    rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl) _ _ b t

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

theorem exact_of_zero (h : Closed c) (a : ∀ γ : Route x x, integral h γ = 0) : Exact c := by
  let e : Sheet c := ⟨x,0⟩
  let p := Sheet.cover h
  have s : ∃! F : C(X,Sheet c), F x = e ∧ Sheet.base ∘ F = id := by
    apply p.isLocalHomeomorph.existsUnique_continuousMap_lifts (.id X) x e rfl
    · intro g t
      obtain ⟨L,u,b⟩ := p.exists_path_lifts g e t
      exact ⟨L,b,u⟩
    intro g d L M f k i j l r z
    exact unique_end h a (y := g 1) ⟨g,f,rfl⟩ ⟨d,k,z.symm⟩ L M (i.trans j.symm) l r
  obtain ⟨F,⟨_,t⟩,_⟩ := s
  have q := Sheet.potential h F.continuous
  rw [t] at q
  exact ⟨_,q⟩

theorem exact_iff (h : Closed c) (x : X) : Exact c ↔ character h x = 1 := by
  constructor
  · intro p
    apply MonoidHom.ext
    intro γ
    exact congrArg Multiplicative.ofAdd (p.vanish h γ.toPath)
  intro k
  apply exact_of_zero (x := x) h
  intro γ
  let w : FundamentalGroup X x := .of γ
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun k w)

theorem same_character {d : Cochain X G} (h : Closed c) (b : Closed d) (x : X) :
    Exact (c-d) ↔ character h x = character b x := by
  constructor
  · intro p
    apply MonoidHom.ext
    intro γ
    have e := p.vanish (h.sub b) γ.toPath
    rw [integral_sub h b,sub_eq_zero] at e
    exact congrArg Multiplicative.ofAdd e
  intro k
  apply exact_of_zero (x := x) (h.sub b)
  intro γ
  rw [integral_sub h b,sub_eq_zero]
  let w : FundamentalGroup X x := .of γ
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun k w)

end Jones.Arborescent.Pillow.Geometry.Periods
