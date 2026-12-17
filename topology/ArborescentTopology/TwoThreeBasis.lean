import ArborescentTopology.PeripheralWords

/-!
# A two-generator presentation of both marked trefoil exterior groups
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Examples Holonomy

variable {G H : Type} [Group G] [Group H] {b : Bool} {x y : G}

theorem handed_map (b : Bool) (x : G) (f : G →* H) :
    f (handed b x) = handed b (f x) := by cases b <;> simp [handed]

theorem handed_twice (b : Bool) (x : G) : handed b (handed b x) = x := by
  cases b <;> simp [handed]

theorem handed_flip (b : Bool) (x : G) : handed (!b) (handed b x) = x⁻¹ := by
  cases b <;> simp [handed]

theorem handed_inj (b : Bool) : Function.Injective (handed (G := G) b) :=
  Function.LeftInverse.injective (handed_twice b)

structure TwoThreeBasis (x y : G) : Prop where
  relation : x^2 = (y^3)⁻¹
  generate : ∀ S : Subgroup G, x ∈ S → y ∈ S → ∀ g, g ∈ S
  lift : ∀ {H : Type} [Group H] (u v : H), u^2 = (v^3)⁻¹ → ∃ f : G →* H, f x = u ∧ f y = v

theorem TwoThreeBasis.ext (t : TwoThreeBasis x y) {f g : G →* H}
    (l : f x = g x) (r : f y = g y) : f = g :=
  MonoidHom.ext (t.generate (f.eqLocus g) l r)

theorem TwoThreeBasis.transfer (t : TwoThreeBasis x y) (e : H ≃* G) :
    TwoThreeBasis (e.symm x) (e.symm y) := by
  refine ⟨by rw [← map_pow,t.relation,map_inv,map_pow],?_,?_⟩
  · intro S u v g
    have d := t.generate (S.comap e.symm.toMonoidHom) u v (e g)
    exact (e.symm_apply_apply g) ▸ (show e.symm (e g) ∈ S from d)
  intro K _ u v h
  obtain ⟨f,l,r⟩ := t.lift u v h
  exact ⟨f.comp e.toMonoidHom,by simpa using l,by simpa using r⟩

theorem rational_choice {a : Expr} (p : V.UnitVal a.vec.p) (i : Bool) (x : G) :
    ∃ f : Peripheral a i →* G, f (east a i) = x := by
  have t : Primitive a.vec := by
    rcases p with u|u
    · exact ⟨0,1,by simp [u]⟩
    exact ⟨0,-1,by simp [u]⟩
  rcases p with h|h
  · obtain ⟨f,l,_⟩ := cyclic_representation (profile t).1 i x⁻¹
    exact ⟨f,by simpa [h] using l⟩
  obtain ⟨f,l,_⟩ := cyclic_representation (profile t).1 i x
  exact ⟨f,by simpa [h] using l⟩

theorem two_three_basis {a c : Expr} (p : a.box) (q : c.box)
    (u : a.vec.p = -Extremal.handSign b) (v : c.vec.p = Extremal.handSign b)
    (h : a.vec.q = 2) (k : c.vec.q = 3) :
    ∃ x y : Peripheral (a.sum c) false, TwoThreeBasis x y ∧
      east _ false = y*x ∧ north (a.sum c) false = handed b (x^2) := by
  have i : V.UnitVal a.vec.p := by rw [u];cases b <;> unfold V.UnitVal <;> decide
  have j : V.UnitVal c.vec.p := by rw [v];cases b <;> unfold V.UnitVal <;> decide
  have A : Primitive a.vec := by rcases i with t|t;exact ⟨0,1,by simp [t]⟩;exact ⟨0,-1,by simp [t]⟩
  have B : Primitive c.vec := by rcases j with t|t;exact ⟨0,1,by simp [t]⟩;exact ⟨0,-1,by simp [t]⟩
  have s := (profile A).2
  have t := (profile B).2
  obtain ⟨left,l⟩ := rational_generator p true i
  obtain ⟨right,r⟩ := rational_generator q false j
  have e : north a true = handed b (east a true ^ 2) := by
    rw [u,h] at l
    cases b <;> simpa [Extremal.handSign,handed] using l
  have d : north c false = handed b ((east c false ^ 3)⁻¹) := by
    rw [v,k] at r
    cases b <;> simpa [Extremal.handSign,handed] using r
  let C := (piece a).cover
  let D := (piece c).cover
  let x := annLeft C D (east a true)
  let y := annRight C D (east c false)
  obtain ⟨l,r,w,g⟩ := annular_data s t C D
  have m : north (a.sum c) false = handed b (x^2) :=
    l.symm.trans (by rw [show around C true = _ from e,handed_map,map_pow])
  have n : north (a.sum c) false = handed b ((y^3)⁻¹) :=
    r.symm.trans (by rw [show around D false = _ from d,handed_map,map_inv,map_pow])
  refine ⟨x,y,⟨handed_inj b (m.symm.trans n),?_,?_⟩,w,m⟩
  · intro S f z
    apply g S
    · rintro _ ⟨p,rfl⟩
      obtain ⟨a,rfl⟩ := left p
      rw [map_zpow]
      exact S.zpow_mem f a
    rintro _ ⟨p,rfl⟩
    obtain ⟨a,rfl⟩ := right p
    rw [map_zpow]
    exact S.zpow_mem z a
  intro T _ x' y' eq
  obtain ⟨f,f'⟩ := rational_choice i true x'
  obtain ⟨z,z'⟩ := rational_choice j false y'
  have match_eq : f (north a true) = z (north c false) := by
    rw [e,d,handed_map,handed_map,map_inv,map_pow,map_pow,f',z',eq]
  obtain ⟨F,L,R⟩ := annular_lift s t f z match_eq
  exact ⟨F,(L _).trans f',(R _).trans z'⟩

theorem pair_basis (b : Bool) :
    ∃ x y : Peripheral (pairBox b) false, TwoThreeBasis x y ∧
      east _ false = y*x ∧ north (pairBox b) false = handed b (x^2) := by
  obtain ⟨p,q,_,a,c⟩ := denominators b
  exact two_three_basis p q (by cases b <;> rfl) (by cases b <;> rfl) a c

structure HandBasis (b : Bool) (x y m l : G) : Prop extends TwoThreeBasis x y where
  meridian : m = handed b (y*x)
  longitude : l = (x^2)⁻¹ * (y*x)^6

theorem hand_basis (b i : Bool) :
    ∃ x y : Peripheral (hand b) i, HandBasis b x y (north _ i) (east _ i) := by
  obtain ⟨x,y,t,p,q⟩ := pair_basis b
  obtain ⟨e,u,v⟩ := hand_words b i
  rw [q,handed_flip,p] at u
  rw [p] at v
  refine ⟨_,_,t.transfer e,?_,?_⟩
  · apply e.injective
    cases b <;> simp [v,handed]
  apply e.injective
  simp [u]

theorem partner_basis :
    ∃ x y : Peripheral partner true, HandBasis false x y (east _ true)⁻¹ (north _ true) := by
  obtain ⟨x,y,t⟩ := hand_basis false false
  obtain ⟨e,u,v⟩ := change_three (hand false) true false
  unfold partner
  refine ⟨_,_,t.toTwoThreeBasis.transfer e,?_,?_⟩
  · apply e.injective
    rw [map_inv,u,inv_inv,t.meridian]
    simp [handed]
  apply e.injective
  simp [v,t.longitude]

end Jones.Arborescent.Pillow.Geometry.Direct
