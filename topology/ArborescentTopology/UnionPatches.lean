import ArborescentTopology.CyclicPieces

/-!
# Joining local primitives across a closed seam without compactness
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

namespace UnionSquare

variable {Z X Y T : Type} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] (Q : UnionSquare Z X Y T)

variable {G : Type} [AddCommGroup G]
variable {a : Cochain X G} {b : Cochain Y G} {c : Cochain T G}

def write (f : X → G) (g : Y → G) : T → G :=
  Function.extend Q.left f (Function.extend Q.right g (fun _ => 0))

theorem write_left (f : X → G) (g : Y → G) :
    Q.write f g ∘ Q.left = f := funext (Q.L.injective.extend_apply _ _)

theorem write_right {f : X → G} {g : Y → G} (y : Y)
    (u : ∀ z, Q.r z = y → f (Q.l z) = g (Q.r z)) : Q.write f g (Q.right y) = g y := by
  by_cases t : ∃ x, Q.left x = Q.right y
  · obtain ⟨x,e⟩ := t
    obtain ⟨z,rfl,rfl⟩ := Q.meet.mp e
    rw [← e]
    exact (congrFun (Q.write_left f g) _).trans (u z rfl)
  rw [write,Function.extend_apply' _ _ _ t,Q.R.injective.extend_apply]

theorem near {t : T} {P : T → Prop}
    (l : ∀ x, Q.left x = t → ∀ᶠ u in 𝓝 x, P (Q.left u))
    (r : ∀ y, Q.right y = t → ∀ᶠ v in 𝓝 y, P (Q.right v)) : ∀ᶠ w in 𝓝 t, P w := by
  filter_upwards [nearby Q.L.isClosedMap l,nearby Q.R.isClosedMap r] with w a b
  rcases Q.sides w with ⟨u,rfl⟩ | ⟨v,rfl⟩
  · exact a u rfl
  exact b v rfl

theorem primitive {t : T} {F : T → G}
    (l : ∀ x, Q.left x = t → PotentialAt (pull c Q.left) (F ∘ Q.left) x)
    (r : ∀ y, Q.right y = t → PotentialAt (pull c Q.right) (F ∘ Q.right) y) :
    PotentialAt c F t := by
  apply Q.near
  · rintro x rfl
    exact l x rfl
  rintro y rfl
  exact r y rfl

theorem glue {f : X → G} {g : Y → G}
    (l : Potential (pull c Q.left) f) (r : Potential (pull c Q.right) g)
    (e : ∀ z, f (Q.l z) = g (Q.r z)) : Potential c (Q.write f g) := by
  have k : Q.write f g ∘ Q.right = g := funext fun y => Q.write_right y fun z _ => e z
  intro t
  apply Q.primitive
  · rw [Q.write_left];exact fun x _ => l x
  rw [k];exact fun y _ => r y

omit [TopologicalSpace T] in
theorem centered {f : X → T} (j : Function.Injective f) (h : Closed a) (p : T) :
    ∃ F, ∀ x, f x = p → F x = 0 ∧ ∀ᶠ u in 𝓝 x, PotentialAt a F u := by
  by_cases e : ∃ x, f x = p
  · obtain ⟨x,rfl⟩ := e
    obtain ⟨F,u⟩ := h x
    refine ⟨fun y => F y + -F x,fun y t => ?_⟩
    rw [j t]
    exact ⟨add_neg_cancel _,u.mono fun _ k => k.translate _⟩
  exact ⟨fun _ => 0,fun x t => (e ⟨x,t⟩).elim⟩

theorem patches (h : Closed a) (k : Closed b)
    (e : Agree (pull a Q.l) (pull b Q.r)) (p : T) :
    ∃ H, (∀ x, Q.left x = p → ∀ᶠ u in 𝓝 x, PotentialAt a (H ∘ Q.left) u) ∧
      (∀ y, Q.right y = p → ∀ᶠ v in 𝓝 y, PotentialAt b (H ∘ Q.right) v) := by
  obtain ⟨F,l⟩ := centered Q.L.injective h p
  obtain ⟨G,r⟩ := centered Q.R.injective k p
  refine ⟨Q.write F G,by rw [Q.write_left];exact fun x t => (l x t).2,?_⟩
  rintro y rfl
  have t : ∀ z, Q.r z = y → ∀ᶠ w in 𝓝 z, F (Q.l w) = G (Q.r w) := by
    rintro z rfl
    obtain ⟨u,j⟩ := l _ (Q.seam z)
    obtain ⟨v,i⟩ := r _ rfl
    filter_upwards [Q.a.continuous.continuousAt.eventually j.self_of_nhds,
      Q.b.continuous.continuousAt.eventually i.self_of_nhds,e z] with w x y b
    simpa [pull,x,y,u,v] using b
  have w : ∀ᶠ v in 𝓝 y, G v = (Q.write F G ∘ Q.right) v :=
    (nearby Q.b.isClosedMap t).mono fun v a => (Q.write_right v a).symm
  exact ((r y rfl).2.and w.eventually_nhds).mono fun _ i => i.1.congr i.2

end UnionSquare

end Jones.Arborescent.Pillow.Geometry.Alexander
