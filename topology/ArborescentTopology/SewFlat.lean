import ArborescentTopology.LocalTransport

/-!
# Matching noncommutative local coordinates on a closed seam
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable [Group G] {a : Cochain X G} {b : Cochain Y G}

omit [TopologicalSpace Y] in
theorem Flat.near_fiber (h : Flat a) {f : X → Y} (j : Function.Injective f) (p : Y) :
    ∃ u, ∀ x, f x = p → ∀ᶠ y in 𝓝 x, PrimitiveAt a u y := by
  by_cases e : ∃ x, f x = p
  · obtain ⟨x,rfl⟩ := e
    obtain ⟨u,v⟩ := h x
    exact ⟨u,fun y t => by rw [j t];exact v⟩
  exact ⟨fun _ => 1,fun x t => (e ⟨x,t⟩).elim⟩

variable (P : Ports Z X Y)

theorem align (e : Agree (pull a P.l) (pull b P.r)) (p : P.Space)
    {f : X → G} {g : Y → G}
    (l : ∀ x, P.left x = p → ∀ᶠ u in 𝓝 x, PrimitiveAt a f u)
    (r : ∀ y, P.right y = p → ∀ᶠ v in 𝓝 y, PrimitiveAt b g v) :
    ∃ k : G, ∀ z, P.right (P.r z) = p → ∀ᶠ w in 𝓝 z, f (P.l w) = g (P.r w) * k := by
  by_cases j : ∃ z, P.right (P.r z) = p
  · obtain ⟨z,rfl⟩ := j
    refine ⟨(g (P.r z))⁻¹ * f (P.l z),fun w t => ?_⟩
    rw [P.b.injective (P.right_inj t)]
    have u := ((l _ (P.seam z)).self_of_nhds).pullback P.a.continuous.continuousAt rfl
    have v := ((r _ rfl).self_of_nhds).pullback P.b.continuous.continuousAt rfl
    filter_upwards [u,v,e z] with y m n q
    change a (P.l z) (P.l y) * f (P.l z) = f (P.l y) at m
    change b (P.r z) (P.r y) * g (P.r z) = g (P.r y) at n
    change a (P.l z) (P.l y) = b (P.r z) (P.r y) at q
    rw [← m,← n,q,mul_assoc,mul_inv_cancel_left]
  exact ⟨1,fun z t => (j ⟨z,t⟩).elim⟩

def patch (f : X → G) (g : Y → G) : P.Space → G :=
  Function.extend P.left f (Function.extend P.right g (fun _ => 1))

theorem patch_left (f : X → G) (g : Y → G) :
    patch P f g ∘ P.left = f := funext (P.left_inj.extend_apply _ _)

theorem patch_right {f : X → G} {g : Y → G} (y : Y)
    (h : ∀ z, P.r z = y → f (P.l z) = g (P.r z)) : patch P f g (P.right y) = g y := by
  by_cases l : ∃ x, P.left x = P.right y
  · obtain ⟨x,t⟩ := l
    obtain ⟨z,rfl,rfl⟩ := P.meet.mp t
    rw [← t]
    exact (congrFun (patch_left P f g) _).trans (h z rfl)
  rw [patch,Function.extend_apply' _ _ _ l,P.right_inj.extend_apply]

variable [CompactSpace Z] [T2Space Y]

theorem local_patches (h : Flat a) (k : Flat b)
    (e : Agree (pull a P.l) (pull b P.r)) (p : P.Space) :
    ∃ F : P.Space → G,
      (∀ x, P.left x = p → ∀ᶠ u in 𝓝 x, PrimitiveAt a (F ∘ P.left) u) ∧
      (∀ y, P.right y = p → ∀ᶠ v in 𝓝 y, PrimitiveAt b (F ∘ P.right) v) := by
  obtain ⟨f,l⟩ := h.near_fiber P.left_inj p
  obtain ⟨g,r⟩ := k.near_fiber P.right_inj p
  obtain ⟨w,d⟩ := align P e p l r
  let t (y) := g y * w
  refine ⟨patch P f t,by rw [patch_left];exact l,?_⟩
  rintro y rfl
  have m : ∀ᶠ v in 𝓝 y, t v = (patch P f t ∘ P.right) v := by
    have j : ∀ z, P.r z = y → ∀ᶠ u in 𝓝 z, f (P.l u) = t (P.r u) :=
      fun z a => d z (congrArg P.right a)
    exact (nearby P.b.continuous.isClosedMap j).mono (fun v i => (patch_right P v i).symm)
  filter_upwards [r y rfl,m.eventually_nhds] with v u j
  exact (u.right w).congr j

variable [CompactSpace X] [T2Space X] [CompactSpace Y]

theorem sew_same (h : Flat a) (k : Flat b) (e : Agree (pull a P.l) (pull b P.r)) :
    ∃ c : Cochain P.Space G, Flat c ∧ Agree a (pull c P.left) ∧ Agree b (pull c P.right) := by
  choose F l r using local_patches P h k e
  let c : Cochain P.Space G := fun p q => F p q * (F p p)⁻¹
  have u : Agree a (pull c P.left) := by
    intro x
    filter_upwards [(l (P.left x) x rfl).self_of_nhds] with y t
    change a x y = F _ _ * (F _ _)⁻¹
    change _ * F (P.left x) (P.left x) = F (P.left x) (P.left y) at t
    rw [← t,mul_inv_cancel_right]
  have v : Agree b (pull c P.right) := by
    intro x
    filter_upwards [(r (P.right x) x rfl).self_of_nhds] with y t
    change b x y = F _ _ * (F _ _)⁻¹
    change _ * F (P.right x) (P.right x) = F (P.right x) (P.right y) at t
    rw [← t,mul_inv_cancel_right]
  refine ⟨c,?_,u,v⟩
  intro p
  refine ⟨F p,?_⟩
  have j := nearby P.left_continuous.isClosedMap (l p)
  have m := nearby P.right_continuous.isClosedMap (r p)
  filter_upwards [j,m] with q d w
  apply Periods.sewn_nhds P
  · rintro x rfl
    filter_upwards [d x rfl,u x] with y i t
    exact (congrArg (fun z => z * F p (P.left x)) t.symm).trans i
  rintro x rfl
  filter_upwards [w x rfl,v x] with y i t
  exact (congrArg (fun z => z * F p (P.right x)) t.symm).trans i

end Jones.Arborescent.Pillow.Geometry.Holonomy
