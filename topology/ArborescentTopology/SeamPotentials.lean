import ArborescentTopology.Descent

/-!
# Matching local potentials along an embedded seam
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable [AddCommGroup G] {a : Cochain X G} {b : Cochain Y G}

omit [TopologicalSpace Y] in
theorem Closed.near_fiber (h : Closed a) {f : X → Y} (j : Function.Injective f) (p : Y) :
    ∃ u, ∀ x, f x = p → ∀ᶠ y in 𝓝 x, PotentialAt a u y := by
  by_cases e : ∃ x, f x = p
  · obtain ⟨x,rfl⟩ := e
    obtain ⟨u,v⟩ := h x
    exact ⟨u,fun y t => by rw [j t];exact v⟩
  exact ⟨fun _ => 0,fun x t => (e ⟨x,t⟩).elim⟩

variable (P : Ports Z X Y)

theorem align (e : Agree (pull a P.l) (pull b P.r)) (p : P.Space)
    {f : X → G} {g : Y → G}
    (l : ∀ x, P.left x = p → ∀ᶠ u in 𝓝 x, PotentialAt a f u)
    (r : ∀ y, P.right y = p → ∀ᶠ v in 𝓝 y, PotentialAt b g v) :
    ∃ k : G, ∀ z, P.right (P.r z) = p → ∀ᶠ w in 𝓝 z, f (P.l w) = g (P.r w) + k := by
  by_cases j : ∃ z, P.right (P.r z) = p
  · obtain ⟨z,rfl⟩ := j
    refine ⟨f (P.l z)-g (P.r z),fun w t => ?_⟩
    rw [P.b.injective (P.right_inj t)]
    have u := ((l _ (P.seam z)).self_of_nhds).pullback P.a.continuous.continuousAt rfl
    have v := ((r _ rfl).self_of_nhds).pullback P.b.continuous.continuousAt rfl
    filter_upwards [u,v,e z] with y m n q
    rw [← sub_eq_iff_eq_add',sub_eq_sub_iff_sub_eq_sub]
    exact m.symm.trans (q.trans n)
  exact ⟨0,fun z t => (j ⟨z,t⟩).elim⟩

def patch (f : X → G) (g : Y → G) : P.Space → G :=
  Function.extend P.left f (Function.extend P.right g (fun _ => 0))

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

theorem local_patches (h : Closed a) (k : Closed b)
    (e : Agree (pull a P.l) (pull b P.r)) (p : P.Space) :
    ∃ F : P.Space → G,
      (∀ x, P.left x = p → ∀ᶠ u in 𝓝 x, PotentialAt a (F ∘ P.left) u) ∧
      (∀ y, P.right y = p → ∀ᶠ v in 𝓝 y, PotentialAt b (F ∘ P.right) v) := by
  obtain ⟨f,l⟩ := h.near_fiber P.left_inj p
  obtain ⟨g,r⟩ := k.near_fiber P.right_inj p
  obtain ⟨w,d⟩ := align P e p l r
  let t (y) := g y + w
  refine ⟨patch P f t,by rw [patch_left];exact l,?_⟩
  rintro y rfl
  have m : ∀ᶠ v in 𝓝 y, t v = (patch P f t ∘ P.right) v := by
    have j : ∀ z, P.r z = y → ∀ᶠ u in 𝓝 z, f (P.l u) = t (P.r u) :=
      fun z a => d z (congrArg P.right a)
    exact (nearby P.b.continuous.isClosedMap j).mono (fun v i => (patch_right P v i).symm)
  filter_upwards [r y rfl,m.eventually_nhds] with v u j
  exact (u.translate w).congr j

end Jones.Arborescent.Pillow.Geometry.Periods
