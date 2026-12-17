import ArborescentTopology.UnionPatches

/-!
# Gluing cocycles and recording the difference of primitives on the seam
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

namespace UnionSquare

variable {Z X Y T : Type} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] (Q : UnionSquare Z X Y T)

variable {G : Type} [AddCommGroup G]
variable {a : Cochain X G} {b : Cochain Y G} {c : Cochain T G}

theorem sew_same (h : Closed a) (k : Closed b) (e : Agree (pull a Q.l) (pull b Q.r)) :
    ∃ c : Cochain T G, Closed c ∧ Agree a (pull c Q.left) ∧ Agree b (pull c Q.right) := by
  choose F l r using Q.patches h k e
  let c : Cochain T G := fun p q => F p q - F p p
  have u : Agree a (pull c Q.left) := fun x => (l (Q.left x) x rfl).self_of_nhds
  have v : Agree b (pull c Q.right) := fun y => (r (Q.right y) y rfl).self_of_nhds
  refine ⟨c,?_,u,v⟩
  intro p
  refine ⟨F p,?_⟩
  filter_upwards [nearby Q.L.isClosedMap (l p),nearby Q.R.isClosedMap (r p)] with q d w
  exact Q.primitive (fun x i => (d x i).of_agree u) (fun y i => (w y i).of_agree v)

theorem sew (h : Closed a) (k : Closed b) (e : Exact (pull a Q.l - pull b Q.r)) :
    ∃ c : Cochain T G, Closed c ∧ Exact (pull c Q.left - a) ∧ Exact (pull c Q.right - b) := by
  obtain ⟨f,u⟩ := e
  let g := Function.extend Q.r f (fun _ => 0)
  have w (z : Z) : g (Q.r z) = f z := Q.b.injective.extend_apply _ _ _
  have j : Agree (pull a Q.l) (pull (b + diff g) Q.r) := by
    intro z
    filter_upwards [u z] with t p
    change a (Q.l z) (Q.l t) - b (Q.r z) (Q.r t) = _ at p
    change _ = b (Q.r z) (Q.r t) + (g (Q.r t) - g (Q.r z))
    rw [w,w]
    exact sub_eq_iff_eq_add'.mp p
  obtain ⟨c,t,l,r⟩ := Q.sew_same h (k.add (exact_diff g).closed) j
  refine ⟨c,t,l.symm.exact,r.symm.exact.trans ?_⟩
  rw [add_sub_cancel_left]
  exact exact_diff _

def Jump (c : Cochain T G) (u : Z → G) :=
  ∃ f g, Potential (pull c Q.left) f ∧ Potential (pull c Q.right) g ∧
    ∀ z, g (Q.r z) - f (Q.l z) = u z

variable {u : Z → G}

theorem jump_exists (j : ∀ z, ∀ᶠ w in 𝓝 z, u w = u z) :
    ∃ c : Cochain T G, Closed c ∧ Q.Jump c u := by
  let g := Function.extend Q.r u (fun _ => 0)
  have k (z : Z) : g (Q.r z) = u z := Q.b.injective.extend_apply _ _ _
  have e : Agree (pull (diff (0 : X → G)) Q.l) (pull (diff g) Q.r) := by
    intro z
    filter_upwards [j z] with w t
    simp [pull,diff,k,t]
  obtain ⟨c,h,l,r⟩ := Q.sew_same (exact_diff _).closed (exact_diff _).closed e
  exact ⟨c,h,0,g,fun x => (l x).mono fun _ d => d.symm,
    fun y => (r y).mono fun _ d => d.symm,fun z => by simp [k]⟩

theorem jump_local {f : X → G} {g : Y → G} (l : Potential (pull c Q.left) f)
    (r : Potential (pull c Q.right) g) (z : Z) :
    ∀ᶠ w in 𝓝 z, g (Q.r w) - f (Q.l w) = g (Q.r z) - f (Q.l z) := by
  filter_upwards [l.pullback Q.a.continuous z,r.pullback Q.b.continuous z] with w j k
  rw [sub_eq_sub_iff_sub_eq_sub]
  exact k.symm.trans (by simp only [pull,Q.seam] at j ⊢;exact j)

theorem Jump.exact {Q : UnionSquare Z X Y T} (h : Q.Jump c 0) : Exact c := by
  obtain ⟨f,g,l,r,e⟩ := h
  exact ⟨_,Q.glue l r fun z => (sub_eq_zero.mp (e z)).symm⟩

theorem Jump.unique {Q : UnionSquare Z X Y T} {d : Cochain T G}
    (j : Q.Jump c u) (k : Q.Jump d u) : Exact (c-d) := by
  obtain ⟨f,g,l,r,a⟩ := j
  obtain ⟨F,H,L,R,b⟩ := k
  apply Jump.exact (Q := Q)
  exact ⟨f-F,g-H,l.sub L,r.sub R,fun z => by
    simp only [Pi.sub_apply,Pi.zero_apply]
    rw [sub_sub_sub_comm,a,b,sub_self]⟩

end UnionSquare

end Jones.Arborescent.Pillow.Geometry.Alexander
