import ArborescentTopology.SeamPotentials

/-!
# Descent of additive cocycles for an annulus or torus gluing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
theorem overlap (P : Ports Z X Y) (c : Cochain P.Space G) :
    pull (pull c P.left) P.l = pull (pull c P.right) P.r := by
  funext x y
  simp only [pull,P.seam]

variable [AddCommGroup G]

def diff (f : X → G) : Cochain X G := fun x y => f y - f x

theorem exact_diff (f : X → G) : Exact (diff f) :=
  ⟨f,fun _ => Eventually.of_forall fun _ => rfl⟩

theorem Exact.add {a b : Cochain X G} (h : Exact a) (k : Exact b) : Exact (a+b) := by
  obtain ⟨_,u⟩ := h
  obtain ⟨_,v⟩ := k
  exact ⟨_,u.add v⟩

theorem Exact.sub {a b : Cochain X G} (h : Exact a) (k : Exact b) : Exact (a-b) := by
  obtain ⟨_,u⟩ := h
  obtain ⟨_,v⟩ := k
  exact ⟨_,u.sub v⟩

theorem Exact.trans {a b c : Cochain X G} (h : Exact (a-b)) (k : Exact (b-c)) :
    Exact (a-c) := by
  have t := h.add k
  rwa [show a-b+(b-c)=a-c by abel] at t

variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y]
variable (P : Ports Z X Y) {a : Cochain X G} {b : Cochain Y G}

theorem sew_same (h : Closed a) (k : Closed b) (e : Agree (pull a P.l) (pull b P.r)) :
    ∃ c : Cochain P.Space G, Closed c ∧ Agree a (pull c P.left) ∧ Agree b (pull c P.right) := by
  choose F l r using local_patches P h k e
  let c : Cochain P.Space G := fun p q => F p q - F p p
  have u : Agree a (pull c P.left) := fun x => (l (P.left x) x rfl).self_of_nhds
  have v : Agree b (pull c P.right) := fun y => (r (P.right y) y rfl).self_of_nhds
  refine ⟨c,?_,u,v⟩
  intro p
  refine ⟨F p,?_⟩
  have j := nearby P.left_continuous.isClosedMap (l p)
  have m := nearby P.right_continuous.isClosedMap (r p)
  filter_upwards [j,m] with q d w
  exact sewn_local P (fun x i => (d x i).of_agree u) (fun y i => (w y i).of_agree v)

theorem sew (h : Closed a) (k : Closed b) (e : Exact (pull a P.l - pull b P.r)) :
    ∃ c : Cochain P.Space G, Closed c ∧
      Exact (pull c P.left - a) ∧ Exact (pull c P.right - b) := by
  obtain ⟨f,p⟩ := e
  let g := Function.extend P.r f (fun _ => 0)
  have w (z : Z) : g (P.r z) = f z := P.b.injective.extend_apply _ _ _
  have j : Agree (pull a P.l) (pull (b + diff g) P.r) := by
    intro z
    filter_upwards [p z] with t u
    change a (P.l z) (P.l t) - b (P.r z) (P.r t) = _ at u
    change _ = b (P.r z) (P.r t) + (g (P.r t) - g (P.r z))
    rw [w,w]
    exact sub_eq_iff_eq_add'.mp u
  obtain ⟨c,t,l,r⟩ := sew_same P h (k.add (exact_diff g).closed) j
  refine ⟨c,t,l.symm.exact,r.symm.exact.trans ?_⟩
  rw [add_sub_cancel_left]
  exact exact_diff _

end Jones.Arborescent.Pillow.Geometry.Periods
