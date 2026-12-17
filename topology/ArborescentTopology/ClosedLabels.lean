import ArborescentTopology.TangleCaps

/-!
# Solving a locally constant transition problem on two closed subsets of a ball
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Set Holonomy
open Classical

variable {X G : Type} [TopologicalSpace X] [Group G] {U V : Set X} {t : X → G}

def ConstantAlong (U : Set X) (t : X → G) :=
  ∀ x ∈ U, ∀ᶠ y in 𝓝 x, y ∈ U → t y = t x

def transfer (U : Set X) (t : X → G) (x y : X) :=
  if x ∈ U then if y ∈ U then 1 else t x else 1

theorem transfer_flat (u : IsClosed U) (v : IsClosed V) (w : U ∪ V = univ)
    (l : ConstantAlong (U ∩ V) t) : Flat (transfer U t) := by
  intro x
  let f (z) := if z ∈ U then (1:G) else t x
  have q : ∀ᶠ y in 𝓝 x, y ∈ U ∩ V → t y = t x := by
    by_cases h : x ∈ U ∩ V
    · exact l x h
    filter_upwards [(u.inter v).isOpen_compl.mem_nhds h] with y m
    exact fun a => (m a).elim
  refine ⟨f,?_⟩
  filter_upwards [q] with y m
  by_cases a : y ∈ U
  · by_cases b : y ∈ V
    · exact Eventually.of_forall (fun z => by simp [transfer,f,a,m ⟨a,b⟩])
    filter_upwards [v.isOpen_compl.mem_nhds b] with z d
    have e : z ∈ U := (eq_univ_iff_forall.mp w z).resolve_right d
    simp [transfer,f,a,e]
  filter_upwards [u.isOpen_compl.mem_nhds a] with z d
  simp [transfer,f,a,show z ∉ U from d]

theorem closed_labels {U V : Set Ball} {t : Ball → G}
    (u : IsClosed U) (v : IsClosed V) (w : U ∪ V = univ) (l : ConstantAlong (U ∩ V) t) :
    ∃ f g : Ball → G, ConstantAlong U f ∧ ConstantAlong V g ∧
      ∀ x ∈ U ∩ V, g x = t x * f x := by
  obtain ⟨f,h⟩ := ball_trivial (transfer_flat u v w l)
  let g x := if x ∈ U then t x * f x else f x
  refine ⟨f,g,?_,?_,fun x b => ite_eq_left b.1⟩
  · intro x a
    filter_upwards [h x] with y d
    intro b
    simpa [transfer,a,b] using d.symm
  intro x b
  by_cases a : x ∈ U
  · filter_upwards [h x,l x ⟨a,b⟩] with y d e
    intro r
    by_cases s : y ∈ U
    · have p : f y = f x := by simpa [transfer,a,s] using d.symm
      simp [g,s,a,p,e ⟨s,r⟩]
    simpa [g,transfer,s,a] using d.symm
  filter_upwards [h x,u.isOpen_compl.mem_nhds a] with y d e
  intro _
  simpa [g,transfer,a,show y ∉ U from e] using d.symm

end Jones.Arborescent.Pillow.Geometry.Brown
