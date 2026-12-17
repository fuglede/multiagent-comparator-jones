import ArborescentTopology.DetachPorts

/-!
# Recovering a full product piece inside an annular sum
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [T2Space W]
variable {i : Torus → X} {j : Torus → Y} {k : Torus → W}
variable {p : X → W} {q : Y → W}

theorem insert (F : Charts.Collar i) (G : Charts.Collar j)
    (s : Joint (i ∘ belt true) (j ∘ belt false) p q)
    (t : Spans p q) (l : ∀ z, p (i (belt false z)) = k (belt false z))
    (r : ∀ z, q (j (belt true z)) = k (belt true z)) :
    ∃ (f : X → W) (g : Y → W) (v : Product → W), Junction i j k f g v := by
  obtain ⟨f,a,h⟩ := detach F
  obtain ⟨g,b,m⟩ := detach G
  obtain ⟨v,u,d,e⟩ := side_joint.map (middle h m s) sides_cover
  have n (x y) : p (f x) ≠ q y := by
    intro z
    obtain ⟨w,z,_⟩ := (s.meet _ _).mp z
    exact h.away _ _ z
  have o (y x) : q (g y) ≠ p x := by
    intro z
    obtain ⟨w,_,z⟩ := (s.meet _ _).mp z.symm
    exact m.away _ _ z
  refine ⟨p ∘ f,q ∘ g,v,h.first false s.left u d ?_,m.first true s.right u e ?_,
    fun x y => n x (g y),?_,?_⟩
  · intro x z
    change p (f x) ≠ v (side true z)
    rw [e];exact n _ _
  · intro y z
    change q (g y) ≠ v (side false z)
    rw [d];exact o _ _
  · intro w
    rcases t w with ⟨x,rfl⟩|⟨y,rfl⟩
    · rcases h.span x with ⟨z,rfl⟩|⟨z,rfl⟩
      · exact .inl ⟨z,rfl⟩
      exact .inr (.inr ⟨_,d z⟩)
    rcases m.span y with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact .inr (.inl ⟨z,rfl⟩)
    exact .inr (.inr ⟨_,e z⟩)
  intro w
  obtain ⟨i,z,rfl⟩ := belt_onto w
  cases i
  · rw [outlet_left]
    exact (d _).trans ((congrArg p (h.end_eq _)).trans (l z))
  rw [outlet_right]
  exact (e _).trans ((congrArg q (m.end_eq _)).trans (r z))

omit [T2Space W] in
theorem Tree.sum {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B}
    (c : Tree C.port) (d : Tree D.port) : Tree (outer C D) := by
  obtain ⟨F⟩ := c.covered.collar
  obtain ⟨G⟩ := d.covered.collar
  obtain ⟨_,_,_,j⟩ := insert F G (ports (attachments C D)) (attachments C D).sides
    (fun z => (outer_left C D z).symm) (fun z => (outer_right C D z).symm)
  exact .pants j c d

end Jones.Arborescent.Pillow.Geometry.Graph
