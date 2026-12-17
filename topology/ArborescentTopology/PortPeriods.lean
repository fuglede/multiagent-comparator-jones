import ArborescentTopology.CutSides

/-!
# Boundary restriction of additive periods on each side of a torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Periods

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {i : Torus → X} {j : Torus → Y} {k : Torus → W}
variable {p : X → W} {q : Y → W} {G : Type} [AddCommGroup G]

/-- Every period class is determined by its restriction to the port. -/
def Detects (i : Torus → X) :=
  ∀ {G : Type} [AddCommGroup G] {c : Cochain X G}, Closed c → Exact (pull c i) → Exact c

theorem Detects.change {f : Torus → Torus} (h : Detects (i ∘ f))
    (a : Continuous f) : Detects i := fun t u => h t (u.pullback a)

theorem Detects.transport (h : Detects j) (e : X ≃ₜ Y) (a : ∀ t, e (i t) = j t) :
    Detects i := by
  intro G _ c u t
  have b : e.symm ∘ j = i := funext fun z => e.symm_apply_eq.mpr (a z).symm
  have k : Exact (pull (pull c e.symm) j) := by
    change Exact (pull c (e.symm ∘ j))
    rwa [b]
  have v := (h (u.pullback e.symm.continuous) k).pullback e.continuous
  change Exact (pull c (e.symm ∘ e)) at v
  rw [show e.symm ∘ e = id from funext e.symm_apply_apply] at v
  exact v

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [T2Space W]

theorem Joint.extend_left (d : Joint i j p q) (s : Spans p q)
    (a : IsEmbedding i) (b : IsEmbedding j) {c : Cochain X G}
    (h : Closed c) (u : Exact (pull c i)) :
    ∃ v : Cochain W G, Closed v ∧ Exact (pull v p - c) ∧ Exact (pull v q) := by
  let P : Ports Torus X Y := ⟨i,j,a,b⟩
  have z : Exact (pull c P.l - pull (0 : Cochain Y G) P.r) :=
    u.sub zero_exact
  obtain ⟨g,t,l,r⟩ := sew P h zero_exact.closed z
  obtain ⟨e,m,n⟩ := (ports P).equivalence d P.sides s
  have l' : e.symm ∘ p = P.left := funext fun x => e.symm_apply_eq.mpr (m x).symm
  have r' : e.symm ∘ q = P.right := funext fun y => e.symm_apply_eq.mpr (n y).symm
  refine ⟨_,t.pullback e.symm.continuous,?_,?_⟩
  · change Exact (pull g (e.symm ∘ p) - c)
    rwa [l']
  change Exact (pull g (e.symm ∘ q))
  rw [r']
  rwa [sub_zero] at r

theorem Joint.detects (d : Joint i j p q) (s : Spans p q)
    (a : IsEmbedding i) (b : IsEmbedding j) (h : Vanishing W) : Detects i := by
  intro G _ c t u
  obtain ⟨_,z,l,_⟩ := d.extend_left s a b t u
  simpa using ((h z).pullback d.left.continuous).sub l

theorem Joint.inherit (d : Joint i j p q) (s : Spans p q)
    (a : IsEmbedding i) (b : IsEmbedding j) (h : Detects k)
    {r : Torus → Y} (u : Continuous r) (z : ∀ t, q (r t) = k t) : Detects i := by
  intro G _ c t w
  obtain ⟨v,m,l,n⟩ := d.extend_left s a b t w
  have e : Exact (pull v k) := by
    rw [← show q ∘ r = k from funext z]
    exact n.pullback u
  simpa using ((h m e).pullback d.left.continuous).sub l

end Jones.Arborescent.Pillow.Geometry.Graph
