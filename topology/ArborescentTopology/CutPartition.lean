import ArborescentTopology.CutObstruction

/-!
# Distinguishing the two sides of a torus by locally constant integral values
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Periods

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
variable {q : X → W} {l r : Torus → X} {U : Set X}

theorem difference_locally_constant {c : Cochain X ℤ} {u v : X → ℤ}
    (a : Potential c u) (b : Potential c v) : Continuous (u-v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (continuousAt_const (y := (u-v) x)).congr_of_eventuallyEq
  filter_upwards [a x,b x] with y h k
  exact sub_eq_sub_iff_sub_eq_sub.mp (h.symm.trans k)

theorem Cut.partition [NormalSpace X] [T2Space X] (d : Cut q l r)
    (u : Vanishing W) : ∃ U : Set X, IsClopen U ∧ (∀ t, l t ∈ U) ∧ (∀ t, r t ∉ U) := by
  obtain ⟨f,g,a,b,e,h,k⟩ := d.turn
  obtain ⟨v,j⟩ := u ((turn_closed (1 : ℤ)).pullback b)
  have z : Potential (pull (turnCount (1:ℤ)) (g ∘ q)) (winding 1 ∘ f) := by
    rw [e]
    exact (winding_potential (1:ℤ)).pullback a
  let m := winding (1:ℤ) ∘ f - v ∘ q
  have t : Continuous m := difference_locally_constant z (j.pullback d.quotient.continuous)
  let S := m ⁻¹' {m (l 0)}
  have w : IsClopen S := (isClopen_discrete _).preimage t
  have p := (w.preimage d.left.continuous).eq_univ ⟨0,rfl⟩
  have c (x) : l x ∈ S := show x ∈ l ⁻¹' S by rw [p];trivial
  refine ⟨S,w,c,?_⟩
  intro x y
  have i : m (r x) = m (l x) := Eq.trans (show m (r x) = m (l 0) from y)
    (show m (l x) = m (l 0) from c x).symm
  have o : q (l x) = q (r x) := (d.fibers _ _).mpr (.inr (.inl ⟨x,rfl,rfl⟩))
  norm_num [m,winding,h,k,o] at i

def restrictCut (q : X → W) (U : Set X) (x : U) := q x.val

theorem Cut.flip (d : Cut q l r) : Cut q r l where
  left := d.right
  right := d.left
  separate := d.separate.symm
  quotient := d.quotient
  fibers x y := by rw [d.fibers,or_comm (a:=∃ t, x = l t ∧ y = r t)]

theorem Cut.restrict [CompactSpace X] [T2Space W] (d : Cut q l r)
    (w : IsClopen U) (b : ∀ t, r t ∉ U) : IsEmbedding (restrictCut q U) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp w.isClosed.isCompact
  have c : Continuous (restrictCut q U) := d.quotient.continuous.comp continuous_subtype_val
  apply IsClosedEmbedding.isEmbedding
  apply c.isClosedEmbedding
  intro x y e
  rcases (d.fibers x y).mp e with e|⟨t,_,k⟩|⟨t,k,_⟩
  · exact Subtype.ext e
  · exact (b t (k ▸ y.prop)).elim
  exact (b t (k ▸ x.prop)).elim

theorem Cut.pair [CompactSpace X] [T2Space W] (d : Cut q l r)
    (w : IsClopen U) (a : ∀ t, l t ∈ U) (b : ∀ t, r t ∉ U) :
    Joint (fun t => (⟨l t,a t⟩ : U)) (fun t => (⟨r t,b t⟩ : ↥(Uᶜ)))
      (restrictCut q U) (restrictCut q Uᶜ) ∧ Spans (restrictCut q U) (restrictCut q Uᶜ) := by
  refine ⟨⟨d.restrict w b,d.flip.restrict w.compl (fun t h => h (a t)),?_⟩,?_⟩
  · intro x y
    constructor
    · intro e
      rcases (d.fibers x y).mp e with k|⟨t,h,k⟩|⟨t,k,_⟩
      · exact (y.prop (k ▸ x.prop)).elim
      · exact ⟨t,Subtype.ext h,Subtype.ext k⟩
      exact (b t (k ▸ x.prop)).elim
    rintro ⟨t,rfl,rfl⟩
    exact (d.fibers _ _).mpr (.inr (.inl ⟨t,rfl,rfl⟩))
  intro y
  obtain ⟨x,rfl⟩ := d.quotient.surjective y
  by_cases k : x ∈ U
  · exact .inl ⟨⟨x,k⟩,rfl⟩
  exact .inr ⟨⟨x,k⟩,rfl⟩

end Jones.Arborescent.Pillow.Geometry.Graph
