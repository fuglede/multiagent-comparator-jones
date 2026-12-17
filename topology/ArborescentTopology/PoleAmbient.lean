import ArborescentTopology.PoleComplement

/-!
# Transport in the three-sphere with the two source circles parametrized
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

open Brown

variable {x y p : RoundThree} {D : Plan α}

variable {L : Source → Space} {E : Plan β}

/-- An ambient isotopy matching the specified parametrizations at the two ends. -/
def Carries (G L : Source → Space) :=
  ∃ H : Isotopy RoundThree, (∀ x, H.atTime 0 x = x) ∧
    ∀ z, H.atTime 1 (Brown.embedPt (G z)) = Brown.embedPt (L z)

theorem Carries.in_space (t : Carries G L) (p : Drawn G D) :
    ∃ F : I → Source → Space, Embedded F ∧ F 0 = G ∧ F 1 = L := by
  obtain ⟨H,i,j⟩ := t
  let A := Brown.embedPt ∘ G
  let B := track H A
  have g : Embedded B :=
    track_embedded (north_chart.comp p.cont) (north_chart_inj.comp p.injective)
  have f : (H.atTime 1).symm Brown.north ∈ freeSpace G := by
    rintro ⟨z,e⟩
    exact Brown.embed_ne (L z) ((j z).symm.trans ((H.atTime 1).eq_symm_apply.mp e))
  have a := p.free f
  let u := fun t => H.atTime t (a.somePath t)
  have c : Continuous u := H.forward.comp (continuous_id.prodMk a.somePath.continuous)
  have d (t) : u t ∉ range (B t) := by
    rintro ⟨z,e⟩
    exact a.somePath_mem t ⟨z,(H.atTime t).injective e⟩
  have l : u 0 = Brown.north := (i _).trans a.somePath.source
  have m : u 1 = Brown.north := by
    unfold u
    rw [a.somePath.target,Homeomorph.apply_symm_apply]
  exact ⟨_,g.project c d,projected_at l (funext fun z => i (A z)),projected_at m (funext j)⟩

variable [Fintype α] [Fintype β]

theorem Carries.joined (t : Carries G L) (p : Drawn G D) (q : Drawn L E) :
    Joined D.pair E.pair := by
  obtain ⟨_,g,rfl,rfl⟩ := t.in_space p
  exact g.drawn p q

theorem Carries.invariant (t : Carries G L) (p : Drawn G D) (q : Drawn L E)
    {x : ℝ} (a : x ≠ 0) : (D.networkAt univ).value x * E.pair.denom x =
      (E.networkAt univ).value x * D.pair.denom x := by
  obtain ⟨_,g,rfl,rfl⟩ := t.in_space p
  exact g.invariant p q a

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
