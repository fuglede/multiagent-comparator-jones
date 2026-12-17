import ArborescentTopology.FlattenFormula

/-!
# A curve with only finitely many multiple points cannot fill a planar chart
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Flatten

variable {K L : Set RoundThree} {n : ℕ} {a b d : ℝ} {x y : Four} {u : Space}

open Winding Sense

theorem scalar_antipodal {g : Angle → ℝ} (t : Continuous g) :
    ∃ z, g z = g (z+phase 1) := by
  let k := phase 1
  have v : Continuous (fun z => g (z+k)) := t.comp (continuous_id.add continuous_const)
  have e : k + phase 1 = 0 := by simpa [k] using half_twice 0
  rcases le_total (g 0) (g k) with l|l
  · exact intermediate_value_univ₂ (a:=0) (b:=k) t v
      (by simpa only [zero_add]) (by simpa only [e])
  exact intermediate_value_univ₂ (a:=k) (b:=0) t v
    (by simpa only [e]) (by simpa only [zero_add])

theorem section_cont {F : I → Space} {G : Plane → Space} {v : Plane → I}
    (c : Continuous F) (d : Continuous G) (s : ∀ p, F (v p) = G p) {p : Plane}
    (j : ∀ t, F t = G p → t = v p) : ContinuousAt v p := by
  intro U k
  obtain ⟨V,l,a,b⟩ := mem_nhds_iff.mp k
  have h : G p ∈ (F '' Vᶜ)ᶜ := by
    rintro ⟨t,m,g⟩
    exact m ((j _ g).symm ▸ b)
  change ∀ᶠ x in 𝓝 p, v x ∈ U
  filter_upwards [(d.tendsto p) ((c.isClosedMap _ a.isClosed_compl).isOpen_compl.mem_nhds h)]
    with x e
  exact l (by by_contra q; exact e ⟨v x,q,s x⟩)

theorem missing {F : I → Space} {G : Plane → Space} {S : Set Space}
    (c : Continuous F) (d : Continuous G) (i : Function.Injective G)
    (b : S.Finite) (j : ∀ t u, F t = F u → t = u ∨ F t ∈ S) :
    ∃ p, G p ∉ range F := by
  by_contra! h
  choose v s using h
  have m := b.preimage i.injOn
  obtain ⟨x,_,a⟩ := infinite_univ.exists_notMem_finite m
  have l : ContinuousOn v (G ⁻¹' S)ᶜ := by
    apply continuousOn_of_forall_continuousAt
    intro p k
    apply section_cont c d s
    intro t g
    exact (j _ _ (g.trans (s p).symm)).resolve_right (by rw [g];exact k)
  obtain ⟨r,k,u⟩ := small_circle (m.isClosed.isOpen_compl.mem_nhds a)
  have w : Continuous (around x r) := by unfold around;have := vector_cont;fun_prop
  obtain ⟨z,e⟩ := scalar_antipodal (l.comp_continuous w u.rim).subtype_val
  have f := i ((s _).symm.trans ((congrArg F (Subtype.ext e)).trans (s _)))
  exact around_ne k 1 z (x:=x) (by simpa [around,vector_half] using f)

end Flatten

end Jones.Arborescent.Pillow.Geometry.Screen
