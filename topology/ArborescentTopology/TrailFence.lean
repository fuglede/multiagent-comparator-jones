import ArborescentTopology.TrailSides

/-!
# Restrict the region to a half-plane near a free endpoint
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

open Bend Flatten

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {o : Fin n → Bool}

theorem on_fiber {P : Angle → Prop} (c : Continuous F)
    (j : ∀ z, front F z = trace F t → z = phase t)
    (k : ∀ᶠ z in 𝓝 (phase t), P z) :
    ∀ᶠ y in 𝓝 (trace F t), ∀ z, front F z = y → P z := by
  let S := interior {z | P z}
  have u : trace F t ∉ front F '' Sᶜ := by
    rintro ⟨z,l,q⟩
    exact l ((j z q).symm ▸ (show phase t ∈ S from mem_interior_iff_mem_nhds.mpr k))
  have g : IsClosed (front F '' Sᶜ) :=
    (front_cont c).isClosedMap _ isOpen_interior.isClosed_compl
  filter_upwards [g.isOpen_compl.mem_nhds u] with y h z p
  apply interior_subset (s:={z | P z})
  exact by_contradiction fun v => h ⟨z,v,p⟩

theorem Edge.fence (p : Edge F m o a b v w) (k : t ∈ Icc a b) (e : trace F t ≠ y)
    (l : ∀ᶠ z in 𝓝 (phase t), z ∈ sector a b ↔ 0 < dot x (front F z - trace F t)) :
    ∃ V, IsOpen V ∧ y ∈ V ∧ trace F '' Ioo a b ⊆ V ∧
        Gate (room F a b ∩ V) (trace F t) x := by
  let S := {z | 0 < dot x (z-trace F t)}
  have c : IsOpen S := isOpen_lt continuous_const (by unfold dot;fun_prop)
  have f := on_fiber p.marked.cont (fun z => p.unique k) l
  obtain ⟨T,g,b,h⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (isOpen_compl_singleton.mem_nhds e) f)
  refine ⟨Tᶜ ∪ S,b.isOpen_compl.union c,Or.inl (fun u => (h u).1 rfl),?_,?_⟩
  · rintro _ ⟨r,q,rfl⟩
    by_cases v : trace F r ∈ T
    · exact .inr (((h v).2 (phase r) rfl).mp ⟨_,q,rfl⟩)
    exact .inl v
  filter_upwards [g] with u m
  constructor
  · intro j
    exact j.2.resolve_left (not_not.mpr m)
  intro j
  refine ⟨?_,.inr j⟩
  rintro ⟨z,d,rfl⟩
  exact d (((h m).2 z rfl).mpr j)

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
