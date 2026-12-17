import ArborescentTopology.CutCurve

/-!
# Two incident regions along every arc between crossings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

variable {V J L : Set Boundary}

variable {α : Type} {a b c d t : ℝ} {z : Angle}

variable (C : Curve α)

variable [Fintype α]

theorem Curve.regions :
    (rooms (Set.range C.run)).Finite ∧ (rooms (Set.range C.run)).ncard = Fintype.card α + 2 := by
  obtain ⟨T,h⟩ := free_circle (Homeomorph.refl _) C.cont C.left C.right C.disjoint C.cross C.pairs
  have := T.faces.1
  obtain ⟨u,v⟩ := rooms_count T.closed
  exact ⟨u,by rw [v,T.count (T.full h),Fintype.card_option]⟩

theorem Ties.room_count (T : Ties A α) (h : T.Free) (a : q ∉ A) :
    (rooms A).ncard = Fintype.card α + 1 := by
  obtain ⟨v,u⟩ := T.faces
  rw [(rooms_count T.closed).2]
  cases isEmpty_or_nonempty α with
  | inr i => exact T.count (T.full h)
  | inl i =>
    have : Nonempty (Faces A) := ⟨ConnectedComponents.mk ⟨q,a⟩⟩
    have := Nat.card_pos (α := Faces A)
    rw [Fintype.card_eq_zero] at u ⊢
    omega

def Curve.sides (a b) := incident (Set.range C.run) (C.arc a b)

theorem Curve.two (h : a < b) (k : b < a+2) (m : C.Free a b) :
    (C.sides a b).ncard = 2 := by
  obtain ⟨T,v⟩ := C.cut h k m
  have d := C.arc_conn h
  obtain ⟨x,l⟩ := d.nonempty
  have z : x ∉ Set.range C.run \ C.arc a b := fun y => y.2 l
  exact incident_count C.regions.1 T.closed rfl (Set.image_subset_range _ _) d
    (by rw [C.regions.2,T.room_count v z])

theorem Curve.sides_same (k : b < a+2) (m : C.Free a b)
    (u : a ≤ c) (w : c < d) (v : d ≤ b) : C.sides c d = C.sides a b := by
  have t : gap c d ⊆ gap a b := Set.image_mono (Set.Ioo_subset_Ioo u v)
  exact pair_same C.regions.1 (Set.image_mono t)
    (C.two w (by linarith) (fun _ z => m _ (t z))) (C.two (by linarith) k m)

theorem Curve.incident (k : b < a+2) (m : C.Free a b)
    (u : a < t) (v : t < b) (h : U ∈ C.sides a b) :
    C.run (phase t) ∈ frontier U := by
  by_contra z
  have c := C.cont.comp phase_quotient.continuous
  have d : (C.run ∘ phase) ⁻¹' (frontier U)ᶜ ∈ 𝓝 t := c.continuousAt (isClosed_frontier.isOpen_compl.mem_nhds z)
  have f := inter_mem d (Ioo_mem_nhds u v)
  obtain ⟨l,r,⟨j,i⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp f
  obtain ⟨x,xl,lx⟩ := exists_between j
  obtain ⟨y,ty,yr⟩ := exists_between i
  have p := C.sides_same k m (s ⟨xl,lx.trans i⟩).2.1.le (lx.trans ty) (s ⟨j.trans ty,yr⟩).2.2.le
  rw [← p] at h
  obtain ⟨_,w,e,z',⟨q,⟨a,b⟩,rfl⟩,rfl⟩ := h
  exact (s ⟨xl.trans a,b.trans yr⟩).1 e

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
