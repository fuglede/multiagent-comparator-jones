import ArborescentTopology.CyclicWinding

/-!
# Unrolling the annulus and solid torus in an integral cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Patch

variable {X : Type} [TopologicalSpace X] {c : Cochain (X × Angle) ℤ} {n : ℤ}

structure Winding (c : Cochain (X × Angle) ℤ) (n : ℤ) where
  height : X × ℝ → ℤ
  primitive : Potential (pull c (unroll X)) height
  turns : ∀ x t (k : ℤ), height (x,t+2*k) = height (x,t) + k*n

theorem winding {a : ℤ} (e : Circ c a) : Nonempty (Winding c a) := by
  obtain ⟨f,t,r⟩ := e
  exact ⟨f,t,by simpa using r⟩

namespace Winding
variable (w : Winding c n)

def lane (m : ℤ) (z : X × ℝ) : Sheet c := ⟨unroll X z,w.height z + m⟩

theorem continuous_lane (m : ℤ) : Continuous (w.lane m) :=
  Sheet.continuous (IsOpenQuotientMap.id.prodMap phase_quotient).continuous
    (w.primitive.translate m)

theorem open_lane (m : ℤ) : IsOpenMap (w.lane m) := by
  rintro U o _ ⟨z,j,rfl⟩
  have t : IsOpenMap (unroll X) := (IsOpenQuotientMap.id.prodMap phase_quotient).isOpenMap
  have k := t.image_mem_nhds (inter_mem (o.mem_nhds j) (w.primitive z))
  filter_upwards [k] with _ a
  obtain ⟨u,⟨b,e⟩,rfl⟩ := a
  refine ⟨u,b,?_⟩
  change c (unroll X z) (unroll X u) = w.height u - w.height z at e
  simp only [lane,Sheet.follow,e]
  congr 1
  omega

theorem lane_eq (m l : ℤ) (x y : X) (s t : ℝ) :
    w.lane m (x,s) = w.lane l (y,t) ↔
      x = y ∧ ∃ k : ℤ, s = t + 2*k ∧ l = m + n*k := by
  constructor
  · intro e
    obtain ⟨a,b⟩ := Sheet.mk.inj e
    obtain ⟨rfl,j⟩ : x = y ∧ phase s = phase t := Prod.mk.inj a
    obtain ⟨k,rfl⟩ := phase_iff.mp j
    rw [w.turns,mul_comm k n] at b
    exact ⟨rfl,k,rfl,by omega⟩
  rintro ⟨rfl,k,rfl,rfl⟩
  have j : phase (t + 2*k) = phase t := phase_iff.mpr ⟨k,rfl⟩
  simp [lane,unroll,j,w.turns,mul_comm k n,add_assoc,add_comm]

theorem lane_embedding (h : n ≠ 0) (m : ℤ) : IsOpenEmbedding (w.lane m) := by
  refine .of_continuous_injective_isOpenMap (w.continuous_lane m) ?_ (w.open_lane m)
  rintro ⟨x,s⟩ ⟨y,t⟩ e
  obtain ⟨rfl,k,rfl,a⟩ := (w.lane_eq ..).mp e
  obtain rfl : k = 0 := (mul_eq_zero.mp (show n*k = 0 by omega)).resolve_left h
  simp

theorem onto (p : Sheet c) : ∃ m z, w.lane m z = p := by
  obtain ⟨⟨x,a⟩,b⟩ := p
  obtain ⟨t,rfl⟩ := phase_quotient.surjective a
  exact ⟨b-w.height (x,t),(x,t),by simp [lane,unroll]⟩

theorem same_lane (m l : ℤ) (z u : X × ℝ) (e : w.lane m z = w.lane l u) :
    (m : ZMod n.natAbs) = l := by
  obtain ⟨_,k,_,a⟩ := (w.lane_eq m l z.1 u.1 z.2 u.2).mp e
  rw [eq_comm,← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natAbs_dvd]
  exact ⟨k,by omega⟩

theorem cover_lane (m l : ℤ) (e : (l : ZMod n.natAbs) = m) (z : X × ℝ) :
    ∃ u, w.lane m u = w.lane l z := by
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natAbs_dvd] at e
  obtain ⟨k,t⟩ := e
  exact ⟨_,(w.lane_eq m l z.1 z.1 _ z.2).mpr ⟨rfl,k,rfl,by omega⟩⟩

end Winding

end Jones.Arborescent.Pillow.Geometry.Alexander
