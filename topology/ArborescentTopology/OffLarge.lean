import ArborescentTopology.OffReduction

/-!
# A spanning condition preserved by homeomorphism of pairs
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Holonomy Graph
open Periods (pull Cochain nearby)

namespace Coloring

variable {X Y Z W G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [Group G]
variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

variable {φ : Motion T →* G} {H : Subgroup G} {A : Set X}
    {c : Cochain X (Motion T)} {f : X → G} {K : Set RoundThree}

theorem change_base {v w : G} {a : Motion T} (h : w⁻¹ * (φ a * v) ∈ H) :
    Large (base φ H v) ↔ Large (base φ H w) := by
  refine ⟨fun t => t.conjugate a (move_base h),fun t => t.conjugate a⁻¹ (move_base ?_)⟩
  simpa only [map_inv,mul_inv_rev,inv_inv,mul_assoc] using H.inv_mem h

theorem Reduce.large (h : Reduce A c φ H f) (k : IsPreconnected Aᶜ)
    {x y : X} (u : x ∉ A) (v : y ∉ A) (b : Large (base φ H (f x))) :
    Large (base φ H (f y)) := by
  refine (k.induction₂ (fun p q => Large (base φ H (f p)) ↔ Large (base φ H (f q)))
    ?_ (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (x := x) (y := y) u v).mp b
  intro p t
  exact ((h p t).filter_mono nhdsWithin_le_nhds).mono fun _ m => change_base m

def Spanning (A : Set X) (c : Cochain X (Motion T)) :=
  ∀ {G : Type} [Group G] (φ : Motion T →* G) (H : Subgroup G) (f : X → G),
    Reduce A c φ H f → ∀ x ∉ A, Large (base φ H (f x))

def Rich (K : Set RoundThree) (T : E ≃ₗ[ℚ] E) :=
  Kᶜ.Nonempty ∧ ∃ c : Cochain RoundThree (Motion T), Away K c ∧ Spanning K c

theorem Rich.represents (a : Rich K T) : Vertical.Represents K T := by
  obtain ⟨⟨x,h⟩,d,v,j⟩ := a
  refine ⟨d,v,?_⟩
  rintro H ⟨f,t⟩
  have b := j (MonoidHom.id _) H f t x h
  have k : Large H := b.conjugate (f x)⁻¹ (by
    intro w k
    rw [inv_inv,mul_assoc]
    exact base_mem.mp k)
  exact k.1

theorem Rich.transport (a : Rich K T) (e : RoundThree ≃ₜ RoundThree) :
    Rich (e '' K) T := by
  obtain ⟨⟨x,b⟩,c,u,t⟩ := a
  have v (z) (w : z ∉ K) : e z ∉ e '' K := by
    rintro ⟨y,d,l⟩
    exact w (e.injective l ▸ d)
  have w (z) (j : z ∉ e '' K) : e.symm z ∉ K :=
    fun m => j ⟨_,m,e.apply_symm_apply _⟩
  refine ⟨⟨e x,v x b⟩,pull c e.symm,u.restrict e.symm.continuous w,?_⟩
  intro G _ φ H f q z l
  have y := q.restrict e.continuous v
  have r : pull (pull c e.symm) e = c := by funext i j; simp [pull]
  rw [r] at y
  simpa only [Function.comp_apply,Homeomorph.apply_symm_apply] using t φ H _ y _ (w z l)

theorem Rich.ambient {L : Set RoundThree} (a : Rich K T) (h : Ambient K L) : Rich L T := by
  obtain ⟨H,_,rfl⟩ := h
  exact a.transport _

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
