import ArborescentTopology.OffReference

/-!
# Adding dimensions of spanning representations along a ball sum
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
open Comparison
attribute [local irreducible] Ball.pt hem

variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

variable {R : Type} [AddCommGroup R] [Module ℚ R] {U : R ≃ₗ[ℚ] R}

variable {A B : Set Ball} {k : Cochain Boundary ℤ}

open Direct (AdmissibleCover BallSum)
open Diagram (IsCircle)
variable {K L M : Set RoundThree} {n m : ℤ}

def Dimension (K : Set RoundThree) (n : ℤ) :=
  ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (_ : FiniteDimensional ℚ E)
    (T : E ≃ₗ[ℚ] E), (Module.finrank ℚ E : ℤ) = n ∧ NoFixed T ∧ Rich K T

theorem Dimension.transport (h : Dimension K n) (e : RoundThree ≃ₜ RoundThree) :
    Dimension (e '' K) n := by
  obtain ⟨E,_,_,_,T,b,t,u⟩ := h
  exact ⟨E,inferInstance,inferInstance,inferInstance,T,b,t,u.transport e⟩

theorem Dimension.join (a : StandardNear A poles) (b : StandardNear B poles)
    (v : IsCircle (Direct.halves A B)) (i : IsCircle (Direct.halves A rays))
    (j : IsCircle (Direct.halves B rays))
    (u : AdmissibleCover (Direct.halves A B)) (p : AdmissibleCover (Direct.halves A rays))
    (q : AdmissibleCover (Direct.halves B rays))
    (l : Dimension (Direct.halves A rays) n) (r : Dimension (Direct.halves B rays) m) :
    Dimension (Direct.halves A B) (n+m) := by
  obtain ⟨E,_,_,_,T,x,h,w⟩ := l
  obtain ⟨R,_,_,_,U,y,d,z⟩ := r
  obtain ⟨T',⟨P⟩⟩ := based a w h p i.connected.isPreconnected
  obtain ⟨U',⟨Q⟩⟩ := based b z d q j.connected.isPreconnected
  have t := Direct.half_closed a b v
  have f : IsClosed A := by
    have := t.1.preimage (hemi_embed false).continuous
    rwa [Set.preimage_image_eq _ (hemi_embed false).injective] at this
  have g : IsClosed B := by
    have := t.2.preimage (hemi_embed true).continuous
    rwa [Set.preimage_image_eq _ (hemi_embed true).injective] at this
  obtain ⟨P'⟩ := P.opened P a f
  obtain ⟨Q'⟩ := P.opened Q b g
  refine ⟨E × R,inferInstance,inferInstance,inferInstance,T'.prodCongr U',?_,P.free.pair Q.free,
    P'.combine Q' (complement_connected u)⟩
  rw [Module.finrank_prod,Nat.cast_add,x,y]

theorem switch_chart (h : AdmissibleCover K) (j : IsCircle K)
    (e : RoundThree ≃ₜ RoundThree) : AdmissibleCover (e '' K) := by
  obtain ⟨_,_,_,_,_,_,t,v,_⟩ := h
  exact admissible (t.transport e) v (j.image e).connected.nonempty

theorem Dimension.add (s : BallSum K L M) (l : Dimension L n) (r : Dimension M m)
    (h : AdmissibleCover L) (t : AdmissibleCover M) : Dimension K (n+m) := by
  obtain ⟨_,j,k⟩ := s.geometric
  have v := rejoin s h t
  obtain ⟨u,A,B,e,f,g,a,b,i,d,q⟩ := s
  have c := u.image e.symm
  have j' := j.image f.symm
  have k' := k.image g.symm
  have w := switch_chart v u e.symm
  have p := switch_chart h j f.symm
  have z := switch_chart t k g.symm
  have l' := l.transport f.symm
  have r' := r.transport g.symm
  rw [← i,image_inverse] at c w
  rw [← d,image_inverse] at j' p l'
  rw [← q,image_inverse] at k' z r'
  rw [← i]
  exact (Dimension.join a b c j' k' w p z l' r').transport e

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
