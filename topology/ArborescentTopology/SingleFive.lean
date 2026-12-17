import ArborescentTopology.FiveFactor

/-!
# Detecting every spherical component, even in forests containing infinite groups
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Reduced Redraw Assembly Jones.Arborescent.Tree

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W} {A B : Set Ball}
    {x y z : Expr} {C : Set Ball}
    {ρ : Marks} {s : Jones.Arborescent.Tree.Presentation} {p : Picture s}

theorem single_signed (t : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (m : Ambient K (Three.round '' numerator A B)) (i : components s = 1) (u : Parts235 s) :
    Extremal.Factor K := by
  induction t generalizing A B with
  | root r _ ih =>
    obtain ⟨D,E,v,k,w⟩ := root_motion r a b
    exact ih v k (m.trans (w.transport Three.round)) i u
  | wind l v f _ ih =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    obtain ⟨G,g,w⟩ := wind_motion x y z l v f
    exact ih g y (m.trans ((k.trans w).transport Three.round)) i u
  | @split _ _ _ _ s t p q l v h k ih jh =>
    obtain ⟨D,E,F,x,y,z,w⟩ := expose_sum a b
    rw [vertical_leaf z l v] at w
    have H := m.trans (w.transport Three.round)
    rw [components] at i
    by_cases f : components s = 0
    · have a := (no_components h x infinity).mp f
      exact jh y infinity (H.trans
        ((Screen.erase_left E (placed_collared x) a).transport Three.round)) (by omega) u.2
    have b := (no_components k y infinity).mp (by omega)
    exact ih x infinity (H.trans
      ((Screen.erase_right D (placed_collared y) b).transport Three.round)) (by omega) u.1
  | base => cases i
  | triple h j k e f g =>
    obtain ⟨D,E,F,x,y,z,w⟩ := expose_sum a b
    obtain ⟨i,t,v⟩ := signed_triple x y z h j k e f g u
    exact ⟨i,t,m.trans ((w.trans v).transport Three.round)⟩
  | edge => exact False.elim u

variable {G : Type} [Group G]

theorem Realized.five_iff (a : Realized G s) (i : components s = 1) :
    Nonempty (G ≃* Five.Group5) ↔ Parts235 s := by
  constructor
  · rintro ⟨e⟩
    exact a.restricted.mp ((finite_restrictions _).sub e.toMonoidHom e.injective)
  intro k
  obtain ⟨W,_,_,_,K,r,τ,w,ρ,p,x,y,A,B,d,j,f,g,m,t,⟨e⟩⟩ := a
  obtain ⟨H⟩ := factor_surgery d j (single_signed t f g m i k)
  obtain ⟨l⟩ := (surgery_group H w).1
  exact ⟨e.trans l⟩

theorem Realized.finite_iff (a : Realized G s) (i : components s = 1) :
    Finite G ↔ Parts235 s := by
  refine ⟨fun h => a.restricted.mp (finite_restrictions _),fun h => ?_⟩
  obtain ⟨e⟩ := (a.five_iff i).mpr h
  exact Finite.of_injective _ e.injective

theorem ComponentGroups.five_iff (a : ComponentGroups G s) : HasFive G ↔ 0 < sphericalCount s := by
  obtain ⟨D,c⟩ := a
  rw [HasFive.listed D,spherical_pos]
  exact ⟨fun ⟨i,k⟩ => ⟨i,((c i).five_iff (one_component s i)).mp k⟩,
    fun ⟨i,h⟩ => ⟨i,((c i).five_iff (one_component s i)).mpr h⟩⟩

end Jones.Arborescent.Pillow.Geometry.Direct
