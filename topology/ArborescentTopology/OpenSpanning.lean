import ArborescentTopology.CapReduce

/-!
# Removing a diameter cap preserves the spanning property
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
open Direct (halves polarBlock polar_axis polar_skin)
attribute [local instance] radius_connected
attribute [local irreducible] Ball.pt hem polarBlock


variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

open Periods (PotentialAt)
variable {a : Cochain Ball (Motion T)} {F : Lift → Motion T} {g : Motion T}
    {A : Set Ball} {d : Cochain RoundThree (Motion T)}

theorem at_ends (j : StandardNear A poles) (p) : pt 1 p ∈ A ↔ p ∈ poles := by
  obtain ⟨_,i,u⟩ := j
  exact u _ i p

theorem combine_frames {f k : Ball → G} (t : ∀ p, k (pt 1 p) = f (pt 1 p)) :
    ∃ b : RoundThree → G, b ∘ hemi false = f ∧ b ∘ hemi true = k := by
  let b := Function.extend (hemi false) f (Function.extend (hemi true) k (fun _ => 1))
  have v (x) : b (hemi false x) = f x := (hemi_embed false).injective.extend_apply _ _ _
  refine ⟨b,funext v,funext fun x => ?_⟩
  change b (hemi true x) = _
  by_cases a : ∃ y, hemi false y = hemi true x
  · obtain ⟨y,h⟩ := a
    obtain ⟨z,rfl,rfl⟩ := (split_joint.meet _ _).mp h
    rw [← h,v,t]
  unfold b
  rw [Function.extend_apply' _ _ _ a,(hemi_embed _).injective.extend_apply]

theorem Spanning.uncap (s : Spanning (Direct.halves A rays) d)
    (t : Away (Direct.halves A rays) d) (j : StandardNear A poles) :
    Spanning A (pull d (hemi false)) := by
  intro G _ φ H f u x m
  have v : Away rays (pull d (hemi true)) :=
    t.restrict (hemi_embed true).continuous fun _ k => mt (right_piece j radial_edge _).mp k
  obtain ⟨_,_,w⟩ := wound v
  have p := u.restrict edge_embedding.continuous (B := poles) fun z b => mt (at_ends j z).mp b
  change Reduce poles (pull d (hemi false ∘ pt 1)) φ H (f ∘ pt 1) at p
  rw [show hemi false ∘ pt 1 = hemi true ∘ pt 1 from funext hemi_wall] at p
  obtain ⟨k,b,o⟩ := w.extend p
  obtain ⟨e,l,r⟩ := combine_frames o
  have q : Reduce (Direct.halves A rays) d φ H e := by
    intro z g
    apply across split_joint split_spans
    · rintro y rfl
      have n := u y (mt (left_piece j radial_edge y).mpr g)
      rw [← l] at n
      exact n
    rintro y rfl
    have n := b y (mt (right_piece j radial_edge y).mpr g)
    rw [← r] at n
    exact n
  rw [← l]
  exact s φ H e q _ (mt (left_piece j radial_edge x).mp m)

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
