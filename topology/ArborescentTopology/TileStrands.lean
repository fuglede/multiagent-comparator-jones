import ArborescentTopology.BasicLabels

/-!
# The open half-strands of the projected crossing tile
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {α β : Type} {A B C S T : Set X} {f g : X → Bool}

open Diagram

variable {i j : Bool} {V W Z : Set Ball} {d e : Diagram}

attribute [local irreducible] Ball.pt wedge slice SumBall.embed Three.round

def pairThread (i : Bool) : Bool × I → Ball := Function.uncurry (thread i)

theorem thread_cont (i b) : Continuous (thread i b) := by
  have t : Continuous (track i b) := Continuous.subtype_mk (Patch.arc_continuous i b).fst _
  exact switch.continuous.comp (slice_continuous.comp (continuous_id.prodMk t))

theorem pair_embedding (i) : IsEmbedding (pairThread i) := by
  have c : Continuous (pairThread i) := continuous_prod_of_discrete_left.mpr (thread_cont i)
  apply IsClosedEmbedding.isEmbedding
  apply c.isClosedEmbedding
  rintro ⟨b,t⟩ ⟨a,u⟩ e
  change thread i b t = thread i a u at e
  obtain rfl := thread_time (i := i) (b := b) (c := a) (s := t) (t := u) (congrArg xy e)
  have w := (slice_eq.mp (switch.injective e)).1
  have r := congrArg (Patch.rotate (-Disk.side i (t:ℝ))) w
  simp only [Patch.track,Patch.rotate_add,neg_add_cancel,Patch.rotate_zero] at r
  have z := congrArg (disk false) r
  rw [disk_mark,disk_mark] at z
  exact Prod.ext (congrArg Prod.snd (mark_injective z)) rfl

theorem thread_end (i b d) : thread i b (bit d) = terminal b d := by
  cases d
  · change switch (slice (bit false) (track i b 0)) = _
    rw [track_start,slice_end false,disk_mark,switch_fixed]
    simp [terminal,corner]
  change switch (slice (bit true) (track i b 1)) = _
  rw [track_end,slice_end true,disk_mark,switch_fixed]
  simp [terminal,corner]

def overTile (i : Bool) := switch '' crossing i

def singles (i : Bool) : Strands Unit (overTile i) where
  run _ := thread i
  continuous _ := thread_cont i
  injective _ b := fun t u e =>
    congrArg Prod.snd ((pair_embedding i).injective (a₁ := (b,t)) (a₂ := (b,u)) e)
  lands _ b t := ⟨_,⟨b,t,rfl⟩,rfl⟩
  hits _ b t _ c e := by
    have d : (b,t) = (c,half) := (pair_embedding i).injective e
    exact ⟨congrArg Prod.snd d,Subsingleton.elim _ _,congrArg Prod.fst d⟩

theorem singles_cross (i) : (singles i).crosses xy :=
  fun _ => (thread_equal i _ _).mpr ⟨rfl,rfl⟩

theorem singles_end (i) : range corner ⊆ (singles i).cut := by
  rintro _ ⟨z,rfl⟩
  obtain ⟨b,d,h⟩ := terminal_range z
  rw [← h,← thread_end i]
  exact (singles i).tip () b d

def punched := {p : Bool × I | p.2 ≠ half}

theorem cut_tile (i) : (singles i).cut = pairThread i '' punched := by
  ext x
  constructor
  · rintro ⟨⟨_,⟨b,t,rfl⟩,rfl⟩,k⟩
    exact ⟨(b,t),fun h => k () b (congrArg (thread i b) h),rfl⟩
  rintro ⟨⟨b,t⟩,a,rfl⟩
  exact (singles i).on_cut a () b

theorem mates_iff (i s) (f : Ball → Bool) : (singles i).mates s f ↔ tests (s ()) f := by
  simp only [Strands.mates,singles,thread_end,tests]
  exact ⟨fun a => a (),fun a _ => a⟩

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
