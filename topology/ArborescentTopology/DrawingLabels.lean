import ArborescentTopology.AssembleLabels

/-!
# Projecting a crossing ball with weights and all its smoothing labels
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

/-- A projected tangle with named crossings and all the resolutions
compared with the corresponding cut-strand labels. -/
structure Drawing (d : Diagram) (α : Type) [Fintype α] where
  shape : Set Ball
  relative : Relative d.realize shape
  regular : Regular shape d.count
  paths : Strands α shape
  crosses : paths.crosses xy
  edges : Keeps shape paths.cut
  size : Nat.card α = d.count
  shade : α → Bool
  assignment : d.State ≃ (α → Bool)
  power : ∀ s, d.power s = ∑ i, weight (shade i) (assignment s i)
  resolves : ∀ s, ∃ R P, Relative (d.resolve s).realize R ∧
    Agreement paths (assignment s) R P

theorem compact_image (a : Relative d.realize V) : IsCompact V := by
  obtain ⟨H,_,_,rfl⟩ := a
  exact d.compact_realization.image (H.atTime 1).continuous

theorem Drawing.compact [Fintype α] (B : Drawing d α) : IsCompact B.shape :=
  compact_image B.relative

theorem keeps_ports (a : Relative d.realize V) : Keeps V (range corner) := by
  obtain ⟨H,_,h,rfl⟩ := a
  intro x r w
  obtain ⟨p,rfl⟩ := (mem_edge _).mp w
  obtain ⟨y,k,e⟩ := r
  have t := (H.atTime 1).injective (e.trans (h 1 p).symm)
  obtain ⟨z,rfl⟩ := (d.boundary_endpoints p).mp (t ▸ k)
  exact ⟨z,rfl⟩

def tile (i : Bool) : Drawing (.tile i) Unit where
  shape := overTile i
  relative := Relative.of_fixed _ switch_fixed rfl
  regular := tile_regular i
  paths := singles i
  crosses := singles_cross i
  edges := (keeps_ports (d := .tile i) (Relative.of_fixed _ switch_fixed rfl)).mono (singles_end i)
  size := by rw [Nat.card_eq_fintype_card,Fintype.card_unit];rfl
  shade := fun _ => !i
  assignment := (Equiv.funUnique Unit Bool).symm
  power s := by
    change (if i == (s : Bool) then (-1:ℤ) else 1) = ∑ _ : Unit, weight (!i) s
    rw [Fintype.sum_unique]
    cases i <;> cases (show Bool from s) <;> rfl
  resolves s := by
    refine ⟨Resolution.basic s,range corner,?_,tile_same i (fun _ => s),
      keeps_ports (d := .tile i) (Relative.of_fixed _ switch_fixed rfl),?_⟩
    · change Relative (if (show Bool from s) = true then Diagram.vertical else .horizontal).realize _
      cases (show Bool from s) <;> exact .refl _
    cases (show Bool from s)
    · exact keeps_ports (d := .horizontal) (.refl _)
    exact keeps_ports (d := .vertical) (.refl _)

def blank (V : Set Ball) : Strands Empty V where
  run := Empty.elim
  continuous i := i.elim
  injective i := i.elim
  lands i := i.elim
  hits i := i.elim

theorem blank_cut (V : Set Ball) : (blank V).cut = V :=
  Subset.antisymm (blank V).sub fun _ a => ⟨a,fun i => i.elim⟩

theorem blank_rule (V : Set Ball) (s) : (blank V).rule s = Rule.plain V := by
  apply Rule.ext (blank_cut _)
  intro f
  change ContinuousOn f (blank V).cut ∧ _ ↔ ContinuousOn f V
  rw [blank_cut]
  exact ⟨And.left,fun h => ⟨h,fun i => i.elim⟩⟩

theorem no_tiles (a : d = .horizontal ∨ d = .vertical) : Nonempty (Drawing d Empty) := by
  obtain ⟨V,h,j⟩ := open_projection d
  have y (s) : d.resolve s = d := by rcases a with rfl|rfl <;> rfl
  have z (s) : d.power s = 0 := by rcases a with rfl|rfl <;> rfl
  obtain ⟨u⟩ : Nonempty (d.State ≃ Unit) := by rcases a with rfl|rfl <;> exact ⟨Equiv.refl _⟩
  refine ⟨V,h,j,blank V,fun i => i.elim,?_,?_,Empty.elim,
    u.trans (Equiv.ofUnique _ _),fun s => ?_,fun s => ?_⟩
  · rw [blank_cut]
    exact fun _ t _ => t
  · rw [Nat.card_eq_fintype_card,Fintype.card_empty]
    rcases a with rfl|rfl <;> rfl
  · rw [z,Fintype.sum_empty]
  refine ⟨V,V,by rwa [y s],?_,fun _ r _ => r,fun _ r _ => r⟩
  rw [blank_rule]
  exact Rule.Same.refl _

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
