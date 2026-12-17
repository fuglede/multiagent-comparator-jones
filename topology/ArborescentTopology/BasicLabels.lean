import ArborescentTopology.CircuitLabels

/-!
# Endpoint labelings on the two smooth resolutions of a crossing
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

def terminal (b d : Bool) := corner (d,b ^^ d)

def tests (s : Bool) (f : Ball → Bool) :=
  ∀ b d, f (terminal b d) = f (terminal (!b) (if s then d else !d))

theorem terminal_range (z : Port) : ∃ b d, terminal b d = corner z := by
  obtain ⟨d,b⟩ := z
  exact ⟨b ^^ d,d,by simp [terminal]⟩

theorem terminal_mem (b d) : terminal b d ∈ range corner := mem_range_self _

theorem basic_edge (s : Bool) : range corner ⊆ Resolution.basic s := by
  rintro _ ⟨z,rfl⟩
  cases s
  · exact (boundary_endpoints .horizontal _).mpr ⟨z,rfl⟩
  exact (boundary_endpoints .vertical _).mpr ⟨z,rfl⟩

variable {l m : Ball → Bool}

theorem tests_horizontal : tests false l ↔
    l (corner (false,false)) = l (corner (true,false)) ∧
    l (corner (false,true)) = l (corner (true,true)) := by
  constructor
  · intro h
    exact ⟨h false false,h true false⟩
  rintro ⟨u,v⟩ (_|_) (_|_)
  · exact u
  · exact v.symm
  · exact v
  exact u.symm

theorem tests_vertical : tests true l ↔
    l (corner (false,false)) = l (corner (false,true)) ∧
    l (corner (true,false)) = l (corner (true,true)) := by
  constructor
  · intro h
    exact ⟨h false false,h true true⟩
  rintro ⟨u,v⟩ (_|_) (_|_)
  · exact u
  · exact v.symm
  · exact u.symm
  exact v

theorem single_const {a b : Ball} (h : Segment V a b) (p : ContinuousOn l V)
    {x : Ball} (k : x ∈ V) : l x = l a := by
  obtain ⟨g,_,rfl⟩ := h
  exact (isConnected_range g.continuous).isPreconnected.constant p k ⟨0,g.source⟩

theorem pair_const {a b c d : Ball} (h : Paired V a b c d)
    (p : ContinuousOn l V) : l a = l b ∧ l c = l d := by
  obtain ⟨_,_,u,v,_,rfl⟩ := h
  exact ⟨(single_const u (p.mono subset_union_left) u.endpoints.2).symm,
    (single_const v (p.mono subset_union_right) v.endpoints.2).symm⟩

theorem pair_uniq {a b c d : Ball} (h : Paired V a b c d)
    (p : ContinuousOn l V) (q : ContinuousOn m V) (u : l a = m a) (v : l c = m c) :
    EqOn l m V := by
  obtain ⟨_,_,r,s,_,rfl⟩ := h
  rintro x (k|k)
  · exact (single_const r (p.mono subset_union_left) k).trans
      (u.trans (single_const r (q.mono subset_union_left) k).symm)
  exact (single_const s (p.mono subset_union_right) k).trans
    (v.trans (single_const s (q.mono subset_union_right) k).symm)

theorem pair_extend {a b c d : Ball} (h : Paired V a b c d)
    (p : l a = l b ∧ l c = l d) :
    ∃ g, ContinuousOn g V ∧ g a = l a ∧ g b = l b ∧ g c = l c ∧ g d = l d := by
  obtain ⟨X,Y,r,s,w,rfl⟩ := h
  obtain ⟨g,u,v⟩ := Rule.paste (f := fun _ => l a) (g := fun _ => l c) (A := X) (B := Y)
    (fun _ k => (disjoint_left.mp w k.1 k.2).elim)
  exact ⟨g,(continuousOn_const.congr u).union_of_isClosed (continuousOn_const.congr v)
    r.compact.isClosed s.compact.isClosed,u r.endpoints.1,(u r.endpoints.2).trans p.1,
    v s.endpoints.1,(v s.endpoints.2).trans p.2⟩

theorem basic_tests (s : Bool) (c : ContinuousOn l (Resolution.basic s)) : tests s l := by
  cases s
  · exact tests_horizontal.mpr (pair_const wired_flat c)
  exact tests_vertical.mpr (pair_const wired_vertical c)

theorem basic_uniq (s : Bool) (p : ContinuousOn l (Resolution.basic s))
    (q : ContinuousOn m (Resolution.basic s)) (k : EqOn l m (range corner)) :
    EqOn l m (Resolution.basic s) := by
  cases s
  · exact pair_uniq wired_flat p q (k ⟨_,rfl⟩) (k ⟨_,rfl⟩)
  exact pair_uniq wired_vertical p q (k ⟨_,rfl⟩) (k ⟨_,rfl⟩)

theorem basic_extend (a : tests i l) :
    ∃ m, ContinuousOn m (Resolution.basic i) ∧ EqOn m l (range corner) := by
  cases i
  · obtain ⟨m,c,h,j,u,v⟩ := pair_extend wired_flat (tests_horizontal.mp a)
    refine ⟨m,c,?_⟩
    rintro _ ⟨⟨(_|_),(_|_)⟩,rfl⟩
    · exact h
    · exact u
    · exact j
    exact v
  obtain ⟨m,c,h,j,u,v⟩ := pair_extend wired_vertical (tests_vertical.mp a)
  refine ⟨m,c,?_⟩
  rintro _ ⟨⟨(_|_),(_|_)⟩,rfl⟩
  · exact h
  · exact j
  · exact u
  exact v

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
