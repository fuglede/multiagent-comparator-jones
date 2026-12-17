import ArborescentTopology.VisitPairs

/-!
# Agreement passes an undercrossing when the overstrand agrees
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball Graph Patch
attribute [local irreducible] Ball.pt hem

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
    {r : W → RoundThree} {τ : W → W}
    {E : Type} [TopologicalSpace E] {p : E → W} {f g : W → E} {A B : Set W}

namespace Layer

variable {L : Layer K} {C : L.Caps}

variable {R : Roof L r p} {T : Travel L r} (D : Propagation R T)

variable [CompactSpace W] [T2Space W] (h : BranchMap r τ K) (c : IsCoveringMap p)

include h c in
theorem Propagation.upper {y : K} {x : Boundary} (e : y.val = L.run (0,x)) :
    y ∈ D.good ↔ R.read (false,x) = R.read (true,x) := by
  constructor
  · intro l
    obtain ⟨z,w,i,j,u,v,m⟩ := D.both h c (subset_closure l)
    rw [D.top h c ((congrArg Subtype.val i).trans e),D.top h c ((congrArg Subtype.val j).trans e),u,v] at m
    exact m
  intro l z w i j
  rw [D.top h c ((congrArg Subtype.val i).trans e),D.top h c ((congrArg Subtype.val j).trans e)]
  cases side z <;> cases side w <;> first | rfl | exact l | exact l.symm

include h c in
theorem Propagation.off {y : K} {t : I} {x : Boundary} (e : y.val = L.run (t,x))
    (l : y ∈ _root_.closure D.good) (k : L.run (0,x) ∉ K) : y ∈ D.good := by
  obtain ⟨z,w,i,j,u,v,m⟩ := D.both h c l
  have a {b d : R.Visit T} (f : hit b = y) (g : hit d = y) (s : side b = side d) :
      D.value b = D.value d := by
    have r := f.trans g.symm
    have p : dir b = x := (L.same ((congrArg Subtype.val f).trans e)).1
    have t : R.sheet (side b,dir b) = R.sheet (side d,dir d) := by rw [s,direction r]
    apply D.parallel h c r _ (by rw [s,direction r])
    exact T.backward h ((Eq.symm b.val.2.prop).trans (t.trans d.val.2.prop))
      (show L.run (0,dir b) ∉ K by rwa [p])
  have b (b : R.Visit T) (f : hit b = y) : D.value b = D.value w := by
    cases s : side b
    · exact (a f i (s.trans u.symm)).trans m
    exact a f j (s.trans v.symm)
  exact fun z d f g => (b _ f).trans (b _ g).symm

include h c in
theorem Propagation.across {y : K} {t : I} {x : Boundary} (e : y.val = L.run (t,x))
    (l : y ∈ _root_.closure D.good) (k : R.read (false,x) = R.read (true,x)) : y ∈ D.good := by
  obtain ⟨z,w,i,j,u,m⟩ := D.opposite h c l
  have a {b d : R.Visit T} (f : hit b = y) (g : hit d = y) (s : mid b = mid d) :
      D.value b = D.value d := by
    have r := f.trans g.symm
    have p : dir b = x := (L.same ((congrArg Subtype.val f).trans e)).1
    apply D.parallel h c r s
    rw [← direction r,p]
    cases side b <;> cases side d <;> first | rfl | exact k | exact k.symm
  have b (b : R.Visit T) (f : hit b = y) : D.value b = D.value w := by
    rcases mid_pair h (u := mid b) (v := mid w) (direction (f.trans j.symm)) with r|r
    · exact a f j r
    exact (a f i (r.trans u.symm)).trans m
  exact fun z d f g => (b _ f).trans (b _ g).symm

include h c in
/-- Agreement can stop only below a distinct point on the knot where
the two initial labels disagree. -/
theorem Propagation.obstruction {y : K} (l : y ∈ _root_.closure D.good) (m : y ∉ D.good) :
    ∃ (x : Boundary) (t : I) (z : K), y.val = L.run (t,x) ∧ z.val = L.run (0,x) ∧
      y ≠ z ∧ z ∉ D.good := by
  obtain ⟨t,x,e⟩ := L.covers _ y.prop
  have b : L.run (0,x) ∈ K := by
    by_contra v
    exact m (D.off h c e.symm l v)
  let z : K := ⟨_,b⟩
  have g : z ∉ D.good := fun u => m (D.across h c e.symm l ((D.upper h c rfl).mp u))
  refine ⟨x,t,z,e.symm,rfl,?_,g⟩
  intro r
  have f : y.val = L.run (0,x) := congrArg Subtype.val r
  obtain ⟨q,w,i,j,u,v,d⟩ := D.both h c l
  rw [D.top h c ((congrArg Subtype.val i).trans f),D.top h c ((congrArg Subtype.val j).trans f),u,v] at d
  exact m ((D.upper h c f).mpr d)

end Layer

end Jones.Arborescent.Pillow.Geometry.Comparison
