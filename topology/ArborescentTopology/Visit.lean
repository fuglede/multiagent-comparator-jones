import ArborescentTopology.Roof

/-!
# Reading lifts on the entire knot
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

/-- A visit records one way to read a label at a branch value. -/
def Roof.Visit (R : Roof L r p) (T : Travel L r) :=
  {z : I × R.Source T | L.run (z.1,z.2.val.2.val.1) ∈ K}

def time (z : R.Visit T) := z.val.1
def side (z : R.Visit T) := z.val.2.val.1
def mid (z : R.Visit T) := z.val.2.val.2
def dir (z : R.Visit T) := (mid z).val.1
def hit (z : R.Visit T) : K := ⟨L.run (time z,dir z),z.prop⟩
def Propagation.value (z : R.Visit T) := D.lift z.val

def Propagation.good : Set K := Agreement.good hit D.value

theorem Propagation.mem {y : K} : y ∈ D.good ↔
    ∀ z w, hit z = y → hit w = y → D.value z = D.value w := Iff.rfl

theorem direction {z w : R.Visit T} (e : hit z = hit w) : dir z = dir w :=
  (L.same (congrArg Subtype.val e)).1

theorem Propagation.below (z : R.Visit T) : r (p (D.value z)) = (hit z).val :=
  (congrArg r (D.over _ _)).trans (T.over _ _)

variable [CompactSpace W] [T2Space W] (h : BranchMap r τ K) (c : IsCoveringMap p)

theorem Roof.visit_compact (R : Roof L r p) (T : Travel L r) (h : BranchMap r τ K) :
    CompactSpace (R.Visit T) := by
  have := R.source_compact T h
  have k : IsClosed K := isOpen_compl_iff.mp (complement_open h)
  exact isCompact_iff_compactSpace.mp (k.preimage (L.cont.comp
    (continuous_fst.prodMk continuous_snd.subtype_val.snd.subtype_val.fst))).isCompact

include h c in
theorem Propagation.open_pairs :
    IsOpen D.good ∧ ∀ A : Set (R.Visit T × R.Visit T), IsClosed A →
      (∀ y, ∃ z ∈ A, hit z.1 = y ∧ hit z.2 = y) →
      ∀ y ∈ _root_.closure D.good, ∃ z ∈ A, hit z.1 = y ∧ hit z.2 = y ∧ D.value z.1 = D.value z.2 := by
  have := R.visit_compact T h
  have b : Continuous (hit (R := R) (T := T)) :=
    (L.cont.comp (continuous_subtype_val.fst.prodMk
      continuous_subtype_val.snd.subtype_val.snd.subtype_val.fst)).subtype_mk _
  apply Agreement.neighborhood (a := D.value) c b (D.cont.comp continuous_subtype_val)
  intro x y e
  exact branch_unique h (by rw [D.below];exact (hit y).prop)
    ((D.below x).trans ((congrArg Subtype.val e).trans (D.below y).symm))

include h c in
theorem Propagation.level (z : R.Visit T) (t : I) (e : (hit z).val = L.run (t,dir z)) :
    D.value z = D.lift (t,z.val.2) := by
  rcases (L.same e).2 with l|m
  · exact congrArg (fun s => D.lift (s,z.val.2)) l
  have v : (fun s : I => D.lift (s,z.val.2)) = fun _ => D.lift (t,z.val.2) := by
    refine c.eq_of_comp_eq (D.cont.comp (continuous_id.prodMk continuous_const)) continuous_const ?_ t rfl
    funext y
    exact (D.over _ _).trans ((T.constant h (mid z) m y).trans
      ((T.constant h (mid z) m t).symm.trans (D.over _ _).symm))
  exact congrFun v (time z)

include h c in
theorem Propagation.top {z : R.Visit T} {x : Boundary} (e : (hit z).val = L.run (0,x)) :
    D.value z = R.read (side z,x) := by
  have a : dir z = x := (L.same e).1
  subst x
  exact (D.level h c z 0 e).trans (D.initial _)

include h c in
theorem Propagation.parallel {z w : R.Visit T} (e : hit z = hit w) (a : mid z = mid w)
    (b : R.read (side z,dir z) = R.read (side w,dir w)) : D.value z = D.value w := by
  have v : (fun s : I => D.lift (s,z.val.2)) = fun s => D.lift (s,w.val.2) := by
    refine c.eq_of_comp_eq (D.cont.comp (continuous_id.prodMk continuous_const))
      (D.cont.comp (continuous_id.prodMk continuous_const)) ?_ 0
      ((D.initial _).trans (b.trans (D.initial _).symm))
    funext y
    exact (D.over _ _).trans ((congrArg (fun u => T.go (y,u)) a).trans (D.over _ _).symm)
  exact (D.level h c z (time w) (by rw [e,direction e];rfl)).trans (congrFun v _)

end Layer

end Jones.Arborescent.Pillow.Geometry.Comparison
