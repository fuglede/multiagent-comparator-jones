import ArborescentTopology.FibreAgreement

/-!
# Independent sections on the two upper sheets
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

/-- Remember both readings at a point of the upper graph, even if the
two sheets themselves meet there. -/
structure Roof (L : Layer K) (r : W → RoundThree) (p : E → W) where
  sheet : Bool × Boundary → W
  cont : Continuous sheet
  over : ∀ i x, r (sheet (i,x)) = L.run (0,x)
  both : ∀ x w, r w = L.run (0,x) → ∃ i, sheet (i,x) = w
  read : Bool × Boundary → E
  continuous : Continuous read
  lifts : ∀ i x, p (read (i,x)) = sheet (i,x)

def Caps.Sheets.roof (S : C.Sheets r false)
    (a : SectionOn p f (Set.range S.left)) (b : SectionOn p g (Set.range S.right)) :
    Roof L r p := by
  have t : Continuous (pt 1) := pt_continuous.comp (continuous_const.prodMk continuous_id)
  have l (x) : C.cap false (pt 1 x) = L.run (0,x) := C.wall false x
  refine ⟨fun (i,x) => if i then S.right (pt 1 x) else S.left (pt 1 x),?_,?_,?_,
    fun (i,x) => if i then g (S.right (pt 1 x)) else f (S.left (pt 1 x)),?_,?_⟩
  · apply continuous_prod_of_discrete_left.mpr
    rintro (_|_)
    · exact S.l.continuous.comp t
    exact S.u.continuous.comp t
  · rintro (_|_) x
    · exact (S.over_l _).trans (l _)
    exact (S.over_u _).trans (l _)
  · intro x w e
    have d : w ∈ C.side r false := ⟨_,(l x).trans e.symm⟩
    rw [S.union] at d
    rcases d with ⟨y,rfl⟩|⟨y,rfl⟩
    · have h := (C.embed false).injective ((l x).trans (e.symm.trans (S.over_l y)))
      exact ⟨false,congrArg S.left h⟩
    have h := (C.embed false).injective ((l x).trans (e.symm.trans (S.over_u y)))
    exact ⟨true,congrArg S.right h⟩
  · apply continuous_prod_of_discrete_left.mpr
    rintro (_|_)
    · exact (a.cont.comp_continuous S.l.continuous (fun x => Set.mem_range_self x)).comp t
    exact (b.cont.comp_continuous S.u.continuous (fun x => Set.mem_range_self x)).comp t
  rintro (_|_) x
  · exact a.over _ (Set.mem_range_self _)
  exact b.over _ (Set.mem_range_self _)

variable (R : Roof L r p) (T : Travel L r)

/-- Each upper sheet may be continued along every compatible vertical lift. -/
def Roof.Source := {z : Bool × L.Mid r | R.sheet (z.1,z.2.val.1) = T.go (0,z.2)}

theorem Roof.source_compact [CompactSpace W] [T2Space W] (h : BranchMap r τ K) :
    CompactSpace (R.Source T) := by
  have := L.mid_compact h
  exact isCompact_iff_compactSpace.mp
    (isClosed_eq (R.cont.comp (continuous_fst.prodMk continuous_snd.subtype_val.fst))
      (T.cont.comp (continuous_const.prodMk continuous_snd))).isCompact

structure Propagation (R : Roof L r p) (T : Travel L r) where
  lift : I × R.Source T → E
  cont : Continuous lift
  over : ∀ t u, p (lift (t,u)) = T.go (t,u.val.2)
  initial : ∀ u, lift (0,u) = R.read (u.val.1,u.val.2.val.1)

theorem Roof.propagate (c : IsCoveringMap p) : Nonempty (Propagation R T) := by
  let H : C(I × R.Source T,W) := ⟨fun z => T.go (z.1,z.2.val.2),
    T.cont.comp (continuous_fst.prodMk continuous_snd.subtype_val.snd)⟩
  let F : C(R.Source T,E) := ⟨fun z => R.read (z.val.1,z.val.2.val.1),
    R.continuous.comp (continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.subtype_val.fst)⟩
  have m (u) : H (0,u) = p (F u) := (Eq.symm u.prop).trans (R.lifts _ _).symm
  let a := c.liftHomotopy H F m
  exact ⟨a,a.continuous,fun t u => congrFun (c.liftHomotopy_lifts H F m) (t,u),
    c.liftHomotopy_zero H F m⟩

end Layer

end Jones.Arborescent.Pillow.Geometry.Comparison
