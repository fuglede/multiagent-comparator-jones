import ArborescentTopology.BridgeDisk

/-!
# Explicit two-sheeted map from a solid torus to the horizontal tangle ball
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

open SumBall
attribute [local instance] two_pos

abbrev Solid := Diamond × Angle

def turnAngle (b : Bool) (a : Angle) := if b then a else -a

def point (b : Bool) (s r : I) (a : Angle) : Solid := (meridian b s r,turnAngle b a)

def swap (x : Solid) : Solid := (reverseDisk x.1,-x.2)

theorem swap_continuous : Continuous swap := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    fun_prop
  · exact continuous_snd.neg

theorem swap_point (b s r a) : swap (point b s r a) = point (!b) s r a := by
  rw [swap,point,point,reverse_meridian]
  cases b <;> simp [turnAngle]

theorem point_continuous (b : Bool) :
    Continuous (fun z : I × I × Angle => point b z.1 z.2.1 z.2.2) := by
  exact ((meridian_continuous b).comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    (by cases b <;> simp [turnAngle] <;> fun_prop)

theorem point_onto (x : Solid) : ∃ b s r a, point b s r a = x := by
  obtain ⟨d,a⟩ := x
  obtain ⟨b,s,r,rfl⟩ := meridian_onto d
  exact ⟨b,s,r,turnAngle b a,Prod.ext rfl (by change turnAngle _ _ = _;cases b <;> simp [turnAngle])⟩

theorem point_eq {b c s t r u a d} :
    point b s r a = point c t u d ↔
      r = u ∧ (s = t ∨ r = 1) ∧ (b = c ∨ r = 0) ∧ turnAngle b a = turnAngle c d := by
  simp only [point,Prod.mk.injEq,meridian_eq,and_assoc]

theorem norm_ring (r : I) (a : Angle) : norm (ringAt r a).val = 1 ↔ r = 1 := by
  obtain ⟨z,e⟩ := polygon_onto (ringAt r a)
  have f := (ring_eq.mp ((ring_point z).trans e)).1
  rw [← e,norm_one]
  change (z.2.1:ℝ) = 1 ↔ r = 1
  rw [f]
  exact ⟨fun h => Subtype.ext h,fun h => by rw [h];rfl⟩

def below (s r : I) (a : Angle) := slice s (ringAt r a)

theorem below_eq {s t r u a d} :
    below s r a = below t u d ↔
      r = u ∧ (s = t ∨ r = 1) ∧ (a = d ∨ r = 0 ∧ a = -d) := by
  rw [below,below,slice_eq,ring_eq,norm_ring]
  have z : (r:ℝ) = 0 ↔ r = 0 := ⟨fun h => Subtype.ext h,fun h => by rw [h];rfl⟩
  rw [z]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

theorem below_orbit (b c s t r u a d) :
    below s r a = below t u d ↔ point b s r a = point c t u d ∨
      point b s r a = swap (point c t u d) := by
  rw [below_eq,swap_point,point_eq,point_eq]
  cases b <;> cases c <;> simp [turnAngle,neg_eq_iff_eq_neg] <;> grind

abbrev Coordinates := Bool × I × I × Angle

def atPoint (w : Coordinates) := point w.1 w.2.1 w.2.2.1 w.2.2.2

theorem atPoint_quotient : IsQuotientMap atPoint := by
  apply IsQuotientMap.of_surjective_continuous
  · intro x
    obtain ⟨b,s,r,a,h⟩ := point_onto x
    exact ⟨(b,s,r,a),h⟩
  exact continuous_prod_of_discrete_left.mpr point_continuous

def atBall (w : Coordinates) := below w.2.1 w.2.2.1 w.2.2.2

def solidMap : Solid → Ball := atBall ∘ Function.surjInv atPoint_quotient.surjective

theorem solid_atPoint (w) : solidMap (atPoint w) = atBall w := by
  let v := Function.surjInv atPoint_quotient.surjective (atPoint w)
  have e : atPoint v = atPoint w :=
    Function.rightInverse_surjInv atPoint_quotient.surjective _
  exact (below_orbit v.1 w.1 v.2.1 w.2.1 v.2.2.1 w.2.2.1 v.2.2.2 w.2.2.2).mpr (.inl e)

theorem solid_point (b s r a) : solidMap (point b s r a) = below s r a :=
  solid_atPoint (b,s,r,a)

attribute [local irreducible] slice ringAt

theorem solid_quotient : IsQuotientMap solidMap := by
  apply IsQuotientMap.of_surjective_continuous
  · intro x
    obtain ⟨⟨s,d⟩,rfl⟩ := slice_onto x
    obtain ⟨r,a,rfl⟩ := ring_onto d
    exact ⟨_,solid_point false s r a⟩
  apply atPoint_quotient.continuous_iff.mpr
  rw [show solidMap ∘ atPoint = atBall from funext solid_atPoint]
  have v : Continuous (fun w : Coordinates => (w.2.1,ringAt w.2.2.1 w.2.2.2)) :=
    continuous_snd.fst.prodMk (ring_continuous.comp (show Continuous
      (fun w : Coordinates => w.2.2) from continuous_snd.snd))
  exact slice_continuous.comp v

theorem ring_endpoint (b : Bool) : ringAt 0 (halfPoint b) = endpoint b := by
  let z : Sectors := ((b,false),0,1)
  have f : angle (sector z) = (bit b:ℝ) := by
    cases b <;> norm_num [angle,z,sector,Disk.twiceAngle,Disk.side,bit]
  rw [halfPoint,← f]
  exact (ring_point z).trans (Subtype.ext (Disk.marked b false))

theorem below_flat (s r : I) (a : Angle) :
    below s r a ∈ Ball.flat ↔ r = 0 ∧ -a = a := by
  rw [below,flat_iff,phase_fixed]
  constructor
  · rintro ⟨b,h⟩
    rw [← ring_endpoint] at h
    obtain ⟨e,g⟩ := ring_eq.mp h.symm
    exact ⟨e,b,g.elim id (fun k => k.2.trans (halfPoint_fixed b))⟩
  rintro ⟨rfl,b,rfl⟩
  exact ⟨b,(ring_endpoint b).symm⟩

theorem swap_fixed (b s r a) :
    swap (point b s r a) = point b s r a ↔ r = 0 ∧ -a = a := by
  rw [swap_point,point_eq]
  cases b <;> simp [turnAngle]; grind

theorem horizontal : BranchMap solidMap swap Ball.flat := by
  refine ⟨solid_quotient,swap_continuous,?_,?_,?_⟩
  · intro x
    obtain ⟨b,s,r,a,rfl⟩ := point_onto x
    rw [swap_point,swap_point,Bool.not_not]
  · intro x y
    obtain ⟨b,s,r,a,rfl⟩ := point_onto x
    obtain ⟨c,t,u,d,rfl⟩ := point_onto y
    rw [solid_point,solid_point]
    exact below_orbit ..
  · intro x
    obtain ⟨b,s,r,a,rfl⟩ := point_onto x
    rw [solid_point,below_flat,swap_fixed]

theorem strand_cover : IsCoveringMapOn solidMap Ball.flatᶜ := horizontal.covering

theorem solid_boundary (x : Solid) :
    (∃ p, Ball.pt 1 p = solidMap x) ↔ norm x.1.val = 1 := by
  obtain ⟨b,s,r,a,rfl⟩ := point_onto x
  rw [solid_point,below,slice_boundary,norm_ring]
  exact (meridian_boundary b s r).symm

end Jones.Arborescent.Pillow.Geometry.Branched
