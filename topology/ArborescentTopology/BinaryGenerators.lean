import ArborescentTopology.GeneratorsOnPort

/-!
# Two generators of the fundamental group of the signed 2,3,5 cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch
open _root_.Path.Homotopic.Quotient

attribute [local instance] Branched.two_pos

variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y] [T2Space Z]
    {A B D : Set Ball} {C : TangleCover X A} {F : TangleCover Y B} {E : TangleCover Z D}
    [Group G]

def Generates (a b : G) := ∀ H : Subgroup G, a ∈ H → b ∈ H → ∀ g, g ∈ H

def Binary (a b : G) := a^3 = b^5 ∧ (a*b)^2 = b^5 ∧ Generates a b

theorem filling_generators (s : LocalExtension X) (t : LocalExtension Y) (u : LocalExtension Z)
    (a : GeneratorAt C true 2) (b : GeneratorAt F false (-3)) (c : GeneratorAt E true (-5)) :
    let P := filling (horizontal_sum C F) E
    let o := P.left (P.l (side false start))
    ∃ x y : FundamentalGroup P.Space o, Binary x y := by
  let D := horizontal_sum C F
  let P := filling D E
  let o := P.left (P.l (side false start))
  have p := cover_extension (attach_match C F) s t tube_extension
  have q := cover_extension (filling_match D E) p u torus_extension
  have := filling_connected D E
  have := q.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := P.Space)
  obtain ⟨w,J⟩ := of_representation (MonoidHom.id (FundamentalGroup P.Space o))
  let l := w.pullback (leftSide P)
  let r := w.pullback (rightSide P)
  obtain ⟨x,y,h,i,j,k⟩ := annular_generators s t a b l
  obtain ⟨m,n⟩ := port_relations D E w
  let z := r.val (across E true).toPath
  have e : y*x = z⁻¹ := i.symm.trans m
  have f : x^2 = (z⁻¹)^5 := by
    have d : x^(2:ℤ) = z^(-5:ℤ) := j.symm.trans (n.trans (c.angular r))
    simpa using d
  refine ⟨y⁻¹,z⁻¹,?_,?_,?_⟩
  · rw [← f]
    simpa using h.symm
  · rw [← e,inv_mul_cancel_left,e,f]
  intro H L R g
  have L' : y ∈ H := (H.inv_mem_iff).mp L
  have R' : z ∈ H := (H.inv_mem_iff).mp R
  have a' : x ∈ H := by
    rw [← inv_mul_cancel_left y x,e]
    exact H.mul_mem L R
  have b' : LoopsIn r H (P.r (side false start)) := by
    have u' : P.r (side false start) = E.port (side true start) :=
      congrArg E.port (Direct.seam_belt false start)
    rw [u']
    exact c.powers r H R'
  have := torus_extension.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Torus)
  have d := seam_generates P p u q (side false start) w H (k H a' L') b' g.toPath
  rw [J] at d
  exact d

open Direct Raw.Examples

theorem rational_generator {x : Raw.Expr} (p : x.box) (i : Bool)
    (t : V.UnitVal x.vec.p) :
    GeneratorAt (piece x).cover i (-(x.vec.p * x.vec.q)) := by
  obtain ⟨e,_⟩ := rational_axis p
  have h : Periods.Primitive x.vec := by
    rcases t with a|a
    · exact ⟨0,1,by simp [a]⟩
    exact ⟨0,-1,by simp [a]⟩
  exact solid_generator e (profile h).2 (profile h).1 i t

theorem triple_binary :
    ∃ o : (tripleCover false).Space,
      ∃ x y : FundamentalGroup (tripleCover false).Space o, Binary x y := by
  have a := rational_generator (x := left) (by trivial) true (.inr rfl)
  have b := rational_generator (x := right) (by trivial) false (.inl rfl)
  have c := rational_generator (x := fifth) (by trivial) true (.inl rfl)
  exact ⟨_,filling_generators (profile (x := left) ⟨0,-1,rfl⟩).2
    (profile (x := right) ⟨0,1,rfl⟩).2 (profile (x := fifth) ⟨0,1,rfl⟩).2 a b c⟩

end Jones.Arborescent.Pillow.Geometry.Holonomy
