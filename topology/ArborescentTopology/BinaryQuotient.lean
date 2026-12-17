import ArborescentTopology.BinaryFive

/-!
# Realizing each binary generating pair as an image of the cover group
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
    [Group G] {x y : G}

theorem Binary.quotient (h : Binary x y)
    (s : LocalExtension X) (t : LocalExtension Y) (u : LocalExtension Z)
    (p : Profile C.port ⟨2,-1⟩) (q : Profile F.port ⟨3,1⟩) (r : Profile E.port ⟨5,1⟩) :
    let P := filling (horizontal_sum C F) E
    let o := P.left (P.l (side false start))
    ∃ f : FundamentalGroup P.Space o →* G, Function.Surjective f := by
  obtain ⟨a,i,j⟩ := cyclic_representation p true (x*y)
  obtain ⟨b,k,l⟩ := cyclic_representation q false x
  obtain ⟨c,m,n⟩ := cyclic_representation r true y
  simp only [neg_neg,pow_one,zpow_neg_one,zpow_ofNat] at i j k l m n
  obtain ⟨w,d,e,_,f⟩ := annular_range s t a b (by rw [j,l,h.1,h.2.1])
  have right : w (across (horizontal_sum C F) false) = y := by
    rw [d,k,i,inv_mul_cancel_left]
  have v := cover_extension (attach_match C F) s t tube_extension
  obtain ⟨R,H⟩ := filling_range v u w c (by rw [right,m,inv_inv]) (by rw [e,j,n,h.2.1])
  have z : w.range ≤ R.range := by
    rintro _ ⟨p,rfl⟩
    exact ⟨_,H p⟩
  have a' : x ∈ R.range := R.range.inv_mem_iff.mp (z (f ⟨_,k⟩))
  have b' : y ∈ R.range := z ⟨_,right⟩
  exact ⟨R,h.2.2 R.range a' b'⟩

open Direct Raw.Examples

theorem triple_surjective (h : Binary x y) :
    ∃ o : (tripleCover false).Space,
      ∃ f : FundamentalGroup (tripleCover false).Space o →* G, Function.Surjective f := by
  obtain ⟨p,s⟩ := profile (x := left) ⟨0,-1,rfl⟩
  obtain ⟨q,t⟩ := profile (x := right) ⟨0,1,rfl⟩
  obtain ⟨r,u⟩ := profile (x := fifth) ⟨0,1,rfl⟩
  exact ⟨_,h.quotient s t u p q r⟩

end Jones.Arborescent.Pillow.Geometry.Holonomy
