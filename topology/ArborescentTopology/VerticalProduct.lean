import ArborescentTopology.FreeJoin

/-!
# Vertical splitting gives a free product of the two capped cover groups
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch
open _root_.Path.Homotopic.Quotient
attribute [local instance] Branched.two_pos

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B}

def pointEquiv {x y : X} (h : x = y) : FundamentalGroup X x ≃* FundamentalGroup X y := by
  subst y
  exact MulEquiv.refl _

theorem point_val {x y : X} (h : x = y) (w : System X G) (p : FundamentalGroup X x) :
    w.loops y (pointEquiv h p) = w.loops x p := by
  subst y
  rfl

def switchPort (C : TangleCover X A) (i j : Bool) : AtPort C i ≃* AtPort C j :=
  pointEquiv (congrArg C.port (start_same i j))

variable [CompactSpace X] [T2Space X]

theorem switch_around (s : LocalExtension X) (C : TangleCover X A) (i j : Bool) :
    switchPort C i j (around C i) = around C j := by
  have := s.local_paths
  have := C.connected
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := X)
  obtain ⟨w,k⟩ := of_representation (MonoidHom.id (AtPort C j))
  have a : w.val (around C i).toPath = w.val (around C j).toPath := by
    apply w.same ((spin.map (side i).continuous).map C.embedding.continuous)
      ((spin.map (side j).continuous).map C.embedding.continuous)
    intro t
    have b := congrArg Prod.fst (start_same i j)
    exact congrArg C.port (Prod.ext b rfl)
  exact (k _).symm.trans ((point_val (congrArg C.port (start_same i j)) w _).trans
    (a.trans (k _)))

variable [CompactSpace Y] [T2Space Y]

theorem vertical_product (s : LocalExtension X) (t : LocalExtension Y)
    (C : TangleCover X A) (D : TangleCover Y B) (E : Cap ⟨0,1⟩) :
    Nonempty (FreeJoin (AtFilling C E.cover) (AtFilling D E.cover)
      (AtFilling (horizontal_sum C D) E.cover)) := by
  let U := horizontal_sum C D
  let V := fillLeft U E.cover
  let L := fillLeft C E.cover
  let R := fillLeft D E.cover
  let e := switchPort C false true
  let a := (V.comp (annLeft C D)).comp e.toMonoidHom
  let b := V.comp (annRight C D)
  have w := cover_extension (attach_match C D) s t tube_extension
  obtain ⟨l,r,_,g⟩ := annular_data s t C D
  obtain ⟨u,h⟩ := vertical_data w U E
  obtain ⟨m,i⟩ := vertical_data s C E
  obtain ⟨n,j⟩ := vertical_data t D E
  have A : e (around C false) = around C true := switch_around s C _ _
  have B : e.symm (around C true) = around C false := e.symm_apply_eq.mpr A.symm
  obtain ⟨f,p⟩ := vertical_lift s E a (by
    change V (annLeft C D (e _)) = _
    rw [A,l];exact u)
  obtain ⟨k,q⟩ := vertical_lift t E b (by
    change V (annRight C D _) = _
    rw [r];exact u)
  refine ⟨⟨f,k,?_,?_⟩⟩
  · intro H α β z
    obtain ⟨z,rfl⟩ := h z
    change z ∈ H.comap V
    apply g
    · rintro _ ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := e.surjective x
      exact α ⟨L x,p x⟩
    rintro _ ⟨x,rfl⟩
    exact β ⟨R x,q x⟩
  intro T _ α β
  let F := (α.comp L).comp e.symm.toMonoidHom
  let J := β.comp R
  have d : F (around C true) = 1 := by
    change α (fillLeft C E.cover (e.symm _)) = _
    rw [B,m,map_one]
  have v : J (around D false) = 1 := by
    change β (fillLeft D E.cover _) = _
    rw [n,map_one]
  obtain ⟨S,α',β'⟩ := annular_lift s t F J (d.trans v.symm)
  obtain ⟨M,γ⟩ := vertical_lift w E S (by rw [← l,α',d])
  refine ⟨M,?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := i x
    rw [p]
    change M (fillLeft U E.cover (annLeft C D (e x))) = _
    rw [γ,α']
    change α (L (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  intro y
  obtain ⟨y,rfl⟩ := j y
  rw [q]
  change M (fillLeft U E.cover (annRight C D y)) = _
  rw [γ,β']
  rfl

end Jones.Arborescent.Pillow.Geometry.Holonomy
