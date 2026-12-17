import ArborescentTopology.TriangleFactor

/-!
# Three peripheral generators for a vertical fibre and two transverse loops
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch Reduced
attribute [local instance] Branched.two_pos

variable {A B D : Set Ball} {C : TangleCover Solid A} {F : TangleCover Solid B}
    {E : TangleCover Solid D} {x y z : V}

theorem solid_span {G : Type} [Group G] {v : V} (a : Profile C.port v)
    {i : Bool} (k : AtPort C i →* G) (H : Subgroup G)
    (b : k (across C i) ∈ H) (d : k (around C i) ∈ H) : k.range ≤ H := by
  have := C.connected
  obtain ⟨c,h,u⟩ := a.extend (-1 : ℤ)
  let f := evaluate h (C.port (side i start))
  have j := (a.row_injective C.embedding.continuous solid_extension h u
    (C.port (side i start))).comp (solid_injective (Homeomorph.refl _) _)
  have l : f (classOf (across C i)) = v.p := by
    change evaluate h _ (classOf (FundamentalGroup.map ⟨_,C.embedding.continuous⟩ _ _)) = _
    rw [← induced_class C.embedding.continuous,evaluate_induced,horizontal_value _ u]
    simp
  have r : f (classOf (around C i)) = -v.q := by
    change evaluate h _ (classOf (FundamentalGroup.map ⟨_,C.embedding.continuous⟩ _ _)) = _
    rw [← induced_class C.embedding.continuous,evaluate_induced,vertical_value _ u]
    simp
  rintro _ ⟨g,rfl⟩
  obtain ⟨m,n,p⟩ := a.primitive
  let t := f (classOf g)
  have e : g = across C i ^ (t*n) * around C i ^ (-(t*m)) := by
    apply j
    change t = f (classOf _)
    rw [class_mul,map_add,class_zpow,class_zpow,map_zsmul,map_zsmul,l,r,
      zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id]
    linear_combination -t * p
  rw [e,map_mul,map_zpow,map_zpow]
  exact H.mul_mem (H.zpow_mem b _) (H.zpow_mem d _)

structure FibreTriple {G : Type} [Group G] (x y z : V) (a b t : G) : Prop where
  left : Commute t a
  right : Commute t b
  first : a^x.q = t^(-x.p)
  second : b^y.q = t^(-y.p)
  third : (b*a)⁻¹ ^ z.q = t^(-z.p)
  generate : ∀ H : Subgroup G, a ∈ H → b ∈ H → t ∈ H → ∀ g, g ∈ H

theorem triangle_generators (p : Profile C.port x) (q : Profile F.port y) (r : Profile E.port z) :
    ∃ a b t : AtFilling (horizontal_sum C F) E, FibreTriple x y z a b t := by
  let U := horizontal_sum C F
  let a := (fillLeft U E).comp (annLeft C F)
  let b := (fillLeft U E).comp (annRight C F)
  let c := fillRight U E
  let t := fillLeft U E (around U false)
  let i := across C true
  let j := across F false
  let s := cover_extension (attach_match C F) solid_extension solid_extension tube_extension
  obtain ⟨d,e,F₀,j₁⟩ := annular_data solid_extension solid_extension C F
  obtain ⟨u,v,j₂⟩ := filling_data s solid_extension U E
  have h : a (around C true) = t := congrArg (fillLeft U E) d
  have h' : b (around F false) = t := congrArg (fillLeft U E) e
  have h'' : c (around E true) = t := v.symm
  have w : c (across E true) = (b j * a i)⁻¹ := by
    change across U false = _ at F₀
    rw [F₀,map_mul] at u
    exact (inv_eq_iff_eq_inv.mpr u).symm
  obtain ⟨u₁,t₁⟩ := solid_powers p true
  obtain ⟨u₂,t₂⟩ := solid_powers q false
  have t₃ := (solid_powers r true).2
  have u₁' := u₁.map a
  have u₂' := u₂.map b
  rw [h] at u₁'
  rw [h'] at u₂'
  have P₁ := congrArg a t₁
  have P₂ := congrArg b t₂
  have P₃ := congrArg c t₃
  rw [map_zpow,map_zpow,h] at P₁
  rw [map_zpow,map_zpow,h'] at P₂
  rw [map_zpow,map_zpow,h'',w] at P₃
  refine ⟨a i,b j,t,u₁',u₂',P₁,P₂,P₃,?_⟩
  intro H L R T g
  apply j₂ H _ _ g
  · rintro _ ⟨f,rfl⟩
    apply j₁ (H.comap (fillLeft U E)) _ _ f
    · rintro _ ⟨x,rfl⟩
      exact solid_span p a H L (by rwa [h]) ⟨x,rfl⟩
    rintro _ ⟨y,rfl⟩
    exact solid_span q b H R (by rwa [h']) ⟨y,rfl⟩
  exact solid_span r c H (by rw [w];exact H.inv_mem (H.mul_mem R L)) (by rwa [h''])

end Jones.Arborescent.Pillow.Geometry.Holonomy
