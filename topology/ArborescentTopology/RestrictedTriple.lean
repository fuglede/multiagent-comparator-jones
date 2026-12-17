import ArborescentTopology.GroupRestrictions

/-!
# A hyperbolic triangle cannot survive the free product restrictions
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch Reduced
attribute [local instance] Branched.two_pos

variable {A B D : Set Ball} {C : TangleCover Solid A} {F : TangleCover Solid B}
    {E : TangleCover Solid D} {x y z : V}

theorem restricted_triple (p : Profile C.port x) (q : Profile F.port y) (r : Profile E.port z)
    (l : 2 ≤ x.q.natAbs) (m : 2 ≤ y.q.natAbs) (n : 2 ≤ z.q.natAbs)
    (k : RestrictedLoops (filling (horizontal_sum C F) E).Space) :
    ¬ Triangle.Hyperbolic x.q.natAbs y.q.natAbs z.q.natAbs := by
  let U := horizontal_sum C F
  let a := (fillLeft U E).comp (annLeft C F)
  let b := (fillLeft U E).comp (annRight C F)
  let c := fillRight U E
  let t := fillLeft U E (around U false)
  let i := across C true
  let j := across F false
  let s := cover_extension (attach_match C F) solid_extension solid_extension tube_extension
  obtain ⟨d,e,F₀,_⟩ := annular_data solid_extension solid_extension C F
  obtain ⟨u,v,_⟩ := filling_data s solid_extension U E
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
  have H := restricted_triangle (k _) u₁' u₂' (by omega : x.q ≠ 0)
    (by omega : y.q ≠ 0) (by omega : z.q ≠ 0) P₁ P₂ P₃
  intro o
  obtain ⟨g,f,L,M,N,J⟩ := Triangle.infinite_actions l m n o
  obtain ⟨A,i₁,j₁⟩ := large_representation p true L
  obtain ⟨B,i₂,j₂⟩ := large_representation q false M
  obtain ⟨T,i₃,j₃⟩ := large_representation r true (g := (f*g)⁻¹) (by rw [inv_pow,N,inv_one])
  obtain ⟨R,R₁,R₂⟩ := annular_lift solid_extension solid_extension A B (j₁.trans j₂.symm)
  obtain ⟨S,V⟩ := filling_range s solid_extension R T
    (by rw [F₀,map_mul,R₁,R₂,i₁,i₂,i₃,inv_inv]) (by rw [← d,R₁,j₁,j₃])
  have X : S (a (across C true)) = g := (V _).trans ((R₁ _).trans i₁)
  have Y : S (b (across F false)) = f := (V _).trans ((R₂ _).trans i₂)
  obtain ⟨k,s,t⟩ := H.exists_pow_eq_one
  have Z := congrArg S t
  rw [map_pow,map_mul,map_mul,map_inv,map_mul,X,Y,map_one] at Z
  exact J k s Z

end Jones.Arborescent.Pillow.Geometry.Holonomy
