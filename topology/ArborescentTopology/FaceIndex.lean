import ArborescentTopology.IndexHomotopy

/-!
# The winding vector is constant on complementary regions
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

variable {ι : Type}

variable {α : Type}

variable (T : Ties A α) {f g : Boundary → Angle}

include T in
theorem Ties.closed : IsClosed A := T.covers ▸ (isCompact_range T.cont).isClosed

def Ties.cone (q : Boundary) (z : I × I) := (z.1:ℝ) • coords q (T.run z.2)

theorem Ties.cone_cont (a : q ∉ A) : Continuous (T.cone q) :=
  continuous_fst.subtype_val.smul (((coords_on a).comp_continuous T.cont T.inside).comp continuous_snd)

theorem Ties.far_away (a : q ∉ A) (b : p ∉ A) (d : p ≠ q)
    (e : p ∉ Set.range (point q ∘ T.cone q)) : T.index (wind q p) = 0 := by
  let H (z : I × I) := T.cone q z - coords q p
  have v (z) : H z ≠ 0 := fun h =>
    e ⟨z,(congrArg (point q) (sub_eq_zero.mp h)).trans (point_coords d)⟩
  have c : Continuous H := (T.cone_cont a).sub continuous_const
  have k : Continuous (arg ∘ H) :=
    continuous_iff_continuousAt.mpr fun z => (arg_cont (v z)).comp c.continuousAt
  rw [← T.constant (arg (0 - coords q p))]
  exact T.homotopy continuousOn_const (wind_on a b d) k
    (fun t => by simp [H,Ties.cone]) (fun t => by simp [H,Ties.cone,wind])
    (fun s i => by simp [H,Ties.cone,T.cross])

open Classical in
def Ties.charge (q : Boundary) (x : Boundary) : α → ℤ :=
  if x = q then 0 else T.index (wind q x)

theorem Ties.infinity (q) : T.charge q q = 0 := by simp [Ties.charge]

theorem Ties.finite_point (h : x ≠ q) : T.charge q x = T.index (wind q x) := by
  simp [Ties.charge,h]

theorem Ties.nearby (a : q ∉ A) (m : x ∉ A) :
    ∀ᶠ y in 𝓝 x, T.charge q y = T.charge q x := by
  by_cases t : x = q
  · subst x
    have c := (isCompact_range ((point_open q).continuous.comp (T.cone_cont a))).isClosed
    have v : q ∉ Set.range (point q ∘ T.cone q) := fun ⟨z,e⟩ => (plane q _).prop e
    filter_upwards [c.isOpen_compl.mem_nhds v,T.closed.isOpen_compl.mem_nhds a] with y b r
    by_cases h : y = q
    · rw [h]
    rw [T.infinity,T.finite_point h]
    exact T.far_away a r h b
  have o : Aᶜ ∩ {q}ᶜ ∈ 𝓝 x :=
    inter_mem (T.closed.isOpen_compl.mem_nhds m) (isOpen_compl_singleton.mem_nhds t)
  filter_upwards [pathComponentIn_mem_nhds o] with y b
  rw [T.finite_point t,T.finite_point (show y ≠ q from (pathComponentIn_subset b).2)]
  exact T.slide a b

def Ties.onComplement (q : Boundary) (x : ↥(Aᶜ)) := T.charge q x.val

theorem Ties.same (a : q ∉ A) {x y : ↥(Aᶜ)}
    (e : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    T.onComplement q x = T.onComplement q y := by
  let : TopologicalSpace (α → ℤ) := ⊥
  let : DiscreteTopology (α → ℤ) := ⟨rfl⟩
  have c : Continuous (T.onComplement q) := by
    refine continuous_iff_continuousAt.mpr fun z => (continuousAt_const (y := T.onComplement q z)).congr_of_eventuallyEq ?_
    exact continuousAt_subtype_val.eventually (T.nearby a z.prop)
  exact isPreconnected_connectedComponent.constant c.continuousOn mem_connectedComponent
    (by rw [ConnectedComponents.coe_eq_coe.mp e];exact mem_connectedComponent)

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
