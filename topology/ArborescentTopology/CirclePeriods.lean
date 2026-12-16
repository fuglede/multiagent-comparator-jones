import ArborescentTopology.TorusPeriods

/-!
# The longitude of an annulus and of a solid torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Patch

variable {X G : Type} [TopologicalSpace X] [AddCommGroup G]

def unroll (X : Type) := Prod.map (id : X → X) phase

def Circ (c : Cochain (X × Angle) G) (a : G) :=
  ∃ F, Potential (pull c (unroll X)) F ∧
    ∀ x t (k : ℤ), F (x,t+2*k) = F (x,t) + k • a

namespace Circ

variable {c v : Cochain (X × Angle) G} {a b : G}

theorem unique [ConnectedSpace X] (p : Circ c a) (q : Circ c b) : a = b := by
  obtain ⟨F,u,m⟩ := p
  obtain ⟨H,t,n⟩ := q
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have e := u.unique t (x,0) (x,0+2*((1:ℤ):ℝ))
  simpa only [m,n,one_zsmul,add_sub_cancel_left] using e

theorem sub (p : Circ c a) (q : Circ v b) : Circ (c-v) (a-b) := by
  obtain ⟨F,u,m⟩ := p
  obtain ⟨H,t,n⟩ := q
  refine ⟨_,u.sub t,?_⟩
  intro x r k
  simp only [Pi.sub_apply,m,n,zsmul_sub]
  abel

theorem zero (p : Circ c 0) : Exact c := by
  obtain ⟨F,u,m⟩ := p
  apply exact_down (IsOpenQuotientMap.id.prodMap phase_quotient) u
  rintro ⟨x,t⟩ ⟨y,r⟩ e
  obtain ⟨rfl,h⟩ := Prod.mk.inj e
  obtain ⟨k,rfl⟩ := phase_iff.mp h
  simp [m]

theorem of_exact (h : Exact c) : Circ c 0 := by
  obtain ⟨F,p⟩ := h
  refine ⟨_,p.pullback (IsOpenQuotientMap.id.prodMap phase_quotient).continuous,?_⟩
  intro x t k
  simp [unroll,(phase_iff.mpr (show ∃ i : ℤ, t+2*k = t+2*i from ⟨k,rfl⟩))]

theorem exact_iff [ConnectedSpace X] (p : Circ c a) (q : Circ v b) : Exact (c-v) ↔ a = b := by
  constructor
  · intro t
    exact sub_eq_zero.mp ((p.sub q).unique (of_exact t))
  rintro rfl
  exact zero (by simpa using p.sub q)

theorem realize (a : G) : ∃ c : Cochain (X × Angle) G, Closed c ∧ Circ c a := by
  exact ⟨_,(turn_closed a).pullback continuous_snd,
    _,(winding_potential a).pullback (continuous_snd (X := X)),fun _ => winding_period a⟩

end Circ

theorem diamond_paths : PathConnectedSpace Diamond := by
  let d := contract 0 (endpoint false)
  have j (x : Diamond) : Joined d x := by
    refine ⟨⟨⟨fun t => contract t x,
      contract_continuous.comp (continuous_id.prodMk continuous_const)⟩,?_,contract_one x⟩⟩
    exact Subtype.ext (by simp [contract,d])
  exact ⟨⟨d⟩,fun x y => (j x).symm.trans (j y)⟩

theorem solid_potential {c : Cochain Solid G} (h : Closed c) :
    Exact (pull c (unroll Diamond)) := by
  let H : C(I × (Diamond × ℝ), Solid) :=
    ⟨fun z => (contract z.1 z.2.1,phase (z.1.val*z.2.2)),
      (contract_continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
        (phase_quotient.continuous.comp (by fun_prop))⟩
  have t := h.contract H (contract 0 (endpoint false), phase 0) (fun y => by
    change (contract 0 y.1,phase (((0:I):ℝ)*y.2)) = _
    exact Prod.ext (Subtype.ext (by simp [contract])) (by simp))
  have e : (fun y => H (1,y)) = unroll Diamond := by
    funext y
    change (contract 1 y.1,phase (((1:I):ℝ)*y.2)) = _
    simp [contract_one,unroll,Prod.map]
  rwa [e] at t

theorem Closed.solid {c : Cochain Solid G} (h : Closed c) : ∃ a, Circ c a := by
  have := diamond_paths
  obtain ⟨F,u⟩ := solid_potential h
  let v (z : Diamond × ℝ) := (z.1,z.2+2)
  have m (z) : unroll Diamond (v z) = unroll Diamond z :=
    Prod.ext rfl (phase_iff.mpr ⟨1,by simp⟩)
  let d : Diamond × ℝ := (endpoint false,0)
  let a := F (v d) - F d
  refine ⟨a,F,u,?_⟩
  intro x t k
  have e := integer_period (fun n => F (x,t+2*n)) a
    (fun n => by
      rw [← sub_eq_iff_eq_add',show t+2*↑(n+1) = t+2*n+2 by push_cast;ring]
      exact displacement u v (by unfold v;fun_prop) m (x,t+2*n) d) k
  simpa using e

theorem Circ.wall_row {c : Cochain Solid G} {a : G} (p : Circ c a) :
    Row (pull c wall) 0 a := by
  obtain ⟨F,u,m⟩ := p
  have t := u.pullback ((rim_continuous.comp (phase_quotient.continuous.comp continuous_fst)).prodMk
    (continuous_snd (Y := ℝ)))
  refine ⟨_,t,?_⟩
  intro z k
  have e : phase (z.1+2*k.q) = phase z.1 := phase_iff.mpr ⟨_,rfl⟩
  simp [period,e,m]

end Jones.Arborescent.Pillow.Geometry.Periods
