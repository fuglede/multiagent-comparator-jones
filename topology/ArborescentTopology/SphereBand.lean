import ArborescentTopology.LiftSlice

/-!
# A simply connected closed band around the common sphere of two hemispheres
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball SumBall Direct Graph
open ProductSphere (Surface first second on_edge pack equal invol project)
attribute [local irreducible] Ball.pt hem

variable {A B : Set Ball} {K L : Set RoundThree}

variable {c d : I}

abbrev Zone := I × Boundary

theorem zone_exact {G : Type} [AddCommGroup G] {c : Cochain Zone G} (h : Closed c) : Exact c := by
  let f : Boundary → Zone := fun p => (0,p)
  obtain ⟨v,u⟩ := boundary_exact (h.pullback (show Continuous f by unfold f;fun_prop))
  let l : Boundary → Sheet c := fun x => ⟨f x,v x⟩
  let e : C(Boundary,Sheet c) := ⟨l,Sheet.continuous (show Continuous f by unfold f;fun_prop) u⟩
  let F : C(I × Boundary,Zone) := ⟨id,continuous_id⟩
  have t (x) : F (0,x) = Sheet.base (e x) := rfl
  have a := Sheet.potential h ((Sheet.cover h).liftHomotopy F e t).continuous
  rw [(Sheet.cover h).liftHomotopy_lifts F e t] at a
  exact ⟨_,a⟩

def girth (y : RoundThree) := breadth (latitude (Three.round.symm y))

theorem girth_continuous : Continuous girth := by
  have := latitude_continuous
  unfold girth breadth
  fun_prop

theorem girth_hemi (i : Bool) (x : Ball) : girth (hemi i x) = level x := by
  obtain ⟨⟨r,p⟩,rfl⟩ := pt_onto x
  rw [girth,hemi,Function.comp_apply,Homeomorph.symm_apply_apply,hem_pt,level_pt]
  have k (z : Model) : breadth (latitude z) = 1 - |z.val.2| := by
    change 1 - |1 - 2*((1-z.val.2)/2)| = _
    rw [show 1 - 2*((1-z.val.2)/2) = z.val.2 by ring]
  rw [k]
  cases i <;> simp [Three.cone,abs_of_nonneg (sub_nonneg.mpr r.prop.2),
    abs_of_nonpos (sub_nonpos.mpr r.prop.2)]

def narrow (c t : I) : I :=
  ⟨(c:ℝ)/2 + (1-(c:ℝ))*t,by constructor <;> nlinarith [c.prop.1,c.prop.2,t.prop.1,t.prop.2]⟩

theorem narrow_range (k : d < 1) (s : I) :
    (d:ℝ) ≤ breadth s ↔ s ∈ Set.range (narrow d) := by
  have a : (d:ℝ) < 1 := k
  rw [breadth,le_sub_comm,abs_le]
  constructor
  · rintro ⟨l,r⟩
    have e := sub_pos.mpr a
    let t : I := ⟨((s:ℝ)-d/2)/(1-(d:ℝ)),div_nonneg (by linarith) e.le,
      (div_le_one e).mpr (by linarith)⟩
    exact ⟨t,Subtype.ext (by dsimp [narrow,t];field_simp;ring)⟩
  rintro ⟨t,rfl⟩
  dsimp only [narrow]
  constructor <;> nlinarith [t.prop.1,t.prop.2]

def ringSlice (d : I) (z : Zone) := Three.round (spoke (narrow d z.1) z.2)

theorem slice_range (k : d < 1) (y : RoundThree) :
    y ∈ Set.range (ringSlice d) ↔ (d:ℝ) ≤ girth y := by
  constructor
  · rintro ⟨⟨t,p⟩,rfl⟩
    rw [ringSlice,girth,Homeomorph.symm_apply_apply,latitude_spoke,narrow_range k]
    exact ⟨_,rfl⟩
  obtain ⟨⟨s,p⟩,h⟩ := spoke_onto (Three.round.symm y)
  change spoke s p = _ at h
  rw [girth,← h,latitude_spoke,narrow_range k]
  rintro ⟨t,rfl⟩
  exact ⟨(t,p), (congrArg Three.round h).trans (Three.round.apply_symm_apply y)⟩

attribute [local irreducible] spoke Three.round

theorem ringSlice_continuous (d : I) : Continuous (ringSlice d) := by
  have q : Continuous (narrow d) := by unfold narrow;fun_prop
  have a : Continuous (fun z : Zone => (narrow d z.1,z.2)) :=
    (q.comp continuous_fst).prodMk continuous_snd
  change Continuous (Three.round ∘ (fun z : Zone => spoke z.1 z.2) ∘ (fun z : Zone => (narrow d z.1,z.2)))
  exact Continuous.comp Three.round.continuous (Continuous.comp spoke_continuous a)

theorem ringSlice_embedding (l : 0 < d) (k : d < 1) : IsEmbedding (ringSlice d) := by
  apply IsClosedEmbedding.isEmbedding
  apply (ringSlice_continuous d).isClosedEmbedding
  rintro ⟨s,p⟩ ⟨t,q⟩ e
  change Three.round (spoke (narrow d s) p) = Three.round (spoke (narrow d t) q) at e
  obtain ⟨u,v⟩ := spoke_eq.mp (Three.round.injective e)
  have m : (d:ℝ) < 1 := k
  have z : breadth (narrow d s) ≠ 0 :=
    (lt_of_lt_of_le (show (0:ℝ) < d from l) ((narrow_range k _).mpr ⟨s,rfl⟩)).ne'
  apply Prod.ext _ (v.resolve_left (fun h => z ((breadth_zero _).mpr (.inl h))) |>.resolve_left
    (fun h => z ((breadth_zero _).mpr (.inr h))))
  exact Subtype.ext (mul_left_cancel₀ (sub_pos.mpr m).ne' (add_left_cancel (congrArg Subtype.val u)))

end Jones.Arborescent.Pillow.Geometry.Comparison
