import ArborescentTopology.PairedZoom

/-!
# Stereographic charts that carry a marked great circle to a line
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

def line : Set Space := {x | x.1 = 0}

def meridian : Set RoundThree := {x | x.val.1.1 = 0}

theorem line_zooms_marked : MarkedZooms line := by
  rintro ⟨x,y⟩ h U o b
  obtain ⟨V,W,v,w,m,n,t⟩ := isOpen_prod_iff.mp o x y b
  obtain ⟨f,k⟩ := product_zooms line_zooms line_zooms x V v m
  obtain ⟨g,l⟩ := line_zooms y W w n
  obtain ⟨A,a,i,d⟩ := k.fixed
  obtain ⟨B,c,j,e⟩ := l.fixed
  refine ⟨Prod.map f g,⟨k.embedding.prodMap l.embedding,fun z => t ⟨k.into z.1,l.into z.2⟩,
    A ×ˢ B,a.prod c,⟨i,j⟩,fun z r => Prod.ext (d _ r.1) (e _ r.2)⟩,?_⟩
  intro z
  change f z.1 = 0 ↔ z.1 = 0
  rw [← show x = 0 from h]
  exact (congrArg (fun y => f z.1 = y) k.at_center.symm).to_iff.trans k.embedding.injective.eq_iff

theorem send_pole {p : RoundThree} (b : p ∈ meridian) :
    ∃ e : RoundThree ≃ₜ RoundThree, e p = north ∧ ∀ x, e x ∈ meridian ↔ x ∈ meridian := by
  by_cases a : p = north
  · exact ⟨Homeomorph.refl _,a,fun _ => Iff.rfl⟩
  let f (x : RoundThree) : RoundThree := ⟨flip p x.val,(Three.round_iff _).mpr ((flip_length p a _).trans ((Three.round_iff _).mp x.prop))⟩
  have c : Continuous f := by
    apply Continuous.subtype_mk
    unfold flip step offset
    fun_prop (disch := exact mt (pole_iff p).mp a)
  have i : Function.Involutive f := fun x => Subtype.ext (flip_twice p a x.val)
  refine ⟨⟨⟨f,f,i,i⟩,c,c⟩,Subtype.ext ?_,?_⟩
  case refine_2 =>
    intro x
    have v : p.val.1.1 = 0 := b
    change (flip p x.val).1.1 = 0 ↔ x.val.1.1 = 0
    simp [flip,step,v,Prod.ext_iff]
  have e : offset p p.val = 1 - p.val.2 := by
    have t := ((Three.round_iff _).mp p.prop)
    unfold squares at t
    unfold offset
    nlinarith
  change flip p p.val = (((0,0),0),1)
  simp [flip,e,div_self (mt (pole_iff p).mp a),step]

theorem chart_line (x : Space) : embedPt x ∈ meridian ↔ x ∈ line := by
  change (2*x.1.1/base x,2*x.1.2/base x) = (0,0) ↔ x.1 = 0
  simp [Prod.ext_iff,div_eq_zero_iff,(base_pos x).ne']

theorem marked_flat {p : RoundThree} (h : p ∈ meridian) :
    ∃ e : Space ≃ₜ Away p, ∀ x, (e x).val ∈ meridian ↔ x ∈ line := by
  obtain ⟨e,b,j⟩ := send_pole h
  have u (x) : e x ≠ north ↔ x ≠ p := by
    rw [← b,ne_eq,e.injective.eq_iff]
  refine ⟨chart.trans (e.subtype (fun x => (u x).symm)).symm,?_⟩
  intro x
  change e.symm (embedPt x) ∈ meridian ↔ x ∈ line
  rw [← j,e.apply_symm_apply,chart_line]

end Jones.Arborescent.Pillow.Geometry.Brown
