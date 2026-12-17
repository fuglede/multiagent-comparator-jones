import ArborescentTopology.ClosedLabels

/-!
# Compatible sphere coordinates on the two closed parts of a summand ball
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Set Ball Comparison Direct Classical

variable {α : Type} {j : α → Plane → Boundary} {K : Bool → Set RoundThree}
    {r : Ball → RoundThree}

theorem side_closed_of (c : Continuous r) (b : Bool) : IsClosed (sideOf r b) :=
  (isCompact_range (hemi_embed b).continuous).isClosed.preimage c

theorem on_side (r : Ball → RoundThree) (x) : ∃ b, x ∈ sideOf r b := by
  rcases eq_univ_iff_forall.mp (lifted_union r) x with h|h
  · exact ⟨false,h⟩
  exact ⟨true,h⟩

theorem at_seam {x} (a : x ∈ sideOf r false ∩ sideOf r true) :
    ∃ z, rim z = r x := by
  obtain ⟨⟨y,d⟩,w,e⟩ := a
  obtain ⟨z,k⟩ := (hemi_eq.mp (d.trans e.symm)).2.resolve_left (by decide)
  exact ⟨z,(congrArg (hemi false) k).trans d⟩

theorem seam_embedding : IsEmbedding rim := by
  have t : IsEmbedding (pt 1) := (pt_continuous.comp (continuous_const.prodMk continuous_id)
    |>.isClosedEmbedding (fun _ _ h => (pt_eq.mp h).2.resolve_left one_ne_zero)).isEmbedding
  exact (hemi_embed false).comp t

def commonSide (r : Ball → RoundThree) := sideOf r false ∩ sideOf r true

theorem disk_label (c : Continuous r) (u : Grid.Disks (contactSet r) α j)
    (a : α → SphereMap) : ∃ t : Ball → SphereMap, ConstantAlong (commonSide r) t ∧
      ∀ x ∈ commonSide r, ∃ i p, p ∈ unit ∧ rim (j i p) = r x ∧ t x = a i := by
  have d (x) (h : x ∈ commonSide r) : ∃ i p, p ∈ unit ∧ rim (j i p) = r x := by
    obtain ⟨z,e⟩ := at_seam h
    obtain ⟨i,p,b,g⟩ := u.cover z ⟨x,e.symm⟩
    exact ⟨i,p,b,(congrArg rim g).trans e⟩
  let t (x : Ball) := if h : x ∈ commonSide r then a (d x h).choose else 1
  have y (x) (h : x ∈ commonSide r) :
      ∃ i p, p ∈ unit ∧ rim (j i p) = r x ∧ t x = a i := by
    obtain ⟨p,b,e⟩ := (d x h).choose_spec
    exact ⟨_,p,b,e,dite_eq_left h⟩
  refine ⟨t,?_,y⟩
  intro x h
  obtain ⟨i,p,_,e,m⟩ := y _ h
  obtain ⟨V,o,s⟩ := seam_embedding.isOpen_iff.mp (u.open_chart i).isOpen_range
  have k : r x ∈ V := by rw [← e,← mem_preimage,s];exact ⟨_,rfl⟩
  filter_upwards [c.continuousAt (o.mem_nhds k)] with z b
  intro l
  obtain ⟨w,q,_,f,n⟩ := y _ l
  have g : j w q ∈ range (j i) := by
    rw [← s,mem_preimage,f]
    exact b
  have u' : w = i := by
    by_contra v
    exact disjoint_left.mp (u.disjoint w i v) ⟨_,rfl⟩ g
  rw [n,m,u']

structure Labels (r : Ball → RoundThree) (D : Transitions j K)
    (l : Bool → Ball → SphereMap) : Prop where
  local_label : ∀ b, ConstantAlong (sideOf r b) (l b)
  along : ∀ x ∈ commonSide r, ∃ i p, p ∈ unit ∧ rim (j i p) = r x ∧
    l true x = l false x * D.step false i

theorem labels (c : Continuous r) (u : Grid.Disks (contactSet r) α j) (D : Transitions j K) :
    ∃ l, Labels r D l := by
  obtain ⟨t,a,d⟩ := disk_label c u (D.step true)
  obtain ⟨f,g,p,q,w⟩ := closed_labels (side_closed_of c false) (side_closed_of c true)
    (lifted_union _) a
  refine ⟨fun b x => if b then (g x)⁻¹ else (f x)⁻¹,?_,?_⟩
  · intro b
    cases b
    · exact fun x h => (p x h).mono (fun _ e z => congrArg Inv.inv (e z))
    exact fun x h => (q x h).mono (fun _ e z => congrArg Inv.inv (e z))
  intro x h
  obtain ⟨i,v,y,e,m⟩ := d x h
  refine ⟨i,v,y,e,?_⟩
  change (g x)⁻¹ = (f x)⁻¹ * _
  rw [w x h,m,mul_inv_rev,show (D.step true i)⁻¹ = D.step false i from D.undo true i]

end Jones.Arborescent.Pillow.Geometry.Brown
