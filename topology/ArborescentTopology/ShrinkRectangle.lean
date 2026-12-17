import ArborescentTopology.MoveCoordinate

/-!
# Compressing a rectangle while preserving a smaller open rectangle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set

def Rect (A : Set Plane) := ∃ a b d e, A = Icc a b ×ˢ Icc d e

variable {A B U V : Set Plane} {a b : ℝ} {S : Set ℝ}

theorem Rect.compact (k : Rect A) : IsCompact A := by
  obtain ⟨_,_,_,_,rfl⟩ := k
  exact isCompact_Icc.prod isCompact_Icc

theorem Rect.connected (k : Rect A) : IsPreconnected A := by
  obtain ⟨_,_,_,_,rfl⟩ := k
  exact isPreconnected_Icc.prod isPreconnected_Icc

theorem Rect.inter (k : Rect A) (v : Rect B) : Rect (A ∩ B) := by
  obtain ⟨_,_,_,_,rfl⟩ := k
  obtain ⟨_,_,_,_,rfl⟩ := v
  rw [prod_inter_prod,Icc_inter_Icc,Icc_inter_Icc]
  exact ⟨_,_,_,_,rfl⟩

theorem interval_near (k : a ≤ b) (o : IsOpen S) (m : Icc a b ⊆ S) :
    ∃ l r, l < a ∧ b < r ∧ Ioo l r ⊆ S := by
  obtain ⟨l,_,⟨h,i⟩,j⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds (m (left_mem_Icc.mpr k)))
  obtain ⟨_,r,⟨p,q⟩,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds (m (right_mem_Icc.mpr k)))
  refine ⟨l,r,h,q,fun x z => ?_⟩
  rcases le_or_gt a x with u|u
  · rcases le_or_gt x b with v|v
    · exact m ⟨u,v⟩
    exact w ⟨p.trans v,z.2⟩
  exact j ⟨z.1,u.trans i⟩

theorem rect_near {d e : ℝ} (p : a ≤ b) (q : d ≤ e) (o : IsOpen U)
    (m : Icc a b ×ˢ Icc d e ⊆ U) :
    ∃ l r L R, l < a ∧ b < r ∧ L < d ∧ e < R ∧ Ioo l r ×ˢ Ioo L R ⊆ U := by
  obtain ⟨_,_,t,v,h,i,j⟩ := generalized_tube_lemma isCompact_Icc isCompact_Icc o m
  obtain ⟨l,r,y,z,u⟩ := interval_near p t h
  obtain ⟨L,R,w,b,r⟩ := interval_near q v i
  exact ⟨_,_,L,R,y,z,w,b,(prod_mono u r).trans j⟩

theorem Rect.near (h : Rect A) (n : A.Nonempty) (o : IsOpen U) (m : A ⊆ U) :
    ∃ l r L R, A ⊆ Ioo l r ×ˢ Ioo L R ∧ Ioo l r ×ˢ Ioo L R ⊆ U := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  obtain ⟨_,⟨a,b⟩,⟨d,e⟩⟩ := n
  obtain ⟨l,r,L,R,p,q,t,w,v⟩ := rect_near (a.trans b) (d.trans e) o m
  exact ⟨l,r,L,R,prod_mono (Icc_subset_Ioo p q) (Icc_subset_Ioo t w),v⟩

theorem Rect.compress (h : Rect A) (o : IsOpen U) (m : A ⊆ U)
    {l r L R : ℝ} {p : Plane} (t : p ∈ A) (w : p ∈ Ioo l r ×ˢ Ioo L R) :
    ∃ f : Plane ≃ₜ Plane, (∀ x ∉ U, f x = x) ∧ MapsTo f A (Ioo l r ×ˢ Ioo L R) ∧
      MapsTo f (Ioo l r ×ˢ Ioo L R) (Ioo l r ×ˢ Ioo L R) := by
  obtain ⟨a,b,d,e,rfl⟩ := h
  obtain ⟨_,_,_,_,i,j,k,n,s⟩ := rect_near (t.1.1.trans t.1.2) (t.2.1.trans t.2.2) o m
  obtain ⟨f,u,v,g⟩ := move_fst i t.1 j k n isOpen_Ioo w.1
  obtain ⟨f',u',v',g'⟩ := move_fst k t.2 n i j isOpen_Ioo w.2
  let flipPair := Homeomorph.prodComm ℝ ℝ
  let F := f.trans (flipPair.trans (f'.trans flipPair))
  have a (x) : (F x).1 = (f x).1 := (g' (f x).swap).2
  refine ⟨F,?_,?_,?_⟩
  · intro x b
    have m := u x (fun y => b (s y))
    change (f' (f x).swap).swap = x
    rw [m,u' x.swap (fun y => b (s ⟨y.2,y.1⟩)),Prod.swap_swap]
  · intro x y
    refine ⟨by rw [a];exact v x y,v' (f x).swap ⟨?_,?_⟩⟩
    · exact show (f x).2 ∈ _ by rw [(g x).2];exact y.2
    exact ordConnected_Icc.uIcc_subset y.1 t.1 (g x).1
  intro x y
  refine ⟨by rw [a];exact ordConnected_Ioo.uIcc_subset y.1 w.1 (g x).1,?_⟩
  have b : (f x).swap.1 ∈ Ioo L R := by
    change (f x).2 ∈ _
    rw [(g x).2];exact y.2
  exact ordConnected_Ioo.uIcc_subset b w.2 (g' (f x).swap).1

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
