import ArborescentTopology.SeriesDisks

/-!
# Collapsing the complement of a collar of a transverse diameter
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball

theorem collapse_diameter {A : Set Ball} {h : I × Boundary → Ball}
    (j : IsEmbedding h) (o : IsOpen (h '' {z | 0 < z.1})) (z : ∀ p, h (1,p) = pt 1 p)
    (m : ∀ t p, h (t,p) ∈ A ↔ (sphere p).val ∈ line) :
    ∃ f : Ball → Ball, CoreMap f ∧ (∀ x ∈ Ball.edge, f x = x) ∧
      f ⁻¹' Ball.edgeᶜ = Ball.edgeᶜ ∧
      (∀ x, f x ≠ origin → ((f x).val ∈ line ↔ x ∈ A)) ∧
      ∃ w ∈ A, f w = origin := by
  let f := Function.extend h (fun t => pt t.1 t.2) (fun _ => origin)
  have a (x) : f (h x) = pt x.1 x.2 := j.injective.extend_apply _ _ _
  have l (x) (w : x ∉ Set.range h) : f x = origin := Function.extend_apply' _ _ _ w
  have g : Set.EqOn f (fun _ => origin) (h '' {z | 0 < z.1})ᶜ := by
    intro x u
    by_cases w : x ∈ Set.range h
    · obtain ⟨⟨t,p⟩,rfl⟩ := w
      have e : t = 0 := le_antisymm (le_of_not_gt (fun b => u ⟨(t,p),b,rfl⟩)) t.prop.1
      rw [a]
      exact e.symm ▸ origin_pt p
    exact l _ w
  have hc : ContinuousOn f (Set.range h) := on_range j.continuous (by
    rw [show f ∘ h = fun t => pt t.1 t.2 from funext a]
    exact pt_continuous)
  have c := hc.union_of_isClosed (continuous_const.continuousOn.congr g)
    (isCompact_range j.continuous).isClosed o.isClosed_compl
  rw [show Set.range h ∪ (h '' {z | 0 < z.1})ᶜ = Set.univ from
    Set.eq_univ_of_forall (fun _ => or_iff_not_imp_right.mpr
      (fun u => Set.image_subset_range h _ (not_not.mp u))),continuousOn_univ] at c
  have k (x y) (d : f x = f y) (n : f x ≠ origin) : x = y := by
    obtain ⟨⟨t,p⟩,rfl⟩ := not_not.mp (mt (l _) n)
    obtain ⟨⟨s,r⟩,rfl⟩ := not_not.mp (mt (l y) (show f y ≠ origin by rwa [← d]))
    rw [a,a] at d
    rcases pt_eq.mp d with ⟨e,w|w⟩
    · exact (n ((a _).trans (w.symm ▸ origin_pt p))).elim
    exact congrArg h (Prod.ext e w)
  have at_one (p) : f (pt 1 p) = pt 1 p := (congrArg f (z p).symm).trans (a (1,p))
  have fixed (x) (u : x ∈ Ball.edge) : f x = x := by
    obtain ⟨p,rfl⟩ := (mem_edge _).mp u
    exact at_one p
  refine ⟨f,⟨c,?_,k⟩,fixed,?_,?_,?_⟩
  · intro x
    obtain ⟨y,e⟩ := pt_onto x
    exact ⟨h y,(a _).trans e⟩
  · rw [Set.preimage_compl]
    apply congrArg (fun S : Set Ball => Sᶜ)
    ext x
    constructor
    · intro t
      have n : f x ≠ origin := fun b => origin_inside (b ▸ (show f x ∈ Ball.edge from t))
      exact k _ _ (fixed _ t) (by rwa [fixed _ t]) ▸ (show f x ∈ Ball.edge from t)
    intro t
    change f x ∈ Ball.edge
    rwa [fixed _ t]
  · intro x n
    obtain ⟨⟨t,p⟩,rfl⟩ := not_not.mp (mt (l _) n)
    have b : t.val ≠ 0 := fun e => n ((a _).trans
      ((congrArg (fun r => pt r p) (show t = 0 from Subtype.ext e)).trans (origin_pt _)))
    rw [m,a]
    change t.val • (sphere p).val.1 = (0:Plane) ↔ (sphere p).val.1 = 0
    rw [smul_eq_zero,or_iff_right b]
  let p := Direct.polarMark (mark (false,false))
  refine ⟨h (0,p),(m _ _).mpr ?_,(a _).trans (origin_pt _)⟩
  change (sphere (Direct.polarMark _)).val.1 = 0
  rw [Direct.at_pole]
  rfl

theorem straighten_diameter {A : Set Ball} {h : I × Boundary → Ball} {i : Ball → RoundThree}
    (j : IsEmbedding h) (o : IsOpen (h '' {z | 0 < z.1})) (z : ∀ p, h (1,p) = pt 1 p)
    (m : ∀ t p, h (t,p) ∈ A ↔ (sphere p).val ∈ line)
    (e : IsEmbedding i) (v : IsOpen (i '' Ball.edgeᶜ)) (p : ∀ x, i x ∈ meridian ↔ x ∈ A) :
    ∃ H : Ball ≃ₜ Ball, (∀ x ∈ Ball.edge, H x = x) ∧ ∀ x, (H x).val ∈ line ↔ x ∈ A := by
  obtain ⟨f,c,b,l,r,w,g,d⟩ := collapse_diameter j o z m
  have t : IsCompact (f ⁻¹' {origin}) := (isClosed_singleton.preimage c.1).isCompact
  let D : Collapse.Data Ball := {
    q := f
    continuous := c.1
    center := w
    marked := A
    boundary := Ball.edge
    inside := g
    separated := fun x j m => origin_inside (((b _ j).symm.trans (m.trans d)) ▸ j)
    unique := fun x y q t => c.2.2 x y q (by rwa [← d])
    shrink := by
      intro U W u h k a
      rw [d] at h ⊢
      have s : f ⁻¹' {origin} ⊆ U ∩ Ball.edgeᶜ := by
        intro x n
        refine ⟨h x n,?_⟩
        rw [← l,Set.mem_preimage,show f x = origin from n]
        exact origin_inside
      obtain ⟨y,yc,yr,ys,yp⟩ := core_chart c e (by rwa [l]) (fun x _ => p x)
        (fun x q n => (squash_line _ q).trans (r _ n)) (u.inter edge_closed.isOpen_compl) s
      obtain ⟨F,q,y',i',f'⟩ := shrink_marked t (show w ∈ f ⁻¹' {origin} from d) yc ys g yp k a
      exact ⟨F,q,i',fun x h => y' x (fun m => (yr m).2 h),
        fun x h => y' x (fun m => h (yr m).1),fun _ h => f' h⟩ }
  obtain ⟨H,j,y⟩ := D.straighten c.2.1 b
  have t : f '' A = (Subtype.val : Ball → Space) ⁻¹' line := by
    ext x
    obtain ⟨x,rfl⟩ := c.2.1 x
    by_cases q : f x = origin
    · rw [q]
      exact iff_of_true ⟨w,g,d⟩ rfl
    rw [Set.mem_preimage,r _ q]
    exact ⟨by rintro ⟨y,m,b⟩;exact c.2.2 _ _ b.symm q ▸ m,fun m => ⟨_,m,rfl⟩⟩
  refine ⟨H,j,fun x => ?_⟩
  change H x ∈ (Subtype.val : Ball → Space) ⁻¹' line ↔ _
  rw [← show H '' A = _ from y.trans t,Screen.in_image,H.symm_apply_apply]

end Jones.Arborescent.Pillow.Geometry.Brown
