import ArborescentTopology.DiskDevelopment

/-!
# Openness of the developed ball at an interior contact point
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Set Ball Comparison Direct

variable {α : Type} {j : α → Plane → Boundary} {K : Bool → Set RoundThree}
    {r : Ball → RoundThree} {D : Transitions j K} {l : Bool → Ball → SphereMap}
    {x y : Ball} {b c e : Bool} {f g : SphereMap}

theorem image_inside (v : IsEmbedding r) (o : IsOpen (r '' Ball.edgeᶜ))
    (h : x ∉ Ball.edge) {U : Set Ball} (u : U ∈ 𝓝 x) : r '' U ∈ 𝓝 (r x) := by
  have n : range r ∈ 𝓝 (r x) :=
    mem_of_superset (o.mem_nhds ⟨x,h,rfl⟩) (image_subset_range _ _)
  rw [← nhdsWithin_eq_nhds.mpr n,← v.map_nhds_eq]
  exact image_mem_map u

theorem Labels.near_sheet (t : Labels r D l) (v : IsEmbedding r) (o : IsOpen (r '' Ball.edgeᶜ))
    (h : x ∉ Ball.edge) (a : x ∈ sideOf r b) :
    ∀ᶠ z in 𝓝 (develop r l x), z ∈ l b x '' body → z ∈ develop r l '' Ball.edgeᶜ := by
  let F := (orientSide b).trans (l b x)
  let U := Ball.edgeᶜ ∩ {y | y ∈ sideOf r b → l b y = l b x}
  have u : U ∈ 𝓝 x := inter_mem (edge_closed.isOpen_compl.mem_nhds h) (t.local_label b x a)
  have w : F '' (r '' U) ∈ 𝓝 (develop r l x) := by
    rw [t.agree a]
    exact F.isOpenMap.image_mem_nhds (image_inside v o h u)
  filter_upwards [w] with z d
  obtain ⟨_,⟨y,k,rfl⟩,rfl⟩ := d
  rintro ⟨w,m,g⟩
  have q : y ∈ sideOf r b := (orient_body _ _).mp ((l b x).injective g ▸ m)
  exact ⟨y,k.1,by rw [t.agree q,k.2 q];rfl⟩

theorem Labels.near_one (t : Labels r D l) (v : IsEmbedding r) (o : IsOpen (r '' Ball.edgeᶜ))
    (h : x ∉ Ball.edge) (a : x ∈ sideOf r b) (u : x ∉ sideOf r (!b)) :
    develop r l '' Ball.edgeᶜ ∈ 𝓝 (develop r l x) := by
  have m : body ∈ 𝓝 (orientSide b (r x)) := by
    obtain ⟨y,d⟩ := a
    rw [← d,orient_hemi]
    apply hemi_interior
    exact fun e => u ⟨y,(hemi_eq.mpr ⟨rfl,.inr e⟩).trans d⟩
  have w : l b x '' body ∈ 𝓝 (develop r l x) := by
    rw [t.agree a]
    exact (l b x).isOpenMap.image_mem_nhds m
  exact mp_mem w (t.near_sheet v o h a)

theorem Labels.near_both (t : Labels r D l) (v : IsEmbedding r) (o : IsOpen (r '' Ball.edgeᶜ))
    (h : x ∉ Ball.edge) (w : x ∈ commonSide r) :
    develop r l '' Ball.edgeᶜ ∈ 𝓝 (develop r l x) := by
  obtain ⟨i,p,u,e,k⟩ := t.along x w
  have m : (l false x '' body ∪ l true x '' body) ∈ 𝓝 (develop r l x) := by
    rw [t.agree w.1,k,← e,orient_rim]
    have g := (l false x).isOpenMap.image_mem_nhds (D.full false i p u)
    rw [image_union,image_image] at g
    exact g
  filter_upwards [m,t.near_sheet v o h w.1,t.near_sheet v o h w.2] with z b q s
  exact b.elim q s

theorem Labels.open_inside (t : Labels r D l) (v : IsEmbedding r) (o : IsOpen (r '' Ball.edgeᶜ)) :
    IsOpen (develop r l '' Ball.edgeᶜ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,h,rfl⟩
  obtain ⟨b,a⟩ := on_side r x
  by_cases u : x ∈ sideOf r (!b)
  · apply t.near_both v o h
    cases b
    · exact ⟨a,u⟩
    exact ⟨u,a⟩
  exact t.near_one v o h a u

end Jones.Arborescent.Pillow.Geometry.Brown
