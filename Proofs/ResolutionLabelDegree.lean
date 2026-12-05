import Proofs.DirectedCutComponents
import Proofs.CutLabels

/-!
# Degree of circle labels in a resolution

The degree is the sum of the label degrees over the components. It depends
on connectivity and can be evaluated on any partition realizing that
connectivity.
-/

namespace Jones.Khovanov.ResolutionLabelDegree

open ComponentGraph DirectedCutComponents CutPermutation

def labelWeight (x : Bool) : Int := if x then -1 else 1

def blockWeight (labels : Vertex → Bool) (block : List Vertex) : Int :=
  labelWeight (labels (block.headD (0, 0)))

def totalWeight (cs : Components) (labels : Vertex → Bool) : Int :=
  (cs.map (blockWeight labels)).sum

def componentsOf (vs : List Vertex) (edges : List Edge) : Components :=
  edges.foldl joinComponents (singletons vs)

theorem componentsOf_flatten (vs : List Vertex) (edges : List Edge) :
    (componentsOf vs edges).flatten.Perm vs :=
  fold_flatten_vertices vs edges

theorem componentsOf_nonempty {vs : List Vertex} {edges : List Edge}
    (valid : ∀ e ∈ edges, e.1 ∈ vs ∧ e.2 ∈ vs) :
    ∀ c ∈ componentsOf vs edges, c ≠ [] :=
  flat_fold_nonempty vs edges valid

theorem block_head_mem {c : List Vertex} (h : c ≠ []) : c.headD (0, 0) ∈ c := by
  cases c <;> simp_all

theorem block_head_color {vs : List Vertex} {es : List Edge} {labels : Vertex → Bool}
    (nd : vs.Nodup) (valid : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs) (hl : Coloring es labels)
    {c : List Vertex} (hc : c ∈ componentsOf vs es) {x : Vertex} (hx : x ∈ c) :
    labels (c.headD (0, 0)) = labels x := by
  have hxGrid := (componentsOf_flatten vs es).mem_iff.mp
    (List.mem_flatten.mpr ⟨c,hc,hx⟩)
  exact (hl ((together_fold_iff_connected es vs nd valid hxGrid).mp
    ⟨c,hc,hx,block_head_mem (componentsOf_nonempty valid c hc)⟩)).symm

theorem totalWeight_eq_count (cs : Components) (l : Vertex → Bool) :
    totalWeight cs l = (cs.length : Int) - 2 * cs.countP (fun c => l (c.headD (0, 0))) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [totalWeight, List.map_cons, List.sum_cons]
    change blockWeight l c + totalWeight cs l = _
    rw [ih]
    cases h : l (c.headD (0, 0)) <;> simp [blockWeight, labelWeight, h, -List.headD_eq_head?_getD] <;> omega

theorem blocks_nodup_of_flatten (cs : Components) (nd : cs.flatten.Nodup)
    (nonempty : ∀ c ∈ cs, c ≠ []) : cs.Nodup := by
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_flatten.mp nd).2
  intro a b ha _ disjoint eq
  subst b
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil a (nonempty a ha)
  exact disjoint v hv v hv rfl

private theorem filtered_flatten_nodup (cs : Components) (nd : cs.flatten.Nodup)
    (p : List Vertex → Bool) : (cs.filter p).flatten.Nodup := by
  obtain ⟨inBlock, across⟩ := List.pairwise_flatten.mp nd
  exact List.pairwise_flatten.mpr
    ⟨fun c hc => inBlock c (List.mem_filter.mp hc).1, across.sublist List.filter_sublist⟩

private theorem together_filter_iff (cs : Components) (labels : Vertex → Bool)
    (constant : ∀ c ∈ cs, ∀ x ∈ c, labels (c.headD (0, 0)) = labels x)
    (x y : Vertex) :
    Together (cs.filter (fun c => labels (c.headD (0, 0)))) x y ↔
      Together cs x y ∧ labels x = true := by
  constructor
  · rintro ⟨c,hc,hx,hy⟩
    obtain ⟨hC,hcolor⟩ := List.mem_filter.mp hc
    exact ⟨⟨c,hC,hx,hy⟩,(constant c hC x hx).symm.trans hcolor⟩
  · rintro ⟨⟨c,hc,hx,hy⟩,hcolor⟩
    exact ⟨c,List.mem_filter.mpr ⟨hc,(constant c hc x hx).trans hcolor⟩,hx,hy⟩

theorem totalWeight_congr (vs : List Vertex) {left right : List Edge} {labels : Vertex → Bool}
    (nd : vs.Nodup)
    (vl : ∀ e ∈ left, e.1 ∈ vs ∧ e.2 ∈ vs)
    (vr : ∀ e ∈ right, e.1 ∈ vs ∧ e.2 ∈ vs)
    (rel : ∀ x y, Connected left x y ↔ Connected right x y)
    (color : Coloring left labels) :
    totalWeight (componentsOf vs left) labels = totalWeight (componentsOf vs right) labels := by
  let cs := componentsOf vs left
  let ds := componentsOf vs right
  have cFlat := componentsOf_flatten vs left
  have dFlat := componentsOf_flatten vs right
  have cNodup := cFlat.nodup_iff.mpr nd
  have dNodup := dFlat.nodup_iff.mpr nd
  have cNonempty := componentsOf_nonempty vl
  have dNonempty := componentsOf_nonempty vr
  have together (x y : Vertex) : Together cs x y ↔ Together ds x y :=
    partition_together_congr vs left right nd vl vr rel x y
  have color' : Coloring right labels := fun {x y} h => color ((rel x y).mpr h)
  let p := fun c : List Vertex => labels (c.headD (0, 0))
  have filterTogether (x y : Vertex) : Together (cs.filter p) x y ↔ Together (ds.filter p) x y := by
    rw [together_filter_iff cs labels (fun _ hc _ hx => block_head_color nd vl color hc hx),
      together_filter_iff ds labels (fun _ hc _ hx => block_head_color nd vr color' hc hx), together x y]
  have lengths := partition_length_congr cs ds cNodup dNodup cNonempty dNonempty together
  have counts := partition_length_congr (cs.filter p) (ds.filter p)
    (filtered_flatten_nodup cs cNodup p) (filtered_flatten_nodup ds dNodup p)
    (fun c hc => cNonempty c (List.mem_filter.mp hc).1)
    (fun d hd => dNonempty d (List.mem_filter.mp hd).1) filterTogether
  change totalWeight cs labels = totalWeight ds labels
  rw [totalWeight_eq_count, totalWeight_eq_count, lengths]
  simp only [List.countP_eq_length_filter]
  rw [show (cs.filter p).length = (ds.filter p).length from counts]

/-- A projection inducing a bijection of connected components preserves their total weight. -/
theorem totalWeight_projection (xs ys : List Vertex) (es fs : List Edge)
    (nx : xs.Nodup) (ny : ys.Nodup)
    (ex : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs) (ey : ∀ e ∈ fs, e.1 ∈ ys ∧ e.2 ∈ ys)
    (f : Vertex → Vertex) (maps : ∀ x ∈ xs, f x ∈ ys)
    (onto : ∀ y ∈ ys, ∃ x ∈ xs, f x = y)
    (rel : ∀ x ∈ xs, ∀ y ∈ xs, Connected es x y ↔ Connected fs (f x) (f y))
    (labels targetColor : Vertex → Bool) (targetConstant : Coloring fs targetColor)
    (colors : ∀ x ∈ xs, labels x = targetColor (f x)) :
    totalWeight (componentsOf xs es) labels = totalWeight (componentsOf ys fs) targetColor := by
  classical
  let cs := componentsOf xs es
  let ds := componentsOf ys fs
  let head (c : List Vertex) := c.headD (0,0)
  have vx := componentsOf_flatten xs es
  have vy := componentsOf_flatten ys fs
  have cx := vx.nodup_iff.mpr nx
  have cy := vy.nodup_iff.mpr ny
  have grid {c : List Vertex} (hc : c ∈ cs) {x : Vertex} (hx : x ∈ c) : x ∈ xs :=
    vx.mem_iff.mp (List.mem_flatten.mpr ⟨c,hc,hx⟩)
  have existsImage (c : List Vertex) (hc : c ∈ cs) : ∃ d ∈ ds, f (head c) ∈ d :=
    List.mem_flatten.mp (vy.mem_iff.mpr (maps _ (grid hc (block_head_mem (componentsOf_nonempty ex _ hc)))))
  let image (c : List Vertex) : List Vertex := if hc : c ∈ cs then (existsImage c hc).choose else []
  have image_mem {c : List Vertex} (hc : c ∈ cs) : image c ∈ ds ∧ f (head c) ∈ image c := by
    simp only [image, dite_eq_left hc]
    exact (existsImage c hc).choose_spec
  have sourceConnection {c : List Vertex} (hc : c ∈ cs) {x : Vertex} (hx : x ∈ c) :
      Connected es (head c) x :=
    (together_fold_iff_connected es xs nx ex (grid hc (block_head_mem (componentsOf_nonempty ex _ hc)))).mp
      ⟨c,hc,block_head_mem (componentsOf_nonempty ex _ hc),hx⟩
  have image_inj {a b : List Vertex} (ha : a ∈ cs) (hb : b ∈ cs) (eq : image a = image b) : a = b := by
    have aHead := block_head_mem (componentsOf_nonempty ex _ ha)
    have bHead := block_head_mem (componentsOf_nonempty ex _ hb)
    have ga := grid ha aHead
    have gb := grid hb bHead
    have path := (together_fold_iff_connected fs ys ny ey (maps _ ga)).mp
      ⟨image a,(image_mem ha).1,(image_mem ha).2,eq.symm ▸ (image_mem hb).2⟩
    obtain ⟨c,hc,hac,hbc⟩ := (together_fold_iff_connected es xs nx ex ga).mpr ((rel _ ga _ gb).mpr path)
    exact (component_eq_of_mem _ cx ha hc aHead hac).trans (component_eq_of_mem _ cx hc hb hbc bHead)
  have nodup : (cs.map image).Nodup := by
    apply List.pairwise_map.mpr
    exact (blocks_nodup_of_flatten cs cx (componentsOf_nonempty ex)).imp_of_mem
      (fun ha hb ne eq => ne (image_inj ha hb eq))
  have perm : (cs.map image).Perm ds := by
    apply (List.perm_ext_iff_of_nodup nodup (blocks_nodup_of_flatten ds cy (componentsOf_nonempty ey))).mpr
    intro d
    constructor
    · rintro hd
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
      exact (image_mem hc).1
    · intro hd
      have dh := block_head_mem (componentsOf_nonempty ey _ hd)
      obtain ⟨x,hx,eq⟩ := onto (head d) (vy.mem_iff.mp (List.mem_flatten.mpr ⟨d,hd,dh⟩))
      obtain ⟨c,hc,hxc⟩ := List.mem_flatten.mp (vx.mem_iff.mpr hx)
      have ch := grid hc (block_head_mem (componentsOf_nonempty ex _ hc))
      have con := (rel _ ch _ hx).mp (sourceConnection hc hxc)
      obtain ⟨e,he,hce,hde⟩ := (together_fold_iff_connected fs ys ny ey (maps _ ch)).mpr con
      have he' : head d ∈ e := by rw [← eq]; exact hde
      exact List.mem_map.mpr ⟨c,hc,
        (component_eq_of_mem _ cy (image_mem hc).1 he (image_mem hc).2 hce).trans
          (component_eq_of_mem _ cy he hd he' dh)⟩
  have same (c : List Vertex) (hc : c ∈ cs) : blockWeight labels c = blockWeight targetColor (image c) := by
    have hg := grid hc (block_head_mem (componentsOf_nonempty ex _ hc))
    exact congrArg labelWeight ((colors _ hg).trans
      (block_head_color ny ey targetConstant (image_mem hc).1 (image_mem hc).2).symm)
  unfold totalWeight
  rw [List.map_congr_left same]
  simpa only [List.map_map, Function.comp_def, List.sum_eq_foldr] using
    (perm.map (blockWeight targetColor)).foldr_eq' (fun _ _ _ _ _ => by omega) 0

end Jones.Khovanov.ResolutionLabelDegree
