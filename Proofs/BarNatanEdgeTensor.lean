import Proofs.BarNatanBasisChange
import Proofs.BridgeCoarsening

/-! Factor the two basis changes through the shared colors of a saddle. -/

namespace Jones.Khovanov.BarNatanEdgeTensor

open ComponentGraph ChainBasis Linearization BarNatanLocalAlgebra ResolutionLabelDegree
open ResolutionComponents

abbrev Color := Vertex → Bool

private theorem sum_map' (xs : List α) (g : α → β) (f : β → Bool) :
    sum (xs.map g) f = sum xs (fun x => f (g x)) := by
  induction xs <;> simp_all

theorem sum_labelings_product (cs : Components) (f : List Vertex → Bool → Bool) :
    sum (labelings cs) (fun l => l.all (fun p => f p.1 p.2)) =
      cs.all (fun c => if c.contains mark then f c true else f c false ^^ f c true) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have branch (a : Bool) :
        sum ((labelings cs).map fun l => (c,a) :: l) (fun l => l.all (fun p => f p.1 p.2)) =
          (f c a && sum (labelings cs) (fun l => l.all (fun p => f p.1 p.2))) := by
      rw [sum_map']
      exact sum_and_left _ _ _
    by_cases h : c.contains mark = true
    · rw [labelings, ite_eq_left h, branch, ih, List.all_cons, ite_eq_left h]
    · rw [labelings, ite_eq_right h, sum_append, branch, branch, ih, List.all_cons, ite_eq_right h,
        Bool.and_xor_distrib_right]

def inFactor (c : List Vertex) (u : Color) (b : Bool) : Bool :=
  c.all fun x => changeBasis (u x) b

def outFactor (c : List Vertex) (u : Color) (b : Bool) : Bool :=
  c.all fun x => changeBasis b (u x)

def blockTerm (c : List Vertex) (u v : Color) (b : Bool) : Bool :=
  inFactor c u b && outFactor c v b

def factor (c : List Vertex) (u v : Color) : Bool :=
  blockTerm c u v false ^^ blockTerm c u v true

def kernel (cs : Components) (u v : Color) : Bool :=
  sum (labelings cs) (fun l => l.all (fun p => blockTerm p.1 u v p.2))

theorem kernel_factors (cs : Components) {u v : Color} (marked : u mark = true) :
    kernel cs u v = cs.all (fun c => factor c u v) := by
  unfold kernel
  rw [sum_labelings_product cs (fun c b => blockTerm c u v b)]
  apply congrArg (List.all cs)
  funext c
  by_cases h : c.contains mark = true
  · have off : blockTerm c u v false = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).1 mark (List.contains_iff_mem.mp h)
      simp [changeBasis,marked] at hh
    simp only [ite_eq_left h, factor, off, Bool.false_xor]
  · rw [ite_eq_right h]
    rfl

def ConstantOn (cs : Components) (l : Color) : Prop :=
  ∀ c ∈ cs, ∀ x ∈ c, ∀ y ∈ c, l x = l y

private theorem all_union {c a b : List Vertex} (union : ∀ x, x ∈ c ↔ x ∈ a ∨ x ∈ b)
    (test : Vertex → Bool) : c.all test = (a.all test && b.all test) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, Bool.and_eq_true, union]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun ⟨ha,hb⟩ x hx => hx.elim (ha x) (hb x)⟩

private theorem all_const {c : List Vertex} {x : Vertex} (hx : x ∈ c) (test : Vertex → Bool)
    (constant : ∀ y ∈ c, test y = test x) : c.all test = test x := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => List.all_eq_true.mp h x hx,
    fun h => List.all_eq_true.mpr (fun y hy => (constant y hy).trans h)⟩

private theorem inFactor_const {cs : Components} {u : Color} (h : ConstantOn cs u)
    {c : List Vertex} (hc : c ∈ cs) {x : Vertex} (hx : x ∈ c) (b : Bool) :
    inFactor c u b = changeBasis (u x) b :=
  all_const hx _ (fun y hy => congrArg (fun q => changeBasis q b) (h c hc y hy x hx))

private theorem outFactor_const {cs : Components} {u : Color} (h : ConstantOn cs u)
    {c : List Vertex} (hc : c ∈ cs) {x : Vertex} (hx : x ∈ c) (b : Bool) :
    outFactor c u b = changeBasis b (u x) :=
  all_const hx _ (fun y hy => congrArg (changeBasis b) (h c hc y hy x hx))

theorem factor_unchanged {cs ds : Components} {u v : Color}
    (hu : ConstantOn cs u) (hv : ConstantOn ds v)
    {c : List Vertex} (hc : c ∈ cs) (hd : c ∈ ds) {x : Vertex} (hx : x ∈ c) :
    factor c u v = (u x == v x) := by
  unfold factor blockTerm
  rw [inFactor_const hu hc hx, inFactor_const hu hc hx,
    outFactor_const hv hd hx, outFactor_const hv hd hx]
  exact changeBasis_squared _ _

private theorem factor_merge {fs cs : Components} {u v : Color}
    (hu : ConstantOn fs u) (hv : ConstantOn cs v)
    {fa fb joined : List Vertex} (hfa : fa ∈ fs) (hfb : fb ∈ fs) (hc : joined ∈ cs)
    {a b : Vertex} (ha : a ∈ fa) (hb : b ∈ fb)
    (union : ∀ x, x ∈ joined ↔ x ∈ fa ∨ x ∈ fb) :
    factor joined u v = merge (u a) (u b) (v a) := by
  have ha' := (union a).mpr (.inl ha)
  have f (x : Bool) : inFactor joined u x =
      (changeBasis (u a) x && changeBasis (u b) x) := by
    unfold inFactor
    rw [all_union union]
    exact congr (congrArg (· && ·) (inFactor_const hu hfa ha x)) (inFactor_const hu hfb hb x)
  simp only [factor, blockTerm, f, outFactor_const hv hc ha', merge]

private theorem factor_split {fs cs : Components} {u v : Color}
    (hu : ConstantOn cs u) (hv : ConstantOn fs v)
    {fa fb joined : List Vertex} (hfa : fa ∈ fs) (hfb : fb ∈ fs) (hc : joined ∈ cs)
    {a b : Vertex} (ha : a ∈ fa) (hb : b ∈ fb)
    (union : ∀ x, x ∈ joined ↔ x ∈ fa ∨ x ∈ fb) :
    factor joined u v = split (u a) (v a) (v b) := by
  have ha' := (union a).mpr (.inl ha)
  have f (x : Bool) : outFactor joined v x =
      (changeBasis x (v a) && changeBasis x (v b)) := by
    unfold outFactor
    rw [all_union union]
    exact congr (congrArg (· && ·) (outFactor_const hv hfa ha x)) (outFactor_const hv hfb hb x)
  simp only [factor, blockTerm, f, inFactor_const hu hc ha', split, Bool.and_assoc]

/-- Equality of vertex sets lets us use either circle order in the tensor
factor for an unchanged circle. -/
theorem constant_other {fs : Components} {l : Color} (constant : ConstantOn fs l)
    {c f : List Vertex} (member : f ∈ fs) (same : ∀ v, v ∈ c ↔ v ∈ f) :
    ∀ x ∈ c, ∀ y ∈ c, l x = l y :=
  fun x hx y hy => constant f member x ((same x).mp hx) y ((same y).mp hy)

private theorem all_unchanged {cs : Components} {u v : Color} {joined : List Vertex}
    (ne : ∀ c ∈ cs, c ≠ joined → c ≠ [])
    (constU : ∀ c ∈ cs, c ≠ joined → ∀ x ∈ c,∀ y ∈ c,u x=u y)
    (constV : ∀ c ∈ cs, c ≠ joined → ∀ x ∈ c,∀ y ∈ c,v x=v y)
    {c : List Vertex} (hc : c ∈ cs) (off : c ≠ joined) :
    factor c u v = true ↔ ∀ x ∈ c, u x = v x := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil c (ne c hc off)
  have cu : ConstantOn [c] u := by
    intro d hd
    have eq := List.mem_singleton.mp hd
    simpa only [eq] using constU c hc off
  have cv : ConstantOn [c] v := by
    intro d hd
    have eq := List.mem_singleton.mp hd
    simpa only [eq] using constV c hc off
  rw [factor_unchanged cu cv (.head _) (.head _) hx, beq_iff_eq]
  exact ⟨fun e y hy => (constU c hc off y hy x hx).trans
    (e.trans (constV c hc off y hy x hx).symm), fun h => h x hx⟩

/-- On every coarse circle outside the saddle support, the two monomial
labels agree. The saddle circle is the unique coarse circle containing `a`. -/
def Unchanged (cs : Components) (a : Vertex) (u v : Color) : Prop :=
  ∀ c ∈ cs, a ∉ c → ∀ x ∈ c, u x = v x

private theorem kernel_parts {cs : Components} {u v : Color} {a : Vertex}
    (marked : u mark = true) (nd : cs.flatten.Nodup) {joined : List Vertex}
    (hc : joined ∈ cs) (ha : a ∈ joined) (value : Bool)
    (atSaddle : factor joined u v = value)
    (outside : ∀ c ∈ cs, c ≠ joined →
      (factor c u v = true ↔ ∀ x ∈ c, u x = v x)) :
    kernel cs u v = true ↔ value = true ∧ Unchanged cs a u v := by
  rw [kernel_factors cs marked, List.all_eq_true]
  constructor
  · intro valid
    refine ⟨atSaddle ▸ valid joined hc, ?_⟩
    intro c hmem off
    have ne : c ≠ joined := fun eq => off (eq ▸ ha)
    exact (outside c hmem ne).mp (valid c hmem)
  · rintro ⟨valid, unchanged⟩ c hmem
    by_cases eq : c = joined
    · rw [eq, atSaddle, valid]
    · have off : a ∉ c := fun hm => eq (component_eq_of_mem cs nd hmem hc hm ha)
      exact (outside c hmem eq).mpr (unchanged c hmem off)

theorem kernel_merge_iff {fs cs : Components} {a b : Vertex} {u v : Color}
    (join : Bridge.HasSingleJoin fs cs a b) (nd : cs.flatten.Nodup)
    (nonempty : ∀ c ∈ cs, c ≠ []) (hu : ConstantOn fs u) (hv : ConstantOn cs v)
    (marked : u mark = true) :
    kernel cs u v = true ↔ merge (u a) (u b) (v a) = true ∧ Unchanged cs a u v := by
  obtain ⟨fa,hfa,fb,hfb,joined,hc,ha,hb,_,union,_,_,other⟩ := join
  refine kernel_parts marked nd hc ((union a).mpr (.inl ha)) _
    (factor_merge hu hv hfa hfb hc ha hb union) ?_
  apply all_unchanged (fun c hm _ => nonempty c hm)
  · intro c hm ne
    obtain ⟨f,hf,same,_⟩ := other c hm ne
    exact constant_other hu hf same
  · exact fun c hm _ => hv c hm

theorem kernel_split_iff {fs cs : Components} {a b : Vertex} {u v : Color}
    (join : Bridge.HasSingleJoin fs cs a b) (nd : cs.flatten.Nodup)
    (nonempty : ∀ c ∈ cs, c ≠ []) (hu : ConstantOn cs u) (hv : ConstantOn fs v)
    (marked : u mark = true) :
    kernel cs u v = true ↔ split (u a) (v a) (v b) = true ∧ Unchanged cs a u v := by
  obtain ⟨fa,hfa,fb,hfb,joined,hc,ha,hb,_,union,_,_,other⟩ := join
  refine kernel_parts marked nd hc ((union a).mpr (.inl ha)) _
    (factor_split hu hv hfa hfb hc ha hb union) ?_
  apply all_unchanged (fun c hm _ => nonempty c hm)
  · exact fun c hm _ => hu c hm
  · intro c hm ne
    obtain ⟨f,hf,same,_⟩ := other c hm ne
    exact constant_other hv hf same

theorem vertexColor_constantOn {n : Nat} (rows : ResolvedRows n) {l : Labeling}
    (hl : l ∈ labelings (closedComponents rows)) :
    ConstantOn (closedComponents rows) (vertexColor l) := by
  intro c hc x hx y hy
  have projection := ((mem_labelings_iff _ _).mp hl).1
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (projection ▸ hc)
  exact (vertexColor_of_circle rows hl hp hx).trans (vertexColor_of_circle rows hl hp hy).symm

theorem coefficient_readColor (cs : Components) (u v : Color) :
    BarNatanBasisChange.coefficient (readColor cs u) (readColor cs v) =
      cs.all (fun c => changeBasis (u (c.headD mark)) (v (c.headD mark))) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [readColor, List.map_cons, BarNatanBasisChange.coefficient, beq_self_eq_true,
      Bool.true_and, List.all_cons]
    exact congrArg (fun tail => changeBasis (u (c.headD mark)) (v (c.headD mark)) && tail) ih

theorem coefficient_eq_true_iff {n : Nat} (rows : ResolvedRows n) {s t : Labeling}
    (hs : s ∈ labelings (closedComponents rows)) (ht : t ∈ labelings (closedComponents rows)) :
    BarNatanBasisChange.coefficient s t = true ↔
      ∀ x, changeBasis (vertexColor s x) (vertexColor t x) = true := by
  have h (c : List Vertex) (hc : c ∈ closedComponents rows) : c.headD mark ∈ c := by
    have nonempty := closedComponents_nonempty hc
    cases c <;> simp_all
  have eq : BarNatanBasisChange.coefficient s t = _ :=
    (congr (congrArg BarNatanBasisChange.coefficient (readColor_vertexColor rows hs))
      (readColor_vertexColor rows ht)).symm.trans (coefficient_readColor _ _ _)
  rw [eq, List.all_eq_true]
  refine ⟨fun valid x => ?_, fun valid c _ => valid (c.headD mark)⟩
  by_cases hx : x ∈ closedVertices n rows.length
  · obtain ⟨c,hc,hm,_⟩ := closedComponents_unique_block rows hx
    rw [vertexColor_constantOn rows hs c hc x hm _ (h c hc),
      vertexColor_constantOn rows ht c hc x hm _ (h c hc)]
    exact valid c hc
  · rw [vertexColor_outside rows hs hx, vertexColor_outside rows ht hx]
    rfl

theorem term_eq_true_iff {n : Nat} (rows : ResolvedRows n) {l : Labeling} {u v : Color}
    (hl : l ∈ labelings (closedComponents rows))
    (padding : ∀ x ∉ closedVertices n rows.length, u x = false ∧ v x = false) :
    l.all (fun p => blockTerm p.1 u v p.2) = true ↔
      (∀ x, changeBasis (u x) (vertexColor l x) = true) ∧
      (∀ x, changeBasis (vertexColor l x) (v x) = true) := by
  have projection := ((mem_labelings_iff _ _).mp hl).1
  rw [List.all_eq_true]
  constructor
  · intro test
    have both (x : Vertex) : changeBasis (u x) (vertexColor l x) = true ∧
        changeBasis (vertexColor l x) (v x) = true := by
      by_cases hx : x ∈ closedVertices n rows.length
      · obtain ⟨c,hc,hm,_⟩ := closedComponents_unique_block rows hx
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (projection ▸ hc)
        obtain ⟨hin,hout⟩ := Bool.and_eq_true_iff.mp (test p hp)
        rw [vertexColor_of_circle rows hl hp hm]
        exact ⟨List.all_eq_true.mp hin x hm, List.all_eq_true.mp hout x hm⟩
      · rw [(padding x hx).1, (padding x hx).2, vertexColor_outside rows hl hx]
        exact ⟨rfl,rfl⟩
    exact ⟨fun x => (both x).1, fun x => (both x).2⟩
  · rintro ⟨hin,hout⟩ p hp
    apply Bool.and_eq_true_iff.mpr
    constructor <;> apply List.all_eq_true.mpr <;> intro x hx
    · simpa only [vertexColor_of_circle rows hl hp hx] using hin x
    · simpa only [vertexColor_of_circle rows hl hp hx] using hout x

private theorem constantOn_coloring {n : Nat} {rows : ResolvedRows n} {u : Color}
    (h : ConstantOn (closedComponents rows) u) {x y : Vertex}
    (path : Connected (closedEdges rows) x y) : u x = u y := by
  induction path with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | edge he =>
    obtain ⟨c,hc,hx,hy⟩ :=
      (closedComponents_connected rows (closedEdges_endpoints he).1).mpr (.edge he)
    exact h c hc _ hx _ hy

private theorem constantOn_finer {fs cs : Components} {a b : Vertex} {u : Color}
    (join : Bridge.HasSingleJoin fs cs a b) (h : ConstantOn cs u) : ConstantOn fs u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,parent,_⟩ := join
  intro f hf x hx y hy
  obtain ⟨c,hc,sub,_⟩ := parent f hf
  exact h c hc x (sub hx) y (sub hy)

/-- Every reduced coloring of the coarse resolution has a unique reduced
labeling on the fine resolution with the same vertex colors. -/
theorem readColor_finer {n : Nat} {fine coarse : ResolvedRows n} {a b : Vertex}
    (join : Bridge.HasSingleJoin (closedComponents fine) (closedComponents coarse) a b)
    (len : fine.length = coarse.length) {l : Labeling} (hl : l ∈ labelings (closedComponents coarse)) :
    let m := readColor (closedComponents fine) (vertexColor l)
    m ∈ labelings (closedComponents fine) ∧ vertexColor m = vertexColor l := by
  have c := constantOn_finer join (vertexColor_constantOn coarse hl)
  have connected : ∀ {x y}, Connected (closedEdges fine) x y → vertexColor l x = vertexColor l y :=
    constantOn_coloring c
  exact ⟨readColor_mem fine connected (vertexColor_mark coarse hl),
    vertexColor_readColor fine connected (vertexColor_mark coarse hl)
      (fun x hx => vertexColor_outside coarse hl (by simpa only [len] using hx))⟩

/-- Sum of the two monomial-to-idempotent matrix coefficients over all
compatible idempotent labelings in the merge direction. -/
theorem kernel_merge_coefficients {n : Nat} {fine coarse : ResolvedRows n} {a b : Vertex}
    (join : Bridge.HasSingleJoin (closedComponents fine) (closedComponents coarse) a b)
    (len : fine.length = coarse.length) {s t : Labeling}
    (hs : s ∈ labelings (closedComponents fine)) (ht : t ∈ labelings (closedComponents coarse)) :
    kernel (closedComponents coarse) (vertexColor s) (vertexColor t) =
      sum (labelings (closedComponents coarse)) (fun l =>
        BarNatanBasisChange.coefficient s (readColor (closedComponents fine) (vertexColor l)) &&
        BarNatanBasisChange.coefficient l t) := by
  apply sum_congr
  intro l hl
  obtain ⟨hm,color⟩ := readColor_finer join len hl
  apply Bool.eq_iff_iff.mpr
  rw [term_eq_true_iff coarse hl (fun x hx => ⟨
    vertexColor_outside fine hs (by simpa only [len] using hx), vertexColor_outside coarse ht hx⟩),
    Bool.and_eq_true, coefficient_eq_true_iff fine hs hm, coefficient_eq_true_iff coarse hl ht, color]

/-- Sum of the two matrix coefficients over compatible idempotent labelings
in the split direction. -/
theorem kernel_split_coefficients {n : Nat} {fine coarse : ResolvedRows n} {a b : Vertex}
    (join : Bridge.HasSingleJoin (closedComponents fine) (closedComponents coarse) a b)
    (len : fine.length = coarse.length) {s t : Labeling}
    (hs : s ∈ labelings (closedComponents coarse)) (ht : t ∈ labelings (closedComponents fine)) :
    kernel (closedComponents coarse) (vertexColor s) (vertexColor t) =
      sum (labelings (closedComponents coarse)) (fun l =>
        BarNatanBasisChange.coefficient s l &&
        BarNatanBasisChange.coefficient (readColor (closedComponents fine) (vertexColor l)) t) := by
  apply sum_congr
  intro l hl
  obtain ⟨hm,color⟩ := readColor_finer join len hl
  apply Bool.eq_iff_iff.mpr
  rw [term_eq_true_iff coarse hl (fun x hx => ⟨vertexColor_outside coarse hs hx,
    vertexColor_outside fine ht (by simpa only [len] using hx)⟩),
    Bool.and_eq_true, coefficient_eq_true_iff coarse hs hl, coefficient_eq_true_iff fine hm ht, color]

end Jones.Khovanov.BarNatanEdgeTensor
