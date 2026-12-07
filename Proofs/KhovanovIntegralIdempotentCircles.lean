import Proofs.KhovanovIntegralIdempotents

namespace Jones.Khovanov.IntegralIdempotents

open ComponentGraph ResolutionComponents ChainBasis

theorem circle_head_mem {rows : ResolvedRows n} {c : List Vertex} (hc : c ∈ closedComponents rows) :
    c.headD mark ∈ c := by
  have nonempty := closedComponents_nonempty hc
  cases c <;> simp_all

def toggleCircle (c : List Vertex) (l : Labeling) : Labeling :=
  l.map fun p => (p.1, if p.1 = c then !p.2 else p.2)

theorem toggleCircle_twice (c : List Vertex) (l : Labeling) : toggleCircle c (toggleCircle c l) = l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨d,a⟩
    simp only [toggleCircle, List.map_cons] at ih ⊢
    by_cases h : d = c <;> simp only [h, ite_true, ite_false, Bool.not_not, ih]

theorem toggleCircle_mem {cs : Components} {c : List Vertex} {l : Labeling}
    (unmarked : mark ∉ c) (hl : l ∈ labelings cs) : toggleCircle c l ∈ labelings cs := by
  obtain ⟨circles,marked⟩ := (mem_labelings_iff cs l).mp hl
  refine (mem_labelings_iff _ _).mpr ⟨?_,?_⟩
  · simpa only [toggleCircle, List.map_map, Function.comp_def] using circles
  · intro p hp hasMark
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have other : q.1 ≠ c := fun eq => unmarked (eq ▸ hasMark)
    exact (ite_eq_right other).trans (marked q hq hasMark)

theorem vertexColor_toggleCircle (rows : ResolvedRows n) {c : List Vertex} {l : Labeling}
    (hc : c ∈ closedComponents rows) (hl : l ∈ labelings (closedComponents rows)) (x : Vertex) :
    vertexColor (toggleCircle c l) x = if x ∈ c then !(vertexColor l x) else vertexColor l x := by
  have projects : (toggleCircle c l).map Prod.fst = closedComponents rows := by
    simpa only [toggleCircle, List.map_map, Function.comp_def] using ((mem_labelings_iff _ _).mp hl).1
  have grid := closedComponents_flatten_perm rows
  by_cases onGrid : x ∈ closedVertices n rows.length
  · obtain ⟨d,hd,xd,_⟩ := closedComponents_unique_block rows onGrid
    have projection := ((mem_labelings_iff _ _).mp hl).1
    obtain ⟨⟨d',a⟩,hp,eq⟩ := List.mem_map.mp (projection ▸ hd)
    change d' = d at eq
    subst d'
    have toggled : (d, if d = c then !a else a) ∈ toggleCircle c l := List.mem_map_of_mem hp
    rw [vertexColor_of_circle_of_projection rows projects toggled xd,
      vertexColor_of_circle rows hl hp xd]
    by_cases hit : x ∈ c
    · have eq := component_eq_of_mem _ (grid.nodup_iff.mpr (closedVertices_nodup _ _)) hd hc xd hit
      simp only [hit, eq, ite_true]
    · have ne : d ≠ c := fun eq => hit (eq ▸ xd)
      simp only [hit, ne, ite_false]
  · have off : x ∉ c := fun hit => onGrid (grid.mem_iff.mp (List.mem_flatten.mpr ⟨c,hc,hit⟩))
    rw [ite_eq_right off, vertexColor_outside rows hl onGrid]
    apply Bool.eq_false_iff.mpr
    intro on
    obtain ⟨p,hp,h⟩ := List.any_eq_true.mp on
    have hx : x ∈ p.1 := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1
    exact onGrid (grid.mem_iff.mp (List.mem_flatten.mpr ⟨p.1,projects ▸ List.mem_map_of_mem hp,hx⟩))

/-- Antisymmetry under a change of one unmarked circle label cancels
the sum over all reduced labelings of a resolution. -/
theorem sum_labelings_eq_zero_of_toggle {cs : Components} {c : List Vertex} (unmarked : mark ∉ c)
    (f : Labeling → Int) (cancel : ∀ l ∈ labelings cs, f (toggleCircle c l) = -f l) :
    ((labelings cs).map f).sum = 0 := by
  have perm : ((labelings cs).map (toggleCircle c)).Perm (labelings cs) := by
    apply (List.perm_ext_iff_of_nodup ?_ (labelings_nodup cs)).mpr
    · intro l
      constructor
      · rintro member
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp member
        exact toggleCircle_mem unmarked hr
      · intro member
        exact List.mem_map.mpr ⟨toggleCircle c l,toggleCircle_mem unmarked member,toggleCircle_twice c l⟩
    · apply List.pairwise_map.mpr
      exact (labelings_nodup cs).imp (fun ne eq => ne (by simpa only [toggleCircle_twice] using congrArg (toggleCircle c) eq))
  have equal : ((labelings cs).map (fun l => f (toggleCircle c l))).sum = ((labelings cs).map f).sum := by
    simpa only [List.sum_eq_foldr, List.map_map, Function.comp_def] using
      (perm.map f).foldr_eq' (fun a _ b _ d => by omega) (init := 0)
  rw [List.map_congr_left cancel] at equal
  have negsum (l : List Labeling) : (l.map (fun x => -f x)).sum = -(l.map f).sum := by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [negsum] at equal
  omega

private theorem product_update {α : Type} (ls : List α) (nd : ls.Nodup) {c : α} (member : c ∈ ls)
    (f g : α → Int) (factor : Int) (atC : f c = factor * g c)
    (offC : ∀ d ∈ ls, d ≠ c → f d = g d) :
    (ls.map f).prod = factor * (ls.map g).prod := by
  induction ls with
  | nil => simp at member
  | cons d ls ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    obtain ⟨away,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp member with rfl | inTail
    · rw [atC, Int.mul_assoc]
      have same := List.map_congr_left (fun q hq => offC q (List.mem_cons_of_mem _ hq) (fun eq => away (eq ▸ hq)))
      rw [same]
    · rw [offC d List.mem_cons_self (fun eq => away (eq.symm ▸ inTail)),
        ih tail inTail (fun q hq => offC q (List.mem_cons_of_mem _ hq))]
      ac_rfl

/-- Expanding the label 1 − X changes sign when the monomial label
on that same circle is toggled. -/
theorem tensor_to_toggle (rows : ResolvedRows n) {c : List Vertex} (hc : c ∈ closedComponents rows)
    {l : Labeling} (hl : l ∈ labelings (closedComponents rows)) {u : Vertex → Bool}
    (zero : u (c.headD mark) = false) :
    tensor toMonomial (closedComponents rows) u (vertexColor (toggleCircle c l)) =
      -tensor toMonomial (closedComponents rows) u (vertexColor l) := by
  unfold tensor
  rw [← Int.neg_one_mul]
  apply product_update _ (closedComponents_nodup rows) hc
  · have head := circle_head_mem hc
    rw [vertexColor_toggleCircle rows hc hl, ite_eq_left head, zero]
    cases vertexColor l (c.headD mark) <;> decide
  · intro d hd ne
    have head := circle_head_mem hd
    have outside : d.headD mark ∉ c := fun h => ne (component_eq_of_mem _
      ((closedComponents_flatten_perm rows).nodup_iff.mpr (closedVertices_nodup _ _)) hd hc head h)
    rw [vertexColor_toggleCircle rows hc hl, ite_eq_right outside]

/-- The X idempotent coordinate of either monomial label is one. -/
theorem tensor_from_toggle (rows : ResolvedRows n) {c : List Vertex} (hc : c ∈ closedComponents rows)
    {l : Labeling} (hl : l ∈ labelings (closedComponents rows)) {u : Vertex → Bool}
    (one : u (c.headD mark) = true) :
    tensor fromMonomial (closedComponents rows) (vertexColor (toggleCircle c l)) u =
      tensor fromMonomial (closedComponents rows) (vertexColor l) u := by
  unfold tensor
  apply congrArg List.prod
  apply List.map_congr_left
  intro d hd
  by_cases eq : d = c
  · subst d
    simp only [one, fromMonomial, Bool.or_true, ite_true]
  · have head := circle_head_mem hd
    have outside : d.headD mark ∉ c := fun h => eq (component_eq_of_mem _
      ((closedComponents_flatten_perm rows).nodup_iff.mpr (closedVertices_nodup _ _)) hd hc head h)
    rw [vertexColor_toggleCircle rows hc hl, ite_eq_right outside]

theorem tensor_factor_ne_zero (rows : ResolvedRows n) {s t : Labeling}
    (hs : s ∈ labelings (closedComponents rows)) (ht : t ∈ labelings (closedComponents rows))
    (matrix : Bool → Bool → Int) {c : List Vertex} (hc : c ∈ closedComponents rows) {x : Vertex} (hx : x ∈ c)
    (nonzero : tensor matrix (closedComponents rows) (vertexColor s) (vertexColor t) ≠ 0) :
    matrix (vertexColor s x) (vertexColor t x) ≠ 0 := by
  intro off
  apply nonzero
  unfold tensor
  have zero : matrix (vertexColor s (c.headD mark)) (vertexColor t (c.headD mark)) = 0 := by
    rw [BarNatanEdgeTensor.vertexColor_constantOn rows hs c hc _ (circle_head_mem hc) x hx,
      BarNatanEdgeTensor.vertexColor_constantOn rows ht c hc _ (circle_head_mem hc) x hx, off]
  have member : (0 : Int) ∈ (closedComponents rows).map
      (fun d => matrix (vertexColor s (d.headD mark)) (vertexColor t (d.headD mark))) := List.mem_map.mpr ⟨c,hc,zero⟩
  generalize (closedComponents rows).map
    (fun d => matrix (vertexColor s (d.headD mark)) (vertexColor t (d.headD mark))) = factors at member ⊢
  induction factors with
  | nil => simp at member
  | cons a rest ih =>
    rcases List.mem_cons.mp member with rfl | h
    · simp
    · simp [ih h]

/-- Sum a signed merge on the fine labeling list. Terms cancel in
pairs that toggle the circle carrying the idempotent 1 − X. The other
incident circle carries X. The passive test is constant on each pair. -/
theorem merge_mixed_resolution_sum (fine : ResolvedRows n) {seed : Labeling}
    (valid : seed ∈ labelings (closedComponents fine))
    {a b : Vertex} {ca cb : List Vertex} (ha : ca ∈ closedComponents fine) (hb : cb ∈ closedComponents fine)
    (inA : a ∈ ca) (inB : b ∈ cb) (neg : vertexColor seed a = false) (pos : vertexColor seed b = true)
    (target : Bool) (keep : Labeling → Int)
    (keepToggle : ∀ l ∈ labelings (closedComponents fine), keep (toggleCircle ca l) = keep l) :
    ((labelings (closedComponents fine)).map fun l =>
      tensor toMonomial (closedComponents fine) (vertexColor seed) (vertexColor l) *
        (keep l * merge (vertexColor l a) (vertexColor l b) target)).sum = 0 := by
  have atHead := (BarNatanEdgeTensor.vertexColor_constantOn fine valid ca ha _ (circle_head_mem ha) a inA).trans neg
  have unmarked : mark ∉ ca := by
    intro hm
    have same := BarNatanEdgeTensor.vertexColor_constantOn fine valid ca ha a inA mark hm
    rw [neg, vertexColor_mark fine valid] at same
    contradiction
  have outside : b ∉ ca := by
    intro hm
    have same := BarNatanEdgeTensor.vertexColor_constantOn fine valid ca ha a inA b hm
    rw [neg, pos] at same
    contradiction
  apply sum_labelings_eq_zero_of_toggle unmarked
  intro l hl
  rw [tensor_to_toggle fine ha hl atHead, keepToggle l hl,
    vertexColor_toggleCircle fine ha hl a, vertexColor_toggleCircle fine ha hl b,
    ite_eq_left inA, ite_eq_right outside, Int.neg_mul]
  by_cases zero : tensor toMonomial (closedComponents fine) (vertexColor seed) (vertexColor l) = 0
  · simp [zero]
  · have term := tensor_factor_ne_zero fine valid hl _ hb inB zero
    rw [pos] at term
    have high : vertexColor l b = true := by simpa [toMonomial] using term
    rw [high, merge_twist (!vertexColor l a) true, merge_twist (vertexColor l a) true, merge_toggle]

/-- Sum the signed split into the fine labeling list. Taking the two
different idempotent coordinates kills the split. If the X circle is
marked, the input circle is marked too and its monomial label is X. -/
theorem split_mixed_resolution_sum (fine : ResolvedRows n) {seed : Labeling}
    (valid : seed ∈ labelings (closedComponents fine))
    {a b : Vertex} {ca cb : List Vertex} (ha : ca ∈ closedComponents fine) (hb : cb ∈ closedComponents fine)
    (inA : a ∈ ca) (inB : b ∈ cb) (neg : vertexColor seed a = false) (pos : vertexColor seed b = true)
    (input : Bool) (markedInput : mark ∈ cb → input = true) (keep : Labeling → Int)
    (keepToggle : ∀ l ∈ labelings (closedComponents fine), keep (toggleCircle cb l) = keep l) :
    ((labelings (closedComponents fine)).map fun l =>
      tensor fromMonomial (closedComponents fine) (vertexColor l) (vertexColor seed) *
        (keep l * split input (vertexColor l a) (vertexColor l b))).sum = 0 := by
  have atHead := (BarNatanEdgeTensor.vertexColor_constantOn fine valid cb hb _ (circle_head_mem hb) b inB).trans pos
  have outside : a ∉ cb := by
    intro hm
    have same := BarNatanEdgeTensor.vertexColor_constantOn fine valid cb hb a hm b inB
    rw [neg, pos] at same
    contradiction
  have low (l : Labeling) (hl : l ∈ labelings (closedComponents fine))
      (nonzero : tensor fromMonomial (closedComponents fine) (vertexColor l) (vertexColor seed) ≠ 0) :
      vertexColor l a = false := by
    have term := tensor_factor_ne_zero fine hl valid _ ha inA nonzero
    rw [neg] at term
    simpa [fromMonomial] using term
  by_cases marked : mark ∈ cb
  · have off (l : Labeling) (hl : l ∈ labelings (closedComponents fine)) :
        tensor fromMonomial (closedComponents fine) (vertexColor l) (vertexColor seed) *
          (keep l * split input (vertexColor l a) (vertexColor l b)) = 0 := by
      by_cases zero : tensor fromMonomial (closedComponents fine) (vertexColor l) (vertexColor seed) = 0
      · simp [zero]
      · rw [markedInput marked, low l hl zero]
        have localZero (b : Bool) : split true false b = 0 := by cases b <;> decide
        rw [localZero, Int.mul_zero, Int.mul_zero]
    rw [List.map_congr_left off, UnreducedCube.sum_const_zero]
  · apply sum_labelings_eq_zero_of_toggle marked
    intro l hl
    rw [tensor_from_toggle fine hb hl atHead, keepToggle l hl,
      vertexColor_toggleCircle fine hb hl a, vertexColor_toggleCircle fine hb hl b,
      ite_eq_right outside, ite_eq_left inB]
    by_cases zero : tensor fromMonomial (closedComponents fine) (vertexColor l) (vertexColor seed) = 0
    · simp [zero]
    · rw [low l hl zero, split_toggle, Int.mul_neg, Int.mul_neg]

end Jones.Khovanov.IntegralIdempotents
