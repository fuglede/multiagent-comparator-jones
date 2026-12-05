import Proofs.BarNatanEdgeTensor
import Proofs.BarNatanConcreteSaddles

/-! Compare the deformed saddle in the monomial basis with the reduced saddle. -/

namespace Jones.Khovanov.BarNatanSaddleComparison

open ComponentGraph ChainBasis Linearization ResolutionComponents ResolutionLabelDegree
open BarNatanLocalAlgebra BarNatanEdgeTensor SaddleEnumeration
open SmoothingOrientation BraidSaddleConnectivity
open BarNatanConcreteSaddles (deformedRule)

private theorem flatten_nodup (rows : ResolvedRows n) : (closedComponents rows).flatten.Nodup :=
  (closedComponents_flatten_perm rows).nodup_iff.mpr (closedVertices_nodup _ _)

private theorem mem_grid {rows : ResolvedRows n} {c : List Vertex}
    (hc : c ∈ closedComponents rows) {x : Vertex} (hx : x ∈ c) :
    x ∈ closedVertices n rows.length :=
  (closedComponents_flatten_perm rows).mem_iff.mp (List.mem_flatten.mpr ⟨c, hc, hx⟩)

private theorem sameCircle_iff_mem {rows : ResolvedRows n} {c : List Vertex}
    (hc : c ∈ closedComponents rows) {a : Vertex} (ha : a ∈ c) (x : Vertex) :
    sameCircle rows a x = true ↔ x ∈ c := by
  simp only [sameCircle, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem]
  exact ⟨fun ⟨d,hd,had,hxd⟩ => component_eq_of_mem _ (flatten_nodup rows) hd hc had ha ▸ hxd,
    fun hx => ⟨c,hc,ha,hx⟩⟩

private theorem keep_iff {before coarse : ResolvedRows n} {joined : List Vertex}
    {a b : Vertex} {u v : Color} (len : before.length = coarse.length)
    (hc : joined ∈ closedComponents coarse) (ha : a ∈ joined)
    (support : ∀ x, x ∈ joined ↔ sameCircle before a x = true ∨ sameCircle before b x = true) :
    (closedVertices n before.length).all (fun x =>
      sameCircle before a x || sameCircle before b x || (u x == v x)) = true ↔
      Unchanged (closedComponents coarse) a u v := by
  rw [List.all_eq_true]
  constructor
  · intro test c hm off x hx
    have outside : x ∉ joined := fun h => off (component_eq_of_mem _ (flatten_nodup coarse) hc hm h hx ▸ ha)
    have hxGrid : x ∈ closedVertices n before.length := len ▸ mem_grid hm hx
    have h := test x hxGrid
    simp only [Bool.or_eq_true, ← support, outside, false_or, beq_iff_eq] at h
    exact h
  · intro keep x hx
    simp only [Bool.or_eq_true, ← support, beq_iff_eq]
    by_cases hm : x ∈ joined
    · exact .inl hm
    · obtain ⟨c, hc', hx', _⟩ := closedComponents_unique_block coarse (len ▸ hx)
      have off : a ∉ c := fun h => hm (component_eq_of_mem _ (flatten_nodup coarse) hc' hc h ha ▸ hx')
      exact .inr (keep c hc' off x hx')

private theorem compare_merge {fine coarse : ResolvedRows n} {a b : Vertex} {s t : Labeling}
    (join : Bridge.HasSingleJoin (closedComponents fine) (closedComponents coarse) a b)
    (len : fine.length = coarse.length)
    (hs : s ∈ labelings (closedComponents fine)) (ht : t ∈ labelings (closedComponents coarse)) :
    kernel (closedComponents coarse) (vertexColor s) (vertexColor t) =
      allowedWith deformedRule fine a b (vertexColor s) (vertexColor t) := by
  have rule := kernel_merge_iff join (flatten_nodup coarse)
    (fun _ => closedComponents_nonempty) (vertexColor_constantOn fine hs)
    (vertexColor_constantOn coarse ht) (vertexColor_mark fine hs)
  obtain ⟨fa,hfa,fb,hfb,joined,hc,ha,hb,ne,union,_,_,_⟩ := join
  have ha' := (union a).mpr (.inl ha)
  have apart : sameCircle fine a b = false := Bool.eq_false_iff.mpr fun h =>
    ne (component_eq_of_mem _ (flatten_nodup fine) hfa hfb ((sameCircle_iff_mem hfa ha _).mp h) hb)
  have support x : x ∈ joined ↔ sameCircle fine a x = true ∨ sameCircle fine b x = true := by
    rw [sameCircle_iff_mem hfa ha, sameCircle_iff_mem hfb hb, union]
  simp only [allowedWith, deformedRule, apart, Bool.false_eq_true, ite_false]
  exact Bool.eq_iff_iff.mpr (rule.trans (by rw [Bool.and_eq_true, keep_iff len hc ha' support]))

private theorem compare_split {fine coarse : ResolvedRows n} {a b : Vertex} {s t : Labeling}
    (join : Bridge.HasSingleJoin (closedComponents fine) (closedComponents coarse) a b)
    (hs : s ∈ labelings (closedComponents coarse)) (ht : t ∈ labelings (closedComponents fine)) :
    kernel (closedComponents coarse) (vertexColor s) (vertexColor t) =
      allowedWith deformedRule coarse a b (vertexColor s) (vertexColor t) := by
  have rule := kernel_split_iff join (flatten_nodup coarse)
    (fun _ => closedComponents_nonempty) (vertexColor_constantOn coarse hs)
    (vertexColor_constantOn fine ht) (vertexColor_mark coarse hs)
  obtain ⟨fa,hfa,fb,hfb,joined,hc,ha,hb,_,union,_,_,_⟩ := join
  have ha' := (union a).mpr (.inl ha)
  have hb' := (union b).mpr (.inr hb)
  have together := (sameCircle_iff_mem hc ha' _).mpr hb'
  have support x : x ∈ joined ↔ sameCircle coarse a x = true ∨ sameCircle coarse b x = true := by
    rw [sameCircle_iff_mem hc ha', sameCircle_iff_mem hc hb', or_self]
  simp only [allowedWith, deformedRule, together, ite_true]
  exact Bool.eq_iff_iff.mpr (rule.trans (by rw [Bool.and_eq_true, keep_iff rfl hc ha' support]))

/-- The reduced coefficient of one braid saddle in the deformed theory.
Common colors are enumerated on the resolution with fewer circles. -/
def conjugated (before after : ResolvedRows n) (u v : Color) : Bool :=
  let fs := closedComponents before
  let ts := closedComponents after
  kernel (if ts.length < fs.length then ts else fs) u v

/-- After changing bases on both resolutions, a monochromatic differential
edge has the ordinary reduced coefficient plus exactly the local correction. -/
theorem conjugated_eq (r : List (SmoothRow n)) {step : Nat} {i : Fin n} {p : Bool}
    (spec : r[step]? = some (i,p)) {s t : Labeling}
    (hs : s ∈ labelings (closedComponents (r.map toRouting)))
    (ht : t ∈ labelings (closedComponents ((r.set step (i,!p)).map toRouting))) :
    let before := r.map toRouting
    let after := (r.set step (i,!p)).map toRouting
    let a := source step i.val
    let b := source step (i.val + 1)
    conjugated before after (vertexColor s) (vertexColor t) =
      allowedWith deformedRule before a b (vertexColor s) (vertexColor t) := by
  have len : (r.map toRouting).length = ((r.set step (i,!p)).map toRouting).length := by simp
  rcases braid_saddle_coarsening r spec with ⟨count,join⟩ | ⟨count,join⟩
  · have h : (closedComponents ((r.set step (i,!p)).map toRouting)).length <
        (closedComponents (r.map toRouting)).length := by omega
    simpa only [conjugated, ite_eq_left h] using compare_merge join len hs ht
  · have h : ¬ (closedComponents ((r.set step (i,!p)).map toRouting)).length <
        (closedComponents (r.map toRouting)).length := by omega
    simpa only [conjugated, ite_eq_right h] using compare_split join hs ht

private theorem sum_color_delta (rows : ResolvedRows n) {l : Labeling}
    (hl : l ∈ labelings (closedComponents rows)) (f : Labeling → Bool) :
    letI := Classical.propDecidable
    sum (labelings (closedComponents rows))
      (fun m => decide (vertexColor m = vertexColor l) && f m) = f l := by
  classical
  rw [← sum_delta _ (labelings_nodup _) l hl f]
  apply sum_congr
  intro m hm
  have eq : decide (vertexColor m = vertexColor l) = (l == m) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, beq_iff_eq]
    refine ⟨fun h => ?_, fun h => congrArg vertexColor h.symm⟩
    rw [← readColor_vertexColor rows hl, ← readColor_vertexColor rows hm, h]
  rw [eq]

/-- Matrix coefficient of the monochromatic edge between the two changes
of basis. The middle coefficient is equality of the vertex colors. -/
noncomputable def sandwich (before after : ResolvedRows n) (s t : Labeling) : Bool := by
  classical
  exact sum (labelings (closedComponents after)) (fun m =>
    sum (labelings (closedComponents before)) (fun l =>
      decide (vertexColor l = vertexColor m) && BarNatanBasisChange.coefficient s l &&
        BarNatanBasisChange.coefficient m t))

/-- The double matrix product may sum over the coarser resolution,
where every labeling extends uniquely to the finer resolution. -/
theorem sandwich_eq_conjugated (r : List (SmoothRow n)) {step : Nat} {i : Fin n} {p : Bool}
    (spec : r[step]? = some (i,p)) {s t : Labeling}
    (hs : s ∈ labelings (closedComponents (r.map toRouting)))
    (ht : t ∈ labelings (closedComponents ((r.set step (i,!p)).map toRouting))) :
    sandwich (r.map toRouting) ((r.set step (i,!p)).map toRouting) s t =
      conjugated (r.map toRouting) ((r.set step (i,!p)).map toRouting) (vertexColor s) (vertexColor t) := by
  classical
  let before := r.map toRouting
  let after := (r.set step (i,!p)).map toRouting
  have len : before.length = after.length := by simp [before,after]
  change sandwich before after s t = conjugated before after (vertexColor s) (vertexColor t)
  rcases braid_saddle_coarsening r spec with ⟨count,join⟩ | ⟨count,join⟩
  · have h : (closedComponents after).length < (closedComponents before).length := by
      change (closedComponents after).length + 1 = (closedComponents before).length at count
      omega
    rw [conjugated, ite_eq_left h, kernel_merge_coefficients join len hs ht]
    unfold sandwich
    apply sum_congr
    intro m hm
    obtain ⟨valid,color⟩ := readColor_finer join len hm
    rw [← sum_color_delta before valid (fun l => BarNatanBasisChange.coefficient s l &&
      BarNatanBasisChange.coefficient m t), color]
    apply sum_congr
    intro l _
    rw [Bool.and_assoc]
  · have h : ¬ (closedComponents after).length < (closedComponents before).length := by
      change (closedComponents before).length + 1 = (closedComponents after).length at count
      omega
    rw [conjugated, ite_eq_right h, kernel_split_coefficients join len.symm hs ht]
    unfold sandwich
    rw [sum_swap]
    apply sum_congr
    intro l hl
    obtain ⟨valid,color⟩ := readColor_finer join len.symm hl
    rw [← sum_color_delta after valid (fun m => BarNatanBasisChange.coefficient s l &&
      BarNatanBasisChange.coefficient m t), color]
    apply sum_congr
    intro m _
    rw [Bool.and_assoc, eq_comm (a := vertexColor l)]

end Jones.Khovanov.BarNatanSaddleComparison
