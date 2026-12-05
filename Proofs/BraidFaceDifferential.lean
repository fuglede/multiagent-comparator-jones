import Proofs.BraidFaceLabels

/-!
# Unsigned faces on labeled braid resolutions

The full labelings admit a four-tail description with fixed labels on
the unaffected part. The lists below retain path multiplicities.
-/

namespace Jones.BraidFaceQuotient

open ComponentGraph CutPermutation Khovanov.FourTailFaces

namespace Face

variable (face : Face n)

noncomputable def fillPorts (l : Labels) (background : Vertex → Bool) : Vertex → Bool :=
  face.cut.fill (fun a => l.get (face.toPort a)) background

theorem fillPorts_tail (l : Labels) (background : Vertex → Bool) (a : Port) :
    face.fillPorts l background (face.tailVertex a) = l.get a := by
  change face.cut.fill (fun b => l.get (face.toPort b)) background (face.ofPort a).val = l.get a
  rw [face.cut.fill_of_path _ _ (face.ofPort a) (.refl _), face.toPort_ofPort]

theorem labelPorts_fillPorts (l : Labels) (background : Vertex → Bool) :
    face.labelPorts (face.fillPorts l background) = l := by
  have h (a : Port) : (face.labelPorts (face.fillPorts l background)).get a = l.get a := by
    rw [face.labelPorts_get, face.fillPorts_tail]
  exact Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (h 3)))

theorem background_of_coloring {corner : Corner} {l : Vertex → Bool}
    (h : Coloring (face.graph corner) l) : face.cut.Background l := by
  intro x y _ hxy
  exact h (face.cut_path_at corner hxy)

theorem fillPorts_coloring {corner : Corner} {l : Labels} {background : Vertex → Bool}
    (hl : constantOnCycles (face.permutationAt corner) l = true)
    (hb : face.cut.Background background) :
    Coloring (face.graph corner) (face.fillPorts l background) := by
  intro x y he
  apply face.cut.fill_coloring (face.reconnection corner) _ hb
    ((face.connected_at_iff_completed corner x y).mp he)
  intro a b hab
  apply (constantOnCycles_iff _ _).mp hl
  apply (face.connected_corner_iff_sameCycle corner _ _).mp
  change Connected (face.graph corner) (face.ofPort (face.toPort a)).val
    (face.ofPort (face.toPort b)).val
  rw [face.ofPort_toPort, face.ofPort_toPort]
  exact (face.connected_at_iff_completed corner _ _).2
    ((face.cut.connected_iff_quotient _ a b).2 hab)

theorem fillPorts_eq_of_coloring {corner : Corner} {l background : Vertex → Bool}
    (hl : Coloring (face.graph corner) l)
    (hb : ∀ x, ¬face.cut.Affected x → l x = background x) :
    face.fillPorts (face.labelPorts l) background = l := by
  unfold fillPorts
  have h : (fun a => (face.labelPorts l).get (face.toPort a)) = face.cut.restrict l := by
    funext a
    rw [face.labelPorts_get]
    change l (face.ofPort (face.toPort a)).val = l a.val
    rw [face.ofPort_toPort]
  rw [h]
  exact face.cut.fill_eq_of_coloring (face.reconnection corner)
    (fun {x y} h => hl ((face.connected_at_iff_completed corner x y).2 h)) hb

noncomputable def stepImages (corner : Corner) (s : Saddle) (input : Vertex → Bool) :
    List (Vertex → Bool) :=
  (images (face.permutationAt corner) s (face.labelPorts input)).map
    (fun l => face.fillPorts l input)

theorem mem_stepImages {corner next : Corner} (s : Saddle)
    (perm : face.permutationAt next = switch (face.permutationAt corner) s)
    {input output : Vertex → Bool} (hin : Coloring (face.graph corner) input) :
    output ∈ face.stepImages corner s input ↔
      Coloring (face.graph next) output ∧
        SaddleAllowed (face.graph corner) (face.tailVertex s.left) (face.tailVertex s.right)
          input output := by
  constructor
  · intro hm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    have hAllowed := (List.mem_filter.mp hl).2
    have hColor : constantOnCycles (face.permutationAt next) l = true := by
      rw [perm]
      have h := hAllowed
      simp only [allowed, Bool.and_eq_true] at h
      exact h.1.1.2
    have hOut := face.fillPorts_coloring hColor (face.background_of_coloring hin)
    refine ⟨hOut, (face.saddleAllowed_iff corner next s perm hin hOut).2 ⟨?_, ?_⟩⟩
    · simpa only [face.labelPorts_fillPorts] using hAllowed
    · intro x hx
      exact (face.cut.fill_outside _ _ hx).symm
  · rintro ⟨hout, hs⟩
    obtain ⟨hAllowed, hFixed⟩ := (face.saddleAllowed_iff corner next s perm hin hout).1 hs
    exact List.mem_map.mpr ⟨face.labelPorts output,
      List.mem_filter.mpr ⟨mem_labels _, hAllowed⟩,
      face.fillPorts_eq_of_coloring hout (fun x hx => (hFixed x hx).symm)⟩

theorem stepImages_nodup (corner : Corner) (s : Saddle) (input : Vertex → Bool) :
    (face.stepImages corner s input).Nodup := by
  have h : labels.Nodup := by decide +kernel
  apply List.pairwise_map.mpr
  exact (h.filter _).imp fun ne eq => ne (by
    simpa only [face.labelPorts_fillPorts] using congrArg face.labelPorts eq)

theorem step_preserves_mark (corner : Corner) (s : Saddle)
    {input output : Vertex → Bool} {mark : Vertex} (hm : output ∈ face.stepImages corner s input)
    (hin : Coloring (face.graph corner) input) (marked : input mark = true) :
    output mark = true := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
  by_cases ha : face.cut.Affected mark
  · obtain ⟨a, ha⟩ := ha
    have hPort : input mark = (face.labelPorts input).get (face.toPort a) := by
      rw [face.labelPorts_get]
      change input mark = input (face.ofPort (face.toPort a)).val
      rw [face.ofPort_toPort]
      exact hin (face.cut_path_at corner ha)
    have h := marked_preserved _ (face.permutationAt_valid corner) s hl (hPort.symm.trans marked)
    exact (face.cut.fill_mark_iff _ _ a ha).2 h
  · exact (face.cut.fill_outside _ _ ha).trans marked

theorem fillPorts_fillPorts (l intermediate : Labels) (background : Vertex → Bool) :
    face.fillPorts l (face.fillPorts intermediate background) = face.fillPorts l background := by
  funext x
  by_cases hx : face.cut.Affected x
  · obtain ⟨a,ha⟩ := hx
    rw [fillPorts, face.cut.fill_of_path _ _ a ha, fillPorts, face.cut.fill_of_path _ _ a ha]
  · change face.cut.fill _ (face.cut.fill _ background) x = face.cut.fill _ background x
    simp only [face.cut.fill_outside _ _ hx]

theorem pathImages_eq (mid : Corner) (s t : Saddle)
    (perm : face.permutationAt mid = switch face.permutation s) (input : Vertex → Bool) :
    ((face.stepImages .start s input).flatMap (face.stepImages mid t)).Perm
      ((twoSaddles face.permutation s t (face.labelPorts input)).map
        (fun l => face.fillPorts l input)) := by
  simp only [stepImages, twoSaddles, List.flatMap_map, List.map_flatMap, perm,
    face.labelPorts_fillPorts]
  change ((images face.permutation s (face.labelPorts input)).flatMap _).Perm _
  apply List.Perm.of_eq
  congr 1
  funext l
  exact List.map_congr_left fun q _ => face.fillPorts_fillPorts q l input

/-- On the full braid graphs the two routes have the same output list up
to permutation, so each output occurs with the same integral coefficient. -/
theorem full_face_commutes (input : Vertex → Bool) :
    ((face.stepImages .start .first input).flatMap (face.stepImages .first .second)).Perm
      ((face.stepImages .start .second input).flatMap (face.stepImages .second .first)) :=
  (face.pathImages_eq .first .first .second rfl input).trans
    (((face_commutes _ face.permutation_isPermutation _).map _).trans
      (face.pathImages_eq .second .second .first rfl input).symm)

noncomputable def reducedStepImages (corner : Corner) (s : Saddle) (mark : Vertex)
    (input : Vertex → Bool) : List (Vertex → Bool) :=
  if input mark then (face.stepImages corner s input).filter (fun l => l mark) else []

theorem reducedStepImages_eq (corner : Corner) (s : Saddle) (mark : Vertex)
    {input : Vertex → Bool} (hin : Coloring (face.graph corner) input)
    (marked : input mark = true) :
    face.reducedStepImages corner s mark input = face.stepImages corner s input := by
  simp only [reducedStepImages, marked, ite_true]
  exact List.filter_eq_self.mpr fun _ h => face.step_preserves_mark corner s h hin marked

/-- The subcomplex with X at any fixed vertex inherits the full face
identity, including when its component is disjoint from the cut. -/
theorem full_reduced_face_commutes {input : Vertex → Bool} (mark : Vertex)
    (hin : Coloring (face.graph .start) input) :
    ((face.reducedStepImages .start .first mark input).flatMap
      (face.reducedStepImages .first .second mark)).Perm
    ((face.reducedStepImages .start .second mark input).flatMap
      (face.reducedStepImages .second .first mark)) := by
  cases hmark : input mark
  · simp [reducedStepImages, hmark]
  · have step (mid : Corner) (s t : Saddle) (perm : face.permutationAt mid = switch face.permutation s) :
        (face.reducedStepImages .start s mark input).flatMap (face.reducedStepImages mid t mark) =
          (face.stepImages .start s input).flatMap (face.stepImages mid t) := by
      rw [face.reducedStepImages_eq .start s mark hin hmark]
      simp only [List.flatMap_def]
      congr 1
      apply List.map_congr_left
      intro l hl
      exact face.reducedStepImages_eq mid t mark ((face.mem_stepImages s perm hin).1 hl).1
        (face.step_preserves_mark .start s hl hin hmark)
    rw [step .first .first .second rfl, step .second .second .first rfl]
    exact face.full_face_commutes input

/-- A list enumerates an edge when it contains each valid saddle output once. -/
def Enumerates (corner next : Corner) (s : Saddle)
    (edge : (Vertex → Bool) → List (Vertex → Bool)) : Prop :=
  ∀ input, Coloring (face.graph corner) input →
    (edge input).Nodup ∧ ∀ output, output ∈ edge input ↔
      Coloring (face.graph next) output ∧
        SaddleAllowed (face.graph corner) (face.tailVertex s.left) (face.tailVertex s.right)
          input output

theorem edge_perm (corner next : Corner) (s : Saddle)
    (perm : face.permutationAt next = switch (face.permutationAt corner) s)
    {edge : (Vertex → Bool) → List (Vertex → Bool)} (he : face.Enumerates corner next s edge)
    {input : Vertex → Bool} (hin : Coloring (face.graph corner) input) :
    (edge input).Perm (face.stepImages corner s input) := by
  obtain ⟨hn, hm⟩ := he input hin
  apply (List.perm_ext_iff_of_nodup hn (face.stepImages_nodup corner s input)).mpr
  intro output
  exact (hm output).trans (face.mem_stepImages s perm hin).symm

/-- The face law is independent of the order in which an implementation
enumerates the distinct outputs of each individual saddle. -/
theorem commute_of_enumerations
    {first second afterFirst afterSecond : (Vertex → Bool) → List (Vertex → Bool)}
    (hFirst : face.Enumerates .start .first .first first)
    (hSecond : face.Enumerates .start .second .second second)
    (hAfterFirst : face.Enumerates .first .finish .second afterFirst)
    (hAfterSecond : face.Enumerates .second .finish .first afterSecond)
    {input : Vertex → Bool} (hin : Coloring (face.graph .start) input) :
    ((first input).flatMap afterFirst).Perm ((second input).flatMap afterSecond) := by
  have path (mid : Corner) (s t : Saddle)
      (hs : face.permutationAt mid = switch face.permutation s)
      (ht : face.permutationAt .finish = switch (face.permutationAt mid) t)
      {enter exit : (Vertex → Bool) → List (Vertex → Bool)}
      (he : face.Enumerates .start mid s enter) (hx : face.Enumerates mid .finish t exit) :
      ((enter input).flatMap exit).Perm
        ((face.stepImages .start s input).flatMap (face.stepImages mid t)) := by
    refine ((face.edge_perm .start mid s hs he hin).flatMap_right exit).trans ?_
    have aux (ls : List (Vertex → Bool))
        (mem : ∀ l ∈ ls, l ∈ face.stepImages .start s input) :
        (ls.flatMap exit).Perm (ls.flatMap (face.stepImages mid t)) := by
      induction ls with
      | nil => rfl
      | cons l rest ih =>
        rw [List.flatMap_cons, List.flatMap_cons]
        exact (face.edge_perm mid .finish t ht hx
          ((face.mem_stepImages s hs hin).1 (mem l (.head _))).1).append
          (ih fun q hq => mem q (.tail _ hq))
    exact aux _ (fun _ h => h)
  exact (path .first .first .second rfl rfl hFirst hAfterFirst).trans
    ((face.full_face_commutes input).trans (path .second .second .first rfl rfl hSecond hAfterSecond).symm)

end Face

end Jones.BraidFaceQuotient
