import Proofs.KhovanovUnreducedRaising
import Proofs.KhovanovUnreducedSaddle

/-! Passive-circle label changes commute with one ordinary braid saddle. -/

namespace Jones.Khovanov.UnreducedCube

open ComponentGraph ConcreteCube ResolutionComponents BraidFaceQuotient SaddleEnumeration
open BraidCubeDifferential (leftSource rightSource)
open FourTailFaces (saddleRule)

variable {n : Nat} {word : BraidWord n}

abbrev outsideEdge (bits : Fin word.length → Bool) (i : Fin word.length) : Vertex → Prop :=
  outsideSaddle (closedEdges (rows word bits)) (leftSource word i) (rightSource word i)

private theorem matching_component {bits changed : Fin word.length → Bool} {circle : List Vertex}
    (hc : circle ∈ closedComponents (rows word bits)) {x : Vertex} (hx : x ∈ circle)
    (path : ∀ y, Connected (closedEdges (rows word bits)) x y ↔
      Connected (closedEdges (rows word changed)) x y) :
    ∃ other ∈ closedComponents (rows word changed), ∀ y, y ∈ circle ↔ y ∈ other := by
  have grid : x ∈ closedVertices n (rows word changed).length := by simpa [rows] using component_grid hc hx
  obtain ⟨other, ho, hxo, _⟩ := closedComponents_unique_block (rows word changed) grid
  exact ⟨other, ho, fun y => (mem_component_iff_connected hc hx).trans
    ((path y).trans (mem_component_iff_connected ho hxo).symm)⟩

/-- A passive component of the initial resolution has the same vertices
in the next resolution. -/
theorem passive_component_after (bits : Fin word.length → Bool) (i : Fin word.length)
    (enabled : bits i = false) {circle : List Vertex}
    (hc : circle ∈ closedComponents (rows word bits))
    (passive : ∀ x ∈ circle, outsideEdge bits i x) :
    ∃ other ∈ closedComponents (rows word (raise bits i)), ∀ x, x ∈ circle ↔ x ∈ other := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (closedComponents_nonempty hc)
  exact matching_component hc hx (fun y => (passive_circles_of_edge bits i enabled).2 x y (passive x hx))

/-- The passive component in the next resolution already exists in the
initial resolution with the same vertices. -/
theorem passive_component_before (bits : Fin word.length → Bool) (i : Fin word.length)
    (enabled : bits i = false) {circle : List Vertex}
    (hc : circle ∈ closedComponents (rows word (raise bits i)))
    (passive : ∀ x ∈ circle, outsideEdge bits i x) :
    ∃ other ∈ closedComponents (rows word bits), ∀ x, x ∈ other ↔ x ∈ circle := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (closedComponents_nonempty hc)
  obtain ⟨other, ho, same⟩ := matching_component hc hx
    (fun y => ((passive_circles_of_edge bits i enabled).2 x y (passive x hx)).symm)
  exact ⟨other, ho, fun y => (same y).symm⟩

private theorem ordinary_edge_iff_labels (i : Fin word.length) (s t : State word) :
    t ∈ edge i s ↔ s.1.bits i = false ∧ t.1.bits = raise s.1.bits i ∧
      (∀ x, outsideEdge s.1.bits i x → color s x = color t x) ∧
      saddleRule (sameCircle (rows word s.1.bits) (leftSource word i) (rightSource word i))
        (color s (leftSource word i)) (color s (rightSource word i))
        (color t (leftSource word i)) (color t (rightSource word i)) = true := by
  rw [mem_edge_iff, allowed, allowedWith_iff saddleRule _
    (leftSource_mem word s.1.bits i) (rightSource_mem word s.1.bits i)]
  intro x hx
  exact (padded s x (by simpa [rows] using hx)).trans (padded t x (by simpa [rows] using hx)).symm

/-- Changing the same passive circle from X to 1 before and after a
saddle leaves its ordinary coefficient unchanged. -/
theorem passive_raising_square (i : Fin word.length) {s s' t t' : State word}
    {circle other : List Vertex} (before : circle ∈ raisingCircles s s')
    (after : other ∈ raisingCircles t t') (same : ∀ x, x ∈ circle ↔ x ∈ other)
    (passive : ∀ x ∈ circle, outsideEdge s.1.bits i x) :
    t ∈ edge i s ↔ t' ∈ edge i s' := by
  obtain ⟨sBits, _, sOn, sOff⟩ := (mem_raisingCircles_iff_labels s s' circle).mp before
  obtain ⟨tBits, _, tOn, tOff⟩ := (mem_raisingCircles_iff_labels t t' other).mp after
  let u := leftSource word i
  let v := rightSource word i
  have uAway : u ∉ circle := fun hu => (passive u hu).1 (.refl _)
  have vAway : v ∉ circle := fun hv => (passive v hv).2 (.refl _)
  have keep : (∀ x, outsideEdge s.1.bits i x → color s x = color t x) ↔
      (∀ x, outsideEdge s.1.bits i x → color s' x = color t' x) := by
    have labelEq (x : Vertex) : (color s x = color t x) ↔ (color s' x = color t' x) := by
      by_cases hx : x ∈ circle
      · rw [(sOn x hx).1, (sOn x hx).2, (tOn x ((same x).mp hx)).1, (tOn x ((same x).mp hx)).2]
        exact Iff.intro (fun _ => rfl) (fun _ => rfl)
      · rw [← sOff x hx, ← tOff x (fun h => hx ((same x).mpr h))]
    exact ⟨fun h x away => (labelEq x).mp (h x away), fun h x away => (labelEq x).mpr (h x away)⟩
  rw [ordinary_edge_iff_labels, ordinary_edge_iff_labels, ← sBits, ← tBits]
  rw [← sOff u uAway, ← sOff v vAway, ← tOff u (fun h => uAway ((same u).mpr h)),
    ← tOff v (fun h => vAway ((same v).mpr h)), keep]

/-- A raise on a passive output circle can be moved before the saddle. -/
theorem move_passive_raise_before (i : Fin word.length) {s t t' : State word}
    (saddle : t ∈ edge i s) {other : List Vertex} (after : other ∈ raisingCircles t t')
    (passive : ∀ x ∈ other, outsideEdge s.1.bits i x) :
    ∃ s' : State word, ∃ circle ∈ raisingCircles s s',
      (∀ x, x ∈ circle ↔ x ∈ other) ∧ t' ∈ edge i s' := by
  obtain ⟨enabled, bits, keep, _⟩ := (ordinary_edge_iff_labels i s t).mp saddle
  obtain ⟨_, hc, on, _⟩ := (mem_raisingCircles_iff_labels t t' other).mp after
  rw [bits] at hc
  obtain ⟨circle, inOld, same⟩ := passive_component_before s.1.bits i enabled hc passive
  have passiveOld (x : Vertex) (hx : x ∈ circle) := passive x ((same x).mp hx)
  obtain ⟨s', before, _⟩ := existsUnique_raiseOn s circle inOld
    (fun x hx => (keep x (passiveOld x hx)).trans (on x ((same x).mp hx)).1)
  exact ⟨s', circle, before, same, (passive_raising_square i before after same passiveOld).mp saddle⟩

/-- A raise on a passive input circle can be moved after the saddle. -/
theorem move_passive_raise_after (i : Fin word.length) {s s' t' : State word}
    {circle : List Vertex} (before : circle ∈ raisingCircles s s') (saddle : t' ∈ edge i s')
    (passive : ∀ x ∈ circle, outsideEdge s.1.bits i x) :
    ∃ t : State word, ∃ other ∈ raisingCircles t t',
      (∀ x, x ∈ circle ↔ x ∈ other) ∧ t ∈ edge i s := by
  obtain ⟨sBits, hc, on, _⟩ := (mem_raisingCircles_iff_labels s s' circle).mp before
  obtain ⟨enabled, bits, keep, _⟩ := (ordinary_edge_iff_labels i s' t').mp saddle
  rw [← sBits] at enabled bits keep
  obtain ⟨other, inNew, same⟩ := passive_component_after s.1.bits i enabled hc passive
  rw [← bits] at inNew
  obtain ⟨t, after, _⟩ := existsUnique_beforeRaise t' other inNew (fun x hx => by
    have h := (same x).mpr hx
    exact (keep x (passive x h)).symm.trans (on x h).2)
  exact ⟨t, other, after, same, (passive_raising_square i before after same passive).mpr saddle⟩

/-- Intermediate enhancement and changed circle for each contribution
to the composition that raises first. -/
def raiseBeforeSaddle (i : Fin word.length) (s t : State word) : List (State word × List Vertex) :=
  ((states word).filter fun r => decide (t ∈ edge i r)).flatMap fun r =>
    (raisingCircles s r).map (r, ·)

/-- Intermediate enhancement and changed circle for each contribution
to the composition that takes the saddle first. -/
def raiseAfterSaddle (i : Fin word.length) (s t : State word) : List (State word × List Vertex) :=
  (edge i s).flatMap fun r => (raisingCircles r t).map (r, ·)

theorem mem_raiseBeforeSaddle (i : Fin word.length) (s t r : State word) (c : List Vertex) :
    (r, c) ∈ raiseBeforeSaddle i s t ↔ t ∈ edge i r ∧ c ∈ raisingCircles s r := by
  simp [raiseBeforeSaddle, mem_states]

theorem mem_raiseAfterSaddle (i : Fin word.length) (s t r : State word) (c : List Vertex) :
    (r, c) ∈ raiseAfterSaddle i s t ↔ r ∈ edge i s ∧ c ∈ raisingCircles r t := by
  simp [raiseAfterSaddle]

private theorem nodup_state_circles {l : List (State word)} (nd : l.Nodup)
    (circles : State word → List (List Vertex)) (ndCircles : ∀ r ∈ l, (circles r).Nodup) :
    (l.flatMap fun r => (circles r).map (r, ·)).Nodup := by
  rw [List.Nodup, List.pairwise_flatMap]
  constructor
  · intro r hr
    rw [List.pairwise_map]
    exact (ndCircles r hr).imp (fun ne eq => ne (congrArg Prod.snd eq))
  · apply nd.imp
    intro r r' ne a ha b hb eq
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hb
    exact ne (congrArg Prod.fst eq)

theorem raiseBeforeSaddle_nodup (i : Fin word.length) (s t : State word) :
    (raiseBeforeSaddle i s t).Nodup :=
  nodup_state_circles ((states_nodup word).filter _) _ (fun r _ => raisingCircles_nodup s r)

theorem raiseAfterSaddle_nodup (i : Fin word.length) (s t : State word) :
    (raiseAfterSaddle i s t).Nodup :=
  nodup_state_circles (edge_nodup i s) _ (fun r _ => raisingCircles_nodup r t)

/-- Select the terms whose changed circle is passive at the saddle. -/
noncomputable def passivePaths (i : Fin word.length) (s : State word)
    (paths : List (State word × List Vertex)) : List (State word × List Vertex) := by
  classical
  exact paths.filter fun p => decide (∀ x ∈ p.2, outsideEdge s.1.bits i x)

theorem mem_passivePaths (i : Fin word.length) (s r : State word) (c : List Vertex)
    (paths : List (State word × List Vertex)) :
    (r, c) ∈ passivePaths i s paths ↔ (r, c) ∈ paths ∧ ∀ x ∈ c, outsideEdge s.1.bits i x := by
  classical
  simp [passivePaths]

private theorem passive_before_labels (i : Fin word.length) {s r t : State word} {c : List Vertex}
    (raising : c ∈ raisingCircles s r) (saddle : t ∈ edge i r) {x : Vertex}
    (passive : outsideEdge s.1.bits i x) : x ∈ c ↔ color s x ≠ color t x := by
  obtain ⟨bits, _, on, off⟩ := (mem_raisingCircles_iff_labels s r c).mp raising
  have agree := (ordinary_edge_iff_labels i r t).mp saddle |>.2.2.1 x (by rwa [← bits])
  rw [← agree]
  exact ⟨fun h => by rw [(on x h).1, (on x h).2]; decide,
    fun h => Classical.byContradiction (fun outside => h (off x outside))⟩

private theorem passive_after_labels (i : Fin word.length) {s r t : State word} {c : List Vertex}
    (raising : c ∈ raisingCircles r t) (saddle : r ∈ edge i s) {x : Vertex}
    (passive : outsideEdge s.1.bits i x) : x ∈ c ↔ color s x ≠ color t x := by
  obtain ⟨_, _, on, off⟩ := (mem_raisingCircles_iff_labels r t c).mp raising
  have agree := (ordinary_edge_iff_labels i s r).mp saddle |>.2.2.1 x passive
  rw [agree]
  exact ⟨fun h => by rw [(on x h).1, (on x h).2]; decide,
    fun h => Classical.byContradiction (fun outside => h (off x outside))⟩

private theorem same_component {bits : Fin word.length → Bool} {a b : List Vertex}
    (ha : a ∈ closedComponents (rows word bits)) (hb : b ∈ closedComponents (rows word bits))
    (subset : ∀ x ∈ a, x ∈ b) : a = b := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (closedComponents_nonempty ha)
  have grid : x ∈ closedVertices n (rows word bits).length := by simpa [rows] using component_grid ha hx
  obtain ⟨c, _, _, unique⟩ := closedComponents_unique_block (rows word bits) grid
  exact (unique a ha hx).trans (unique b hb (subset x hx)).symm

private theorem passive_before_subsingleton (i : Fin word.length) (s t : State word)
    {a b : State word × List Vertex}
    (ha : a ∈ passivePaths i s (raiseBeforeSaddle i s t))
    (hb : b ∈ passivePaths i s (raiseBeforeSaddle i s t)) : a = b := by
  obtain ⟨r, c⟩ := a
  obtain ⟨r', c'⟩ := b
  obtain ⟨aPath, aAway⟩ := (mem_passivePaths i s r c _).mp ha
  obtain ⟨bPath, _⟩ := (mem_passivePaths i s r' c' _).mp hb
  obtain ⟨aEdge, aRaise⟩ := (mem_raiseBeforeSaddle i s t r c).mp aPath
  obtain ⟨bEdge, bRaise⟩ := (mem_raiseBeforeSaddle i s t r' c').mp bPath
  obtain ⟨_, aComponent, aOn, _⟩ := (mem_raisingCircles_iff_labels s r c).mp aRaise
  have bComponent := ((mem_raisingCircles_iff s r' c').mp bRaise).2.1
  have circleEq := same_component aComponent bComponent (fun x hx =>
    (passive_before_labels i bRaise bEdge (aAway x hx)).mpr
      ((passive_before_labels i aRaise aEdge (aAway x hx)).mp hx))
  subst c'
  obtain ⟨z, _, unique⟩ := existsUnique_raiseOn s c aComponent (fun x hx => (aOn x hx).1)
  exact Prod.ext ((unique r aRaise).trans (unique r' bRaise).symm) rfl

private theorem passive_after_subsingleton (i : Fin word.length) (s t : State word)
    {a b : State word × List Vertex}
    (ha : a ∈ passivePaths i s (raiseAfterSaddle i s t))
    (hb : b ∈ passivePaths i s (raiseAfterSaddle i s t)) : a = b := by
  obtain ⟨r, c⟩ := a
  obtain ⟨r', c'⟩ := b
  obtain ⟨aPath, aAway⟩ := (mem_passivePaths i s r c _).mp ha
  obtain ⟨bPath, _⟩ := (mem_passivePaths i s r' c' _).mp hb
  obtain ⟨aEdge, aRaise⟩ := (mem_raiseAfterSaddle i s t r c).mp aPath
  obtain ⟨bEdge, bRaise⟩ := (mem_raiseAfterSaddle i s t r' c').mp bPath
  obtain ⟨aBits, aComponent, aOn, _⟩ := (mem_raisingCircles_iff_labels r t c).mp aRaise
  obtain ⟨bBits, bComponent, _, _⟩ := (mem_raisingCircles_iff_labels r' t c').mp bRaise
  rw [aBits] at aComponent
  rw [bBits] at bComponent
  have circleEq := same_component aComponent bComponent (fun x hx =>
    (passive_after_labels i bRaise bEdge (aAway x hx)).mpr
      ((passive_after_labels i aRaise aEdge (aAway x hx)).mp hx))
  subst c'
  obtain ⟨z, _, unique⟩ := existsUnique_beforeRaise t c aComponent (fun x hx => (aOn x hx).2)
  exact Prod.ext ((unique r aRaise).trans (unique r' bRaise).symm) rfl

private theorem length_le_one_of_subsingleton {α : Type} {l : List α} (nd : l.Nodup)
    (same : ∀ a ∈ l, ∀ b ∈ l, a = b) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tail =>
      have eq := same a (by simp) b (by simp)
      simp [eq] at nd

/-- The two compositions have equal passive contributions to every
matrix entry. The common cube sign therefore multiplies equal counts. -/
theorem passive_contributions_equal (i : Fin word.length) (s t : State word) :
    (passivePaths i s (raiseBeforeSaddle i s t)).length =
      (passivePaths i s (raiseAfterSaddle i s t)).length := by
  let pre := passivePaths i s (raiseBeforeSaddle i s t)
  let post := passivePaths i s (raiseAfterSaddle i s t)
  have preBound : pre.length ≤ 1 := length_le_one_of_subsingleton
    (by exact List.Nodup.sublist List.filter_sublist (raiseBeforeSaddle_nodup i s t))
    (fun _ ha _ hb => passive_before_subsingleton i s t ha hb)
  have postBound : post.length ≤ 1 := length_le_one_of_subsingleton
    (by exact List.Nodup.sublist List.filter_sublist (raiseAfterSaddle_nodup i s t))
    (fun _ ha _ hb => passive_after_subsingleton i s t ha hb)
  have nonempty : (∃ p, p ∈ pre) ↔ ∃ p, p ∈ post := by
    constructor
    · rintro ⟨⟨r, c⟩, h⟩
      obtain ⟨path, passive⟩ := (mem_passivePaths i s r c _).mp h
      obtain ⟨saddle, raising⟩ := (mem_raiseBeforeSaddle i s t r c).mp path
      obtain ⟨r', c', raised, same, edge'⟩ := move_passive_raise_after i raising saddle passive
      exact ⟨(r', c'), (mem_passivePaths i s r' c' _).mpr
        ⟨(mem_raiseAfterSaddle i s t r' c').mpr ⟨edge', raised⟩,
          fun x hx => passive x ((same x).mpr hx)⟩⟩
    · rintro ⟨⟨r, c⟩, h⟩
      obtain ⟨path, passive⟩ := (mem_passivePaths i s r c _).mp h
      obtain ⟨saddle, raising⟩ := (mem_raiseAfterSaddle i s t r c).mp path
      obtain ⟨r', c', raised, same, edge'⟩ := move_passive_raise_before i saddle raising passive
      exact ⟨(r', c'), (mem_passivePaths i s r' c' _).mpr
        ⟨(mem_raiseBeforeSaddle i s t r' c').mpr ⟨edge', raised⟩,
          fun x hx => passive x ((same x).mp hx)⟩⟩
  have positive : 0 < pre.length ↔ 0 < post.length := by
    rw [List.length_pos_iff, List.length_pos_iff]
    exact ⟨fun h => let ⟨_, hp⟩ := nonempty.mp (List.exists_mem_of_ne_nil pre h); List.ne_nil_of_mem hp,
      fun h => let ⟨_, hp⟩ := nonempty.mpr (List.exists_mem_of_ne_nil post h); List.ne_nil_of_mem hp⟩
  change pre.length = post.length
  omega

end Jones.Khovanov.UnreducedCube
