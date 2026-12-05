import Proofs.GraphComponentProjection

/-!
# Terminals in a degree-two graph

A component of a finite graph with degrees one and two contains
either zero or two degree-one vertices. Loops contribute twice to
the degree.
-/

namespace Jones.ComponentGraph.DegreeTwo

open DirectedCutComponents

def endpoints (es : List Edge) : List Vertex :=
  es.flatMap fun e => [e.1, e.2]

def degree (es : List Edge) (x : Vertex) : Nat := (endpoints es).count x

@[simp] theorem degree_nil (x : Vertex) : degree [] x = 0 := rfl

theorem degree_append (left right : List Edge) (x : Vertex) :
    degree (left ++ right) x = degree left x + degree right x := by
  simp only [degree, endpoints, List.flatMap_append, List.count_append]

private theorem sum_const_on_filter (xs : List Vertex) (p : Vertex → Bool) (a b : Nat) :
    (xs.map (fun x => if p x then a else b)).sum =
      a * (xs.filter p).length + b * (xs.filter (fun x => !p x)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;>
      simp only [List.map_cons, List.sum_cons, h, Bool.false_eq_true, Bool.not_false, Bool.not_true,
        ite_true, ite_false, List.filter_cons, List.length_cons, ih, Nat.mul_succ] <;> omega

private theorem sum_counts (xs vs : List Vertex) (nd : vs.Nodup) :
    (vs.map fun v => xs.count v).sum = (xs.filter vs.contains).length := by
  induction vs with
  | nil =>
    have empty : xs.filter ([] : List Vertex).contains = [] := List.filter_eq_nil_iff.mpr (by simp)
    simp [empty]
  | cons v vs ih =>
    have off := (List.nodup_cons.mp nd).1
    have ndTail := (List.nodup_cons.mp nd).2
    rw [List.map_cons, List.sum_cons, ih ndTail]
    clear ih
    induction xs with
    | nil => rfl
    | cons x xs ih' =>
      by_cases eq : x = v
      · subst x
        simp [List.count_cons_self, off, ← ih']
        omega
      · by_cases present : x ∈ vs <;>
          simp [List.count_cons_of_ne eq, eq, present, ← ih'] <;> omega

private theorem length_endpoints (es : List Edge) : (endpoints es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [endpoints, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at ih ⊢
    omega

private theorem endpoints_mem {es : List Edge} {x : Vertex} :
    x ∈ endpoints es ↔ ∃ e ∈ es, x = e.1 ∨ x = e.2 := by
  simp only [endpoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

private theorem block_closed {vs : List Vertex} {es : List Edge} {block : List Vertex}
    (nd : vs.Nodup) (valid : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs)
    (hb : block ∈ es.foldl joinComponents (singletons vs)) :
    ∀ e ∈ es, e.1 ∈ block ↔ e.2 ∈ block := by
  intro e he
  let cs := es.foldl joinComponents (singletons vs)
  have noDup := (fold_flatten_vertices vs es).nodup_iff.mpr nd
  obtain ⟨a, ha, hx, hy⟩ :=
    (together_fold_iff_connected es vs nd valid (valid e he).1).mpr (.edge he)
  exact ⟨fun h => (component_eq_of_mem cs noDup ha hb hx h) ▸ hy,
    fun h => (component_eq_of_mem cs noDup ha hb hy h) ▸ hx⟩

private theorem path_stays_in_block {es : List Edge} {block : List Vertex}
    (closed : ∀ e ∈ es, e.1 ∈ block ↔ e.2 ∈ block) {x y : Vertex}
    (path : Connected es x y) : x ∈ block ↔ y ∈ block := by
  induction path with
  | refl => rfl
  | edge h => exact closed _ h
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

private theorem path_filter {es : List Edge} {block : List Vertex}
    (closed : ∀ e ∈ es, e.1 ∈ block ↔ e.2 ∈ block) {x y : Vertex}
    (path : Connected es x y) (hx : x ∈ block) :
    Connected (es.filter fun e => block.contains e.1) x y := by
  induction path with
  | refl => exact .refl _
  | edge h => exact .edge (List.mem_filter.mpr ⟨h, by simpa using hx⟩)
  | symm p ih => exact (ih ((path_stays_in_block closed p).mpr hx)).symm
  | trans p _ ih ih' => exact (ih hx).trans (ih' ((path_stays_in_block closed p).mp hx))

private theorem degree_filter {es : List Edge} {block : List Vertex}
    (closed : ∀ e ∈ es, e.1 ∈ block ↔ e.2 ∈ block) {x : Vertex} (hx : x ∈ block) :
    degree (es.filter fun e => block.contains e.1) x = degree es x := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have same := closed e List.mem_cons_self
    have rest := ih (fun f hf => closed f (List.mem_cons_of_mem _ hf))
    by_cases h : e.1 ∈ block
    · have kept : (e :: es).filter (fun f => block.contains f.1) = e :: es.filter (fun f => block.contains f.1) :=
        by simp [h]
      rw [kept]
      change degree ([e] ++ es.filter (fun f => block.contains f.1)) x = degree ([e] ++ es) x
      rw [degree_append, degree_append, rest]
    · have h' : e.2 ∉ block := fun h₂ => h (same.mpr h₂)
      have ne₁ : e.1 ≠ x := fun eq => h (eq.symm ▸ hx)
      have ne₂ : e.2 ≠ x := fun eq => h' (eq.symm ▸ hx)
      simpa [degree, endpoints, h, List.count_cons_of_ne ne₁, List.count_cons_of_ne ne₂] using rest

/-- In a graph whose degrees equal one on the terminals and two
elsewhere, each connected component contains zero or two terminals. -/
theorem terminals_in_component (vs : List Vertex) (es : List Edge) (terminals : List Vertex)
    (nd : vs.Nodup) (nt : terminals.Nodup)
    (valid : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs)
    (spec : ∀ x ∈ vs, degree es x = if x ∈ terminals then 1 else 2)
    {block : List Vertex} (hb : block ∈ es.foldl joinComponents (singletons vs)) :
    (terminals.filter block.contains).length = 0 ∨ (terminals.filter block.contains).length = 2 := by
  let inside := es.filter fun e => block.contains e.1
  let hits := (terminals.filter block.contains).length
  have covers : (es.foldl joinComponents (singletons vs)).flatten.Perm vs := fold_flatten_vertices _ _
  have sub (x : Vertex) (hx : x ∈ block) : x ∈ vs :=
    covers.mem_iff.mp (List.mem_flatten.mpr ⟨block,hb,hx⟩)
  have ndBlock := (List.sublist_flatten_of_mem hb).nodup (covers.nodup_iff.mpr nd)
  have closed := block_closed nd valid hb
  have insideValid (e : Edge) (he : e ∈ inside) : e.1 ∈ block ∧ e.2 ∈ block := by
    obtain ⟨he, h⟩ := List.mem_filter.mp he
    have p : e.1 ∈ block := by simpa using h
    exact ⟨p, (closed e he).mp p⟩
  have conn (x : Vertex) (hx : x ∈ block) (y : Vertex) (hy : y ∈ block) :
      Connected inside x y :=
    path_filter closed ((together_fold_iff_connected es vs nd valid (sub x hx)).mp ⟨block,hb,hx,hy⟩) hx
  have size := connected_graph_edge_bound block inside ndBlock insideValid conn
  have sameHits : (block.filter terminals.contains).length = hits := by
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup (ndBlock.filter _) (nt.filter _)).mpr
    intro x
    simp [and_comm]
  have twoParts := (List.filter_append_perm terminals.contains block).length_eq
  simp only [List.length_append, sameHits] at twoParts
  have total : (block.map fun x => degree inside x).sum = 2 * inside.length := by
    have count := sum_counts (endpoints inside) block ndBlock
    have keep : (endpoints inside).filter block.contains = endpoints inside := by
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨e, he, eq | eq⟩ := endpoints_mem.mp hx
      · simpa [eq] using (insideValid e he).1
      · simpa [eq] using (insideValid e he).2
    simpa only [degree, keep, length_endpoints] using count
  have terms (x : Vertex) (hx : x ∈ block) :
      degree inside x = if terminals.contains x then 1 else 2 := by
    rw [degree_filter closed hx, spec x (sub x hx)]
    simp
  rw [List.map_congr_left terms, sum_const_on_filter, sameHits] at total
  change hits = 0 ∨ hits = 2
  omega

theorem terminal_partner (vs : List Vertex) (es : List Edge) (terminals : List Vertex)
    (nd : vs.Nodup) (nt : terminals.Nodup)
    (valid : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs)
    (spec : ∀ x ∈ vs, degree es x = if x ∈ terminals then 1 else 2)
    (subset : terminals ⊆ vs) {a : Vertex} (ha : a ∈ terminals) :
    ∃ b ∈ terminals, b ≠ a ∧ Connected es a b ∧
      ∀ c ∈ terminals, Connected es a c → c = a ∨ c = b := by
  let cs := es.foldl joinComponents (singletons vs)
  obtain ⟨block, hb, hab⟩ := List.mem_flatten.mp ((fold_flatten_vertices vs es).mem_iff.mpr (subset ha))
  let hits := terminals.filter block.contains
  have aHit : a ∈ hits := List.mem_filter.mpr ⟨ha, by simpa using hab⟩
  have positive : hits.length ≠ 0 := Nat.ne_of_gt (List.length_pos_of_mem aHit)
  have len : hits.length = 2 :=
    (terminals_in_component vs es terminals nd nt valid spec hb).resolve_left positive
  obtain ⟨before, after, split⟩ := List.append_of_mem aHit
  have rest : (before ++ after).length = 1 := by rw [split] at len; simp at len ⊢; omega
  obtain ⟨b, singleton⟩ := List.length_eq_one_iff.mp rest
  have pair : hits.Perm [a,b] := by
    rw [split, ← singleton]
    exact List.perm_middle
  have bHit : b ∈ hits := pair.mem_iff.mpr (by simp)
  have both := List.mem_filter.mp bHit
  have notEq : b ≠ a := by
    have ndPair := pair.nodup_iff.mp (nt.filter _)
    simpa [eq_comm] using ndPair
  have conn : Connected es a b := (together_fold_iff_connected es vs nd valid (subset ha)).mp
    ⟨block, hb, hab, by simpa using both.2⟩
  refine ⟨b, both.1, notEq, conn, ?_⟩
  intro c hc path
  have hcb := (path_stays_in_block (block_closed nd valid hb) path).mp hab
  have cHit : c ∈ hits := List.mem_filter.mpr ⟨hc, by simpa using hcb⟩
  simpa using pair.mem_iff.mp cHit

private theorem append_valid (vs : List Vertex) (es extra : List Edge)
    (valid : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs)
    (newValid : ∀ e ∈ extra, e.1 ∈ vs ∧ e.2 ∈ vs) :
    ∀ e ∈ es ++ extra, e.1 ∈ vs ∧ e.2 ∈ vs := fun e he =>
  (List.mem_append.mp he).elim (valid e) (newValid e)

private theorem follows_old (es extra : List Edge) {a b : Vertex} (h : Connected es a b) :
    Connected (es ++ extra) a b :=
  Connected.map id _ _ (fun _ he => .edge (List.mem_append_left _ he)) h

private theorem count_append_connected (vs : List Vertex) (es extra : List Edge)
    (nd : vs.Nodup) (valid : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs)
    (newValid : ∀ e ∈ extra, e.1 ∈ vs ∧ e.2 ∈ vs)
    (redundant : ∀ e ∈ extra, Connected es e.1 e.2) :
    graphComponentCount vs (es ++ extra) = graphComponentCount vs es := by
  apply graphComponentCount_congr _ _ _ nd (append_valid _ _ _ valid newValid) valid
  intro a b
  exact ⟨Connected.map id _ _ (fun e he => (List.mem_append.mp he).elim
    (fun h => .edge h) (redundant e)), follows_old es extra⟩

private theorem flip_last (vs : List Vertex) (es : List Edge) (a b : Vertex)
    (nd : vs.Nodup) (valid : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs)
    (ha : a ∈ vs) (hb : b ∈ vs) :
    graphComponentCount vs (es ++ [(a,b)]) = graphComponentCount vs (es ++ [(b,a)]) := by
  apply graphComponentCount_congr _ _ _ nd
    (append_valid _ _ _ valid (by simp [ha,hb])) (append_valid _ _ _ valid (by simp [ha,hb]))
  have pass (x y : Vertex) {s t : Vertex} (path : Connected (es ++ [(x,y)]) s t) :
      Connected (es ++ [(y,x)]) s t := by
    apply Connected.map id _ _ ?_ path
    intro e he
    rcases List.mem_append.mp he with old | new
    · exact .edge (List.mem_append_left _ old)
    · cases List.mem_singleton.mp new
      exact (Connected.edge (List.mem_append_right _ List.mem_cons_self)).symm
  exact fun _ _ => ⟨pass a b, pass b a⟩

private theorem two_pair_counts (vs : List Vertex) (es : List Edge) (a b c d : Vertex)
    (nd : vs.Nodup) (valid : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs)
    (ha : a ∈ vs) (hb : b ∈ vs) (hc : c ∈ vs) (hd : d ∈ vs)
    (pairA : Connected es a b) (pairC : Connected es c d) (sep : ¬ Connected es a c) :
    graphComponentCount vs (es ++ [(a,b),(c,d)]) = graphComponentCount vs es ∧
      graphComponentCount vs (es ++ [(a,c),(b,d)]) + 1 = graphComponentCount vs es ∧
      graphComponentCount vs (es ++ [(a,d),(b,c)]) + 1 = graphComponentCount vs es := by
  have bridge (u v : Vertex) (hu : u ∈ vs) (hv : v ∈ vs)
      (pair : Connected es u v) (off : ¬ Connected es a u) :
      graphComponentCount vs (es ++ [(a,u),(b,v)]) + 1 = graphComponentCount vs es := by
    have step : Connected (es ++ [(a,u)]) a u := .edge (List.mem_append_right _ List.mem_cons_self)
    have path := (follows_old es [(a,u)] pairA.symm).trans (step.trans (follows_old es [(a,u)] pair))
    have valid' := append_valid vs es [(a,u)] valid (by simp [ha,hu])
    have eq := count_append_connected vs (es ++ [(a,u)]) [(b,v)] nd valid' (by simp [hb,hv])
      (by intro e he; cases List.mem_singleton.mp he; exact path)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at eq
    rw [eq]
    exact graphComponentCount_append_bridge vs es nd valid ha hu off
  refine ⟨count_append_connected vs es [(a,b),(c,d)] nd valid (by simp [ha,hb,hc,hd]) ?_,
    bridge c d hc hd pairC sep, bridge d c hd hc pairC.symm (fun p => sep (p.trans pairC.symm))⟩
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact pairA
  · exact pairC

/-- Among the three pairwise reconnections of four degree-one terminals
in an otherwise degree-two graph, one gives an extra component and the
other two have the same count. -/
theorem four_terminal_counts (vs : List Vertex) (es : List Edge) (a b c d : Vertex)
    (nd : vs.Nodup) (nt : [a,b,c,d].Nodup)
    (valid : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs)
    (spec : ∀ x ∈ vs, degree es x = if x ∈ [a,b,c,d] then 1 else 2)
    (subset : [a,b,c,d] ⊆ vs) :
    let ab := graphComponentCount vs (es ++ [(a,b),(c,d)])
    let ac := graphComponentCount vs (es ++ [(a,c),(b,d)])
    let ad := graphComponentCount vs (es ++ [(a,d),(b,c)])
    (ab = ac + 1 ∧ ac = ad) ∨ (ac = ab + 1 ∧ ab = ad) ∨ (ad = ab + 1 ∧ ab = ac) := by
  have partner {u : Vertex} (hu : u ∈ [a,b,c,d]) := terminal_partner vs es [a,b,c,d] nd nt valid spec subset hu
  obtain ⟨z, hz, ne, p, only⟩ := partner (u := a) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  have distinct := nt
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or] at distinct
  have hA := subset (List.mem_cons_self ..)
  have hB : b ∈ vs := subset (by simp)
  have hC : c ∈ vs := subset (by simp)
  have hD : d ∈ vs := subset (by simp)
  have separate (x : Vertex) (hx : x ∈ [a,b,c,d]) (na : x ≠ a) (nz : x ≠ z) :
      ¬ Connected es a x :=
    fun path => (only x hx path).elim na nz
  have pairOther {u v : Vertex} (hu : u ∈ [a,b,c,d])
      (away : ¬ Connected es a u)
      (last : ∀ w ∈ [a,b,c,d], w ≠ a → w ≠ z → w ≠ u → w = v) :
      Connected es u v := by
    obtain ⟨w, hw, different, path, _⟩ := partner hu
    have wa : w ≠ a := fun eq => away ((eq ▸ path).symm)
    have wz : w ≠ z := fun eq => away (p.trans (eq ▸ path).symm)
    simpa only [last w hw wa wz different] using path
  dsimp only
  rcases hz with eq | eq | eq | eq
  · exact (ne eq).elim
  · subst z
    have off := separate c (by simp) (Ne.symm distinct.1.2.1) (Ne.symm distinct.2.1.1)
    have hc : Connected es c d := pairOther (by simp) off (by
      intro w hw wa wb wc
      simpa [wa,wb,wc] using hw)
    obtain ⟨x,y,z⟩ := two_pair_counts vs es a b c d nd valid hA hB hC hD p hc off
    exact .inl ⟨x.trans y.symm, by omega⟩
  · subst z
    have off := separate b (by simp) (Ne.symm distinct.1.1) distinct.2.1.1
    have hb : Connected es b d := pairOther (by simp) off (by
      intro w hw wa wc wb
      simpa [wa,wb,wc] using hw)
    obtain ⟨x,y,z⟩ := two_pair_counts vs es a c b d nd valid hA hC hB hD p hb off
    have flip := flip_last vs (es ++ [(a,d)]) c b nd
      (append_valid _ _ _ valid (by simp [hA,hD])) hC hB
    simp only [List.append_assoc, List.cons_append, List.nil_append] at flip
    rw [flip] at z
    exact .inr (.inl ⟨x.trans y.symm, by omega⟩)
  · subst z
    have off := separate b (by simp) (Ne.symm distinct.1.1) distinct.2.1.2
    have hb : Connected es b c := pairOther (by simp) off (by
      intro w hw wa wd wb
      simpa [wa,wb,wd] using hw)
    obtain ⟨x,y,z⟩ := two_pair_counts vs es a d b c nd valid hA hD hB hC p hb off
    have flip₁ := flip_last vs (es ++ [(a,b)]) d c nd
      (append_valid _ _ _ valid (by simp [hA,hB])) hD hC
    have flip₂ := flip_last vs (es ++ [(a,c)]) d b nd
      (append_valid _ _ _ valid (by simp [hA,hC])) hD hB
    simp only [List.append_assoc, List.cons_append, List.nil_append] at flip₁ flip₂
    rw [flip₁] at y
    rw [flip₂] at z
    exact .inr (.inr ⟨x.trans y.symm, by omega⟩)

end Jones.ComponentGraph.DegreeTwo
