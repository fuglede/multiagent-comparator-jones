import Proofs.ExactJonesMatchingRows
import Proofs.ExactJonesMatchingCap

/-! A cap-cup row has the array splice and loop flag as its graph model. -/

namespace Jones.ExactEvaluator

open BoundaryMatchingTransfer ComponentFrontier

private theorem vertex_top (n r j : Nat) (hj : j < n) :
    matchingVertex n r j = (0,j) := by simp [matchingVertex,matchingEndpoint,hj]

private theorem vertex_bottom (n r j : Nat) : matchingVertex n r (n+j) = (r,j) := by
  have ge : ¬ n+j < n := by omega
  simp [matchingVertex,matchingEndpoint,ge]

private theorem bypass_vertex (i : Fin n) (hr : 0 < r) (j : Nat) (hj : j < 2*(n+1))
    (off_a : j ≠ n+1+i.val) (off_b : j ≠ n+1+i.val+1) :
    throughVertex r (bypassColumns i) (matchingVertex (n+1) r j) = [matchingVertex (n+1) (r+1) j] := by
  by_cases top : j < n+1
  · simp [vertex_top (n+1) r j top,vertex_top (n+1) (r+1) j top,throughVertex_top hr]
  · have eq : n+1+(j-(n+1)) = j := by omega
    have bound : j-(n+1) < n+1 := by omega
    have col_a : j-(n+1) ≠ i.val := by omega
    have col_b : j-(n+1) ≠ i.val+1 := by omega
    have mem := (mem_bypassColumns i (j-(n+1))).mpr ⟨bound,col_a,col_b⟩
    rw [← eq,vertex_bottom,vertex_bottom,throughVertex_bottom hr,ite_eq_left mem]

private theorem cap_vertex (i : Fin n) (hr : 0 < r) :
    throughVertex r (bypassColumns i) (r,i.val) = [] ∧
      throughVertex r (bypassColumns i) (r,i.val+1) = [] := by
  simp [throughVertex_bottom hr]

private theorem cap_rest_transport (i : Fin n) (hr : 0 < r) (h : MatchingValid (n+1) m) :
    let rest := capRest (n+1) m (n+1+i.val) (n+1+i.val+1)
    ((rest.map (List.map (matchingVertex (n+1) r))).map (List.flatMap (throughVertex r (bypassColumns i)))) =
      rest.map (List.map (matchingVertex (n+1) (r+1))) := by
  dsimp
  rw [List.map_map]
  apply List.map_inj_left.mpr
  intro c hc
  obtain ⟨hpair,off_a,off_b⟩ := (mem_capRest _ _ _ _ _).mp hc
  obtain ⟨j,hj,hsmall,rfl⟩ := (pairRows_mem _ _ _).mp hpair
  have off (x : Nat) (hx : x ∈ [j,m[j]!]) : x ≠ n+1+i.val ∧ x ≠ n+1+i.val+1 :=
    ⟨fun eq => off_a (eq ▸ hx),fun eq => off_b (eq ▸ hx)⟩
  have disjointJ := off j List.mem_cons_self
  have disjointP := off m[j]! (by simp)
  simp [bypass_vertex i hr j hj disjointJ.1 disjointJ.2,
    bypass_vertex i hr _ (h.partner_lt j hj) disjointP.1 disjointP.2]

/-- The diagram layout after a cap-cup row is the new matching plus its closed loop slot. -/
theorem matching_next_cap (i : Fin n) (h : MatchingValid (n+1) m) (hr : 0 < r) :
    let (next,looped) := addCup m (n+1) i.val
    LayoutEq (advance n r i .capCup (boundary r (matchingDiagram (n+1) m)))
      (boundary (r+1) (matchingDiagram (n+1) next) ++ List.replicate looped.toNat []) := by
  let width := n+1
  let a := width+i.val
  let b := a+1
  let va := (r,i.val)
  let vb := (r,i.val+1)
  let cap : Edge := (va,vb)
  let cup := [(r+1,i.val),(r+1,i.val+1)]
  let rest := capRest width m a b
  let new := (addCup m width i.val).1
  let oldV := matchingVertex width r
  let newV := matchingVertex width (r+1)
  let restOld := rest.map (List.map oldV)
  let restNew := rest.map (List.map newV)
  let cs := boundary r (matchingDiagram width m)
  let through := throughVertex r (bypassColumns i)
  have size := i.isLt
  have ha : a < 2*width := by dsimp [a,width]; omega
  have hb : b < 2*width := by dsimp [a,b,width]; omega
  have vaEq : oldV a = va := vertex_bottom _ _ _
  have vbEq : oldV b = vb := by simpa only [b,a,Nat.add_assoc] using vertex_bottom width r (i.val+1)
  have cupEq : [newV a,newV b] = cup := by
    simp only [newV,a,b,Nat.add_assoc,vertex_bottom,cup]
  have part := matchingDiagram_partition h hr
  have distinct := part.vertices.nodup_iff.mpr (matchingVertices_nodup width r hr)
  have parents (j : Nat) (hj : j < width) : (r,j) ∈ cs.flatten :=
    part.vertices.mem_iff.mpr (mem_matchingVertices _ _ _ hj).2
  have fresh (j : Nat) : (r+1,j) ∉ cs.flatten := by
    intro hm
    obtain ⟨k,_,ek⟩ := List.mem_map.mp (part.vertices.mem_iff.mp hm)
    have row := congrArg (fun v : Vertex => v.1) ek
    unfold matchingVertex matchingEndpoint at row
    split at row <;> simp at row
  have stage := project_cap_row r i cs distinct parents fresh
  have avoid (j : Nat) (hj : j = a ∨ j = b) : oldV j ∉ restOld.flatten := by
    intro hit
    obtain ⟨c,hc,hmem⟩ := List.mem_flatten.mp hit
    obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp hc
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp hmem
    rw [matchingVertex_injective width r hr eq] at hk
    have off := (mem_capRest _ _ _ _ _).mp hraw
    rcases hj with rfl | rfl
    · exact off.2.1 hk
    · exact off.2.2 hk
  have apart_a : cap.1 ∉ restOld.flatten := by
    change va ∉ restOld.flatten
    rw [← vaEq]
    exact avoid a (.inl rfl)
  have apart_b : cap.2 ∉ restOld.flatten := by
    change vb ∉ restOld.flatten
    rw [← vbEq]
    exact avoid b (.inr rfl)
  have transport : restOld.map (List.flatMap through) = restNew := cap_rest_transport i hr h
  have drops : through va = [] ∧ through vb = [] := cap_vertex i hr
  have drop_a : through va = [] := drops.1
  have drop_b : through vb = [] := drops.2
  have pairPerm (x y : Nat) : ((canonicalPair x y).map oldV).Perm [oldV x,oldV y] := (canonicalPair_perm x y).map _
  have cupLayout (rows : List (List Nat)) (perm : rows.Perm (canonicalPair a b :: rest)) :
      LayoutEq (rows.map (List.map newV)) (cup :: restNew) := by
    apply (LayoutEq.of_perm (perm.map _)).trans
    exact LayoutEq.cons (cupEq ▸ (canonicalPair_perm a b).map newV) (LayoutEq.refl _)
  by_cases loop : m[a]! = b
  · have rows := pairRows_split_loop h ha loop
    have same : new = m := addCup_eq_self m width i.val loop
    have flag : (addCup m width i.val).2 = true := by simp [addCup_loop,loop,a,b]
    have capLayout : LayoutEq cs ([va,vb] :: restOld) := by
      rw [show cs = _ from boundary_matchingDiagram width r m]
      apply (LayoutEq.of_perm (rows.map _)).trans
      exact LayoutEq.cons (vbEq ▸ vaEq ▸ pairPerm a b) (LayoutEq.refl _)
    have capJoin : joinComponents ([va,vb] :: restOld) cap = [va,vb] :: restOld := by
      change joinComponents ([[va,vb]] ++ restOld) cap = _
      rw [join_append_disjoint _ _ _ apart_a apart_b]
      simp [joinComponents,List.partition_eq_filter_filter,cap]
    have merged := (capLayout.join cap).flatMap_vertices through
    rw [capJoin,List.map_cons,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,
      drop_a,drop_b,List.nil_append,transport] at merged
    have after := stage.trans (LayoutEq.cons (List.Perm.refl cup) merged)
    have rearrange : (cup :: [] :: restNew).Perm ((cup :: restNew) ++ [[]]) :=
      List.Perm.cons cup (List.perm_append_comm (l₁ := [[]]) (l₂ := restNew))
    have target : LayoutEq (boundary (r+1) (matchingDiagram width m)) (cup :: restNew) := by
      rw [boundary_matchingDiagram]
      exact cupLayout _ rows
    change LayoutEq (advance n r i .capCup cs)
      (boundary (r+1) (matchingDiagram width new) ++ List.replicate (addCup m width i.val).2.toNat [])
    rw [same,flag]
    exact (after.trans (LayoutEq.of_perm rearrange)).trans (target.symm.append (LayoutEq.refl _))
  · let p := m[a]!
    let q := m[b]!
    have pa : p ≠ a := h.partner_ne a ha
    have pb : p ≠ b := loop
    have qa : q ≠ a := by
      intro eq
      have inv : m[q]! = b := h.partner_partner b hb
      rw [eq] at inv
      exact loop inv
    have qb : q ≠ b := h.partner_ne b hb
    have pStep : through (oldV p) = [newV p] := bypass_vertex i hr p (h.partner_lt a ha) pa pb
    have qStep : through (oldV q) = [newV q] := bypass_vertex i hr q (h.partner_lt b hb) qa qb
    have step := pairRows_split_splice h (i := i.val) (by omega) loop
    have flag : (addCup m width i.val).2 = false := by simp [addCup_loop,loop,a,b]
    have capLayout : LayoutEq cs ([va,oldV p] :: [vb,oldV q] :: restOld) := by
      rw [show cs = _ from boundary_matchingDiagram width r m]
      apply (LayoutEq.of_perm (step.1.map _)).trans
      exact LayoutEq.cons (vaEq ▸ pairPerm a p)
        (LayoutEq.cons (vbEq ▸ pairPerm b q) (LayoutEq.refl _))
    have capJoin : joinComponents ([va,oldV p] :: [vb,oldV q] :: restOld) cap =
        [va,oldV p,vb,oldV q] :: restOld := by
      change joinComponents ([[va,oldV p],[vb,oldV q]] ++ restOld) cap = _
      rw [join_append_disjoint _ _ _ apart_a apart_b]
      simp [joinComponents,List.partition_eq_filter_filter,cap]
    have merged := (capLayout.join cap).flatMap_vertices through
    rw [capJoin,List.map_cons,transport] at merged
    have reduced : ([va,oldV p,vb,oldV q] : List Vertex).flatMap through = [newV p,newV q] := by
      simp only [List.flatMap_cons,List.flatMap_nil,drop_a,drop_b,pStep,qStep,
        List.nil_append,List.append_nil,List.singleton_append]
    rw [reduced] at merged
    have after := stage.trans (LayoutEq.cons (List.Perm.refl cup) merged)
    have target : LayoutEq (boundary (r+1) (matchingDiagram width new))
        (cup :: [newV p,newV q] :: restNew) := by
      rw [boundary_matchingDiagram]
      apply (LayoutEq.of_perm (step.2.map _)).trans
      exact LayoutEq.cons (cupEq ▸ (canonicalPair_perm a b).map newV)
        (LayoutEq.cons ((canonicalPair_perm p q).map newV) (LayoutEq.refl _))
    change LayoutEq (advance n r i .capCup cs)
      (boundary (r+1) (matchingDiagram width new) ++ List.replicate (addCup m width i.val).2.toNat [])
    rw [flag]
    simpa using after.trans target.symm

private theorem capRest_identity (i : Fin n) :
    capRest (n+1) (identityMatching (n+1)) (n+1+i.val) (n+1+i.val+1) =
      (bypassColumns i).map (fun j => [j,n+1+j]) := by
  rw [capRest,pairRows_identity,List.filter_map]
  apply congrArg (List.map fun j => [j,n+1+j])
  unfold bypassColumns
  apply List.filter_congr
  intro j hj
  have jbound := List.mem_range.mp hj
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq,List.mem_cons,List.mem_nil_iff,or_false,
    Bool.and_eq_true,bne_iff_ne]
  omega

/-- The first cap-cup row connects the two upper and the two lower endpoints, with no interior loop. -/
theorem matching_first_cap (i : Fin n) :
    let (next,looped) := addCup (identityMatching (n+1)) (n+1) i.val
    LayoutEq (advance n 0 i .capCup (frontier n 0))
      (boundary 1 (matchingDiagram (n+1) next) ++ List.replicate looped.toNat []) := by
  let width := n+1
  let m := identityMatching width
  let a := width+i.val
  let b := a+1
  let cols := bypassColumns i
  let ca := (0,i.val)
  let cb := (0,i.val+1)
  let cap : Edge := (ca,cb)
  let cup := [(1,i.val),(1,i.val+1)]
  let cs := frontier n 0
  let rest := cols.map fun j => [(0,j)]
  let through := throughVertex 0 cols
  let restNew := (capRest width m a b).map (List.map (matchingVertex width 1))
  have iBound := i.isLt
  have ha : a < 2*width := by dsimp [a,width]; omega
  have hb : b < 2*width := by dsimp [a,b,width]; omega
  have gea : ¬ a < width := by dsimp [a]; omega
  have geb : ¬ b < width := by dsimp [a,b]; omega
  have pa : m[a]! = i.val := by rw [identityMatching_get width a ha,ite_eq_right gea]; dsimp [a]; omega
  have pb : m[b]! = i.val+1 := by rw [identityMatching_get width b hb,ite_eq_right geb]; dsimp [a,b]; omega
  have noLoop : m[a]! ≠ b := by rw [pa]; dsimp [a,b]; omega
  have flag : (addCup m width i.val).2 = false := by simp [addCup_loop,noLoop,a,b]
  have split := pairRows_split_splice (identityMatching_valid width) (i := i.val) (by omega) noLoop
  have newRows : (pairRows width (addCup m width i.val).1).Perm
      (canonicalPair a b :: canonicalPair i.val (i.val+1) :: capRest width m a b) := by
    have updated : (pairRows width (addCup m width i.val).1).Perm
        (canonicalPair a b :: canonicalPair m[a]! m[b]! :: capRest width m a b) := split.2
    rwa [pa,pb] at updated
  have distinct : cs.flatten.Nodup := by
    rw [frontier_flatten]
    exact List.nodup_range.map _ (fun j k distinct eq => distinct (congrArg Prod.snd eq))
  have parents (j : Nat) (hj : j < width) : (0,j) ∈ cs.flatten := by
    rw [frontier_flatten]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  have fresh (j : Nat) : (1,j) ∉ cs.flatten := by rw [frontier_flatten]; simp
  have stage := project_cap_row 0 i cs distinct parents fresh
  have apart (j : Nat) (hj : j ∉ cols) : (0,j) ∉ rest.flatten := by
    intro hit
    obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp hit
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    have eq : j = k := congrArg (fun v : Vertex => v.2) (List.mem_singleton.mp hm)
    exact hj (eq ▸ hk)
  have off_a : i.val ∉ cols := by simp [cols]
  have off_b : i.val+1 ∉ cols := by simp [cols]
  have capJoin : joinComponents ([ca] :: [cb] :: rest) cap = [ca,cb] :: rest := by
    change joinComponents ([[ca],[cb]] ++ rest) cap = _
    rw [join_append_disjoint _ _ _ (apart _ off_a) (apart _ off_b)]
    simp [joinComponents,List.partition_eq_filter_filter,cap]
  have old := ((LayoutEq.of_perm (frontier_cap_split 0 i)).join cap).flatMap_vertices through
  rw [capJoin,List.map_cons] at old
  have reduced : ([ca,cb] : List Vertex).flatMap through = [ca,cb] := by
    simp [ca,cb,through,throughVertex_top_first,off_a,off_b]
  have restTransport : rest.map (List.flatMap through) = restNew := by
    dsimp [rest,restNew]
    rw [capRest_identity,List.map_map,List.map_map]
    apply List.map_inj_left.mpr
    intro j hj
    have bound := (mem_bypassColumns i j).mp hj |>.1
    simp [width,through,throughVertex_top_first,hj,vertex_top (n+1) 1 j bound,vertex_bottom]
  rw [reduced,restTransport] at old
  have after := stage.trans (LayoutEq.cons (List.Perm.refl cup) old)
  have target : LayoutEq (boundary 1 (matchingDiagram width (addCup m width i.val).1))
      (cup :: [ca,cb] :: restNew) := by
    rw [boundary_matchingDiagram]
    apply (LayoutEq.of_perm (newRows.map _)).trans
    have cupEq : [matchingVertex width 1 a,matchingVertex width 1 b] = cup := by
      simp [cup,a,b,Nat.add_assoc,vertex_bottom]
    have capEq : [matchingVertex width 1 i.val,matchingVertex width 1 (i.val+1)] = [ca,cb] := by
      simp [ca,cb,vertex_top _ _ _ (show i.val < width by omega),vertex_top _ _ _ (show i.val+1 < width by omega)]
    exact LayoutEq.cons (cupEq ▸ (canonicalPair_perm a b).map (matchingVertex width 1))
      (LayoutEq.cons (capEq ▸ (canonicalPair_perm i.val (i.val+1)).map (matchingVertex width 1)) (LayoutEq.refl _))
  change LayoutEq (advance n 0 i .capCup cs)
    (boundary 1 (matchingDiagram width (addCup m width i.val).1) ++ List.replicate (addCup m width i.val).2.toNat [])
  rw [flag]
  simpa using after.trans target.symm

end Jones.ExactEvaluator
