import Proofs.ComponentGraph
import Proofs.ComponentLayout

/-! Attach a row of fresh vertices to specified vertices in a frontier. -/

namespace Jones.ComponentFrontier

open ComponentGraph

private def meets (e : Edge) (c : List Vertex) : Bool := c.contains e.1 || c.contains e.2

private theorem join_eq_filter (e : Edge) (cs : Components) :
    joinComponents cs e = (cs.filter (meets e)).flatten :: cs.filter (not ∘ meets e) := by
  rw [joinComponents,List.partition_eq_filter_filter]
  rfl

/-- A merge leaves components disjoint from both endpoints untouched. -/
theorem join_append_disjoint (cs ds : Components) (e : Edge)
    (ha : e.1 ∉ ds.flatten) (hb : e.2 ∉ ds.flatten) :
    joinComponents (cs ++ ds) e = joinComponents cs e ++ ds := by
  have miss (c : List Vertex) (hc : c ∈ ds) : meets e c = false := by
    have no_a : e.1 ∉ c := fun hm => ha (List.mem_flatten.mpr ⟨c,hc,hm⟩)
    have no_b : e.2 ∉ c := fun hm => hb (List.mem_flatten.mpr ⟨c,hc,hm⟩)
    simp [meets,no_a,no_b]
  have disjoint : ds.filter (meets e) = [] := List.filter_eq_nil_iff.mpr (by simpa using miss)
  have retained : ds.filter (not ∘ meets e) = ds := List.filter_eq_self.mpr (by simpa using miss)
  simp [join_eq_filter,List.filter_append,disjoint,retained]

private def appendLeaf (e : Edge) (c : List Vertex) : List Vertex :=
  if e.1 ∈ c then c ++ [e.2] else c

private theorem join_leaf (cs : Components) (e : Edge) (hn : cs.flatten.Nodup)
    (ha : e.1 ∈ cs.flatten) (hb : e.2 ∉ cs.flatten) :
    LayoutEq (joinComponents (cs ++ [[e.2]]) e) (cs.map (appendLeaf e)) := by
  obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp ha
  let rest := cs.erase c
  have split : cs.Perm (c :: rest) := List.perm_cons_erase hc
  have flat := split.flatten
  have distinct := List.nodup_append.mp (show (c ++ rest.flatten).Nodup from flat.nodup_iff.mp hn)
  have a_rest : e.1 ∉ rest.flatten := fun he => distinct.2.2 _ hm _ he rfl
  have b_rest : e.2 ∉ rest.flatten := fun he => hb (flat.mem_iff.mpr (List.mem_append_right _ he))
  have reorder : (cs ++ [[e.2]]).Perm ([c,[e.2]] ++ rest) :=
    (split.append_right _).trans (List.Perm.cons c (List.perm_append_comm (l₁ := rest) (l₂ := [[e.2]])))
  have joined := (LayoutEq.of_perm reorder).join e
  rw [join_append_disjoint _ _ _ a_rest b_rest] at joined
  have head : joinComponents [c,[e.2]] e = [c ++ [e.2]] := by
    simp [join_eq_filter,meets,hm]
  rw [head] at joined
  refine joined.trans (LayoutEq.of_perm ?_)
  have tail : rest.map (appendLeaf e) = rest := by
    refine (List.map_inj_left.mpr ?_).trans (List.map_id rest)
    intro d hd
    have no_a : e.1 ∉ d := fun ea => a_rest (List.mem_flatten.mpr ⟨d,hd,ea⟩)
    simp [appendLeaf,no_a]
  have moved := split.map (appendLeaf e)
  simpa only [List.map_cons,tail,appendLeaf,ite_eq_left hm,List.singleton_append] using moved.symm

/-- Attach distinct fresh leaves to a partition, retaining all original vertices. -/
theorem fold_attach_leaves (links : List Edge) (cs : Components) (hn : cs.flatten.Nodup)
    (parents : ∀ e ∈ links, e.1 ∈ cs.flatten) (fresh : ∀ e ∈ links, e.2 ∉ cs.flatten)
    (leaves : (links.map Prod.snd).Nodup) :
    LayoutEq (links.foldl joinComponents (cs ++ links.map (fun e => [e.2])))
      (cs.map fun c => c ++ ((links.filter fun e => e.1 ∈ c).map Prod.snd)) := by
  induction links generalizing cs with
  | nil => simpa using LayoutEq.refl cs
  | cons e links ih =>
    let next := cs.map (appendLeaf e)
    have heParent := parents e List.mem_cons_self
    have heFresh := fresh e List.mem_cons_self
    have step := join_leaf cs e hn heParent heFresh
    have flat : next.flatten.Perm (cs.flatten ++ [e.2]) :=
      step.flatten_perm.symm.trans (by simpa using join_flatten_perm (cs ++ [[e.2]]) e)
    have nextNodup : next.flatten.Nodup := by
      apply flat.nodup_iff.mpr
      rw [List.nodup_append]
      refine ⟨hn,by simp,?_⟩
      intro a ha b hb eq
      rcases List.mem_singleton.mp hb with rfl
      exact heFresh (eq ▸ ha)
    rw [List.map_cons,List.nodup_cons] at leaves
    have stepFull : LayoutEq (joinComponents (cs ++ (e :: links).map (fun link => [link.2])) e)
        (next ++ links.map (fun link => [link.2])) := by
      rw [List.map_cons,← List.singleton_append,← List.append_assoc,join_append_disjoint]
      · exact step.append (LayoutEq.refl _)
      · intro bad
        obtain ⟨child,hchild,hm⟩ := List.mem_flatten.mp bad
        obtain ⟨link,hl,rfl⟩ := List.mem_map.mp hchild
        have eq := List.mem_singleton.mp hm
        exact fresh link (List.mem_cons_of_mem _ hl) (eq ▸ heParent)
      · intro bad
        obtain ⟨child,hchild,hm⟩ := List.mem_flatten.mp bad
        obtain ⟨link,hl,rfl⟩ := List.mem_map.mp hchild
        have eq := List.mem_singleton.mp hm
        exact leaves.1 (List.mem_map.mpr ⟨link,hl,eq.symm⟩)
    have remaining := ih next nextNodup
      (fun link hl => flat.mem_iff.mpr (List.mem_append_left _ (parents link (List.mem_cons_of_mem _ hl))))
      (fun link hl bad => by
        rcases List.mem_append.mp (flat.mem_iff.mp bad) with bad | bad
        · exact fresh link (List.mem_cons_of_mem _ hl) bad
        · exact leaves.1 (List.mem_map.mpr ⟨link,hl,List.mem_singleton.mp bad⟩)) leaves.2
    refine ((stepFull.fold links).trans remaining).trans (LayoutEq.of_perm (List.Perm.of_eq ?_))
    dsimp [next]
    rw [List.map_map]
    apply List.map_inj_left.mpr
    intro c hc
    have same : (links.filter fun link => link.1 ∈ c ++ [e.2]) = links.filter (fun link => link.1 ∈ c) := by
      apply List.filter_congr
      intro link hl
      have ne : link.1 ≠ e.2 := fun eq => heFresh (eq ▸ parents link (List.mem_cons_of_mem _ hl))
      simp [ne]
    by_cases hit : e.1 ∈ c
    · simp only [Function.comp_apply,appendLeaf,ite_eq_left hit,same,List.filter_cons,
        decide_eq_true_eq,List.map_cons,List.append_assoc,List.singleton_append]
    · simp [appendLeaf,hit]

end Jones.ComponentFrontier
