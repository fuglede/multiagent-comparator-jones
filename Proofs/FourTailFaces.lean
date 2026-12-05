import Proofs.ComponentGraph

/-!
# The Khovanov saddle square on four cut paths

The paths have indices 0,1,2,3. A permutation tells which tail is reached
from each head. The two saddles exchange outgoing heads at 0,1 and 2,3.
Use one Boolean label per tail, with labels required to be constant
along each permutation cycle. True denotes X.
-/

namespace Jones.Khovanov.FourTailFaces

abbrev Port := Fin 4
abbrev Quad (α : Type) := α × α × α × α
abbrev Permutation := Quad Port
abbrev Labels := Quad Bool

def Quad.get (v : Quad α) : Port → α
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | _ => v.2.2.2

def Quad.toList (v : Quad α) : List α := [v.1, v.2.1, v.2.2.1, v.2.2.2]

def quads (xs : List α) : List (Quad α) :=
  xs.flatMap fun a => xs.flatMap fun b => xs.flatMap fun c => xs.map fun d => (a, b, c, d)

private theorem mem_quads {xs : List α} (all : ∀ x, x ∈ xs) (q : Quad α) :
    q ∈ quads xs := by
  rcases q with ⟨a, b, c, d⟩
  exact List.mem_flatMap.mpr ⟨a, all a, List.mem_flatMap.mpr ⟨b, all b,
    List.mem_flatMap.mpr ⟨c, all c, List.mem_map.mpr ⟨d, all d, rfl⟩⟩⟩⟩

def ports : List Port := List.finRange 4

theorem mem_ports (i : Port) : i ∈ ports := by
  simp [ports]

def labels : List Labels := quads [false, true]

def isPermutation (p : Permutation) : Bool := decide p.toList.Nodup

inductive Saddle where
  | first
  | second
  deriving DecidableEq

def Saddle.left : Saddle → Port
  | .first => 0
  | .second => 2

def Saddle.right : Saddle → Port
  | .first => 1
  | .second => 3

def switch (p : Permutation) : Saddle → Permutation
  | .first => (p.2.1, p.1, p.2.2.1, p.2.2.2)
  | .second => (p.1, p.2.1, p.2.2.2, p.2.2.1)

theorem switch_commute (p : Permutation) :
    switch (switch p .first) .second = switch (switch p .second) .first := rfl

/-- An orbit of a permutation of four points is read by taking at most
three successor steps. -/
def sameCycle (p : Permutation) (i j : Port) : Bool :=
  let a := p.get i
  let b := p.get a
  let c := p.get b
  j == i || j == a || j == b || j == c

def constantOnCycles (p : Permutation) (l : Labels) : Bool :=
  ports.all fun a => l.get a == l.get (p.get a)

theorem constantOnCycles_iff (p : Permutation) (l : Labels) :
    constantOnCycles p l = true ↔
      ∀ a b, sameCycle p a b = true → l.get a = l.get b := by
  constructor
  · intro hm a b hb
    have step (i : Port) : l.get i = l.get (p.get i) :=
      beq_iff_eq.mp (List.all_eq_true.mp hm i (mem_ports i))
    simp only [sameCycle, Bool.or_eq_true, beq_iff_eq] at hb
    rcases hb with ((rfl | rfl) | rfl) | rfl
    · rfl
    · exact step _
    · exact (step _).trans (step _)
    · exact (step _).trans ((step _).trans (step _))
  · intro h
    apply List.all_eq_true.mpr
    intro a _
    exact beq_iff_eq.mpr (h a (p.get a) (by simp [sameCycle]))

def unfixed (p : Permutation) (s : Saddle) (i : Port) : Bool :=
  sameCycle p s.left i || sameCycle p s.right i

/-- The nonzero labels of multiplication or comultiplication. True denotes X. -/
def saddleRule (isSplit xa xb ya yb : Bool) : Bool :=
  if isSplit then
    if xa then ya && yb else ya != yb
  else
    !(xa && xb) && ya == (xa || xb)

/-- The nonzero coefficient test for one merge or split. Unaffected
circles keep their old label. -/
def allowed (p : Permutation) (s : Saddle) (input output : Labels) : Bool :=
  let a := s.left
  let b := s.right
  constantOnCycles p input &&
    constantOnCycles (switch p s) output &&
    (ports.all fun i => unfixed p s i || input.get i == output.get i) &&
    saddleRule (sameCycle p a b) (input.get a) (input.get b) (output.get a) (output.get b)

def images (p : Permutation) (s : Saddle) (input : Labels) : List Labels :=
  labels.filter (allowed p s input)

/-- List of outputs of a length-two path, with multiplicity. -/
def twoSaddles (p : Permutation) (s t : Saddle) (input : Labels) : List Labels :=
  (images p s input).flatMap (images (switch p s) t)

def permutations : List Permutation :=
  (quads ports).filter isPermutation

private theorem finite_face_check :
    permutations.all (fun p =>
      labels.all (fun l =>
        (twoSaddles p .first .second l).isPerm (twoSaddles p .second .first l))) = true := by
  decide +kernel

/-- Every four-tail saddle square has equal unsigned coefficients on the
two paths. Multiplicity is preserved before any reduction modulo two. -/
theorem face_commutes (p : Permutation) (hp : isPermutation p = true) (l : Labels) :
    (twoSaddles p .first .second l).Perm (twoSaddles p .second .first l) := by
  have hm : p ∈ permutations := List.mem_filter.mpr ⟨mem_quads mem_ports p, hp⟩
  have hl : l ∈ labels := mem_quads (by intro b; cases b <;> decide) l
  exact List.isPerm_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp finite_face_check p hm) l hl)

private theorem mem_permutations (p : Permutation) (hp : isPermutation p = true) :
    p ∈ permutations :=
  List.mem_filter.mpr ⟨mem_quads mem_ports p, hp⟩

theorem mem_labels (l : Labels) : l ∈ labels :=
  mem_quads (by intro b; cases b <;> decide) l

theorem switch_isPermutation (p : Permutation) (hp : isPermutation p = true) (s : Saddle) :
    isPermutation (switch p s) = true := by
  have hn : p.toList.Nodup := of_decide_eq_true hp
  apply decide_eq_true
  rcases p with ⟨a,b,c,d⟩
  cases s
  · exact (List.Perm.swap a b [c,d]).nodup_iff.mpr hn
  · exact ((List.Perm.swap c d []).cons b |>.cons a).nodup_iff.mpr hn

theorem sameCycle_refl (p : Permutation) (a : Port) :
    sameCycle p a a = true := by
  simp [sameCycle]

theorem sameCycle_step (p : Permutation) (a : Port) :
    sameCycle p a (p.get a) = true := by
  simp [sameCycle]

private def cycleLaws (p : Permutation) : Bool :=
  ports.all fun a => ports.all fun b =>
    (!(sameCycle p a b) || sameCycle p b a) &&
      ports.all fun c => (!(sameCycle p a b && sameCycle p b c) || sameCycle p a c)

private theorem cycleLaws_checked : permutations.all cycleLaws = true := by decide +kernel

theorem sameCycle_symm (p : Permutation) (hp : isPermutation p = true) {a b : Port}
    (h : sameCycle p a b = true) : sameCycle p b a = true := by
  have hp := List.all_eq_true.mp cycleLaws_checked p (mem_permutations p hp)
  unfold cycleLaws at hp
  have hab := List.all_eq_true.mp (List.all_eq_true.mp hp a (mem_ports a)) b (mem_ports b)
  simp only [Bool.and_eq_true] at hab
  simpa [h] using hab.1

theorem sameCycle_trans (p : Permutation) (hp : isPermutation p = true) {a b c : Port}
    (hab : sameCycle p a b = true) (hbc : sameCycle p b c = true) :
    sameCycle p a c = true := by
  have hp := List.all_eq_true.mp cycleLaws_checked p (mem_permutations p hp)
  unfold cycleLaws at hp
  have hab' := List.all_eq_true.mp (List.all_eq_true.mp hp a (mem_ports a)) b (mem_ports b)
  simp only [Bool.and_eq_true] at hab'
  have hc := List.all_eq_true.mp hab'.2 c (mem_ports c)
  simpa [hab, hbc] using hc

def portVertex (a : Port) : Vertex := (0, a.val)

def portEdges (p : Permutation) : List Edge :=
  ports.map fun a => (portVertex a, portVertex (p.get a))

private def fromVertex (v : Vertex) : Port := ⟨v.2 % 4, Nat.mod_lt _ (by decide)⟩

private theorem fromVertex_portVertex (i : Port) : fromVertex (portVertex i) = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

/-- On four tails, the finite orbit predicate exactly matches the undirected
graph connectivity used in the cut quotient. -/
theorem sameCycle_iff_connected (p : Permutation) (hp : isPermutation p = true) (a b : Port) :
    sameCycle p a b = true ↔ ComponentGraph.Connected (portEdges p) (portVertex a) (portVertex b) := by
  constructor
  · intro hm
    have step (i : Port) : ComponentGraph.Connected (portEdges p) (portVertex i) (portVertex (p.get i)) :=
      .edge (List.mem_map.mpr ⟨i, mem_ports i, rfl⟩)
    simp only [sameCycle, Bool.or_eq_true, beq_iff_eq] at hm
    rcases hm with ((rfl | rfl) | rfl) | rfl
    · exact .refl _
    · exact step a
    · exact (step a).trans (step _)
    · exact (step a).trans ((step _).trans (step _))
  · intro h
    suffices aux : ∀ {x y : Vertex}, ComponentGraph.Connected (portEdges p) x y →
        sameCycle p (fromVertex x) (fromVertex y) = true by
      simpa only [fromVertex_portVertex] using aux h
    intro x y he
    induction he with
    | refl _ => exact sameCycle_refl p _
    | edge h =>
      obtain ⟨i, _, hE⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at hE
      rcases hE with ⟨rfl, rfl⟩
      simpa only [fromVertex_portVertex] using sameCycle_step p i
    | symm _ ih => exact sameCycle_symm p hp ih
    | trans _ _ ih₁ ih₂ => exact sameCycle_trans p hp ih₁ ih₂

def saddles : List Saddle := [.first,.second]

private theorem mem_saddles (s : Saddle) : s ∈ saddles := by cases s <;> decide

private def respectsMark (p : Permutation) : Bool :=
  saddles.all fun s => labels.all fun input => (images p s input).all fun output =>
    ports.all fun m => !input.get m || output.get m

private theorem mark_check : permutations.all respectsMark = true := by decide +kernel

/-- The subcomplex with X on the marked component is preserved. The mark
may belong to any of the four cut paths. -/
theorem marked_preserved (p : Permutation) (hp : isPermutation p = true) (s : Saddle)
    {input output : Labels} {m : Port} (image : output ∈ images p s input)
    (mark : input.get m = true) : output.get m = true := by
  have checked := List.all_eq_true.mp mark_check p (mem_permutations p hp)
  unfold respectsMark at checked
  have hs := List.all_eq_true.mp checked s (mem_saddles s)
  have hi := List.all_eq_true.mp hs input (mem_labels input)
  have ho := List.all_eq_true.mp hi output image
  simpa [mark] using List.all_eq_true.mp ho m (mem_ports m)

/-- The marked subcomplex retains only labels with X on the marked path. -/
def reducedImages (p : Permutation) (s : Saddle) (m : Port) (input : Labels) : List Labels :=
  if input.get m then (images p s input).filter (fun l => l.get m) else []

private theorem reducedImages_eq (p : Permutation) (hp : isPermutation p = true) (s : Saddle)
    (m : Port) (input : Labels) (mark : input.get m = true) :
    reducedImages p s m input = images p s input := by
  simp only [reducedImages, mark, ite_true]
  exact List.filter_eq_self.mpr fun _ image => marked_preserved p hp s image mark

def reducedTwoSaddles (p : Permutation) (s t : Saddle) (m : Port) (input : Labels) : List Labels :=
  (reducedImages p s m input).flatMap (reducedImages (switch p s) t m)

private theorem reducedTwoSaddles_eq (p : Permutation) (hp : isPermutation p = true)
    (s t : Saddle) (m : Port) (input : Labels) (mark : input.get m = true) :
    reducedTwoSaddles p s t m input = twoSaddles p s t input := by
  unfold reducedTwoSaddles twoSaddles
  rw [reducedImages_eq p hp s m input mark]
  simp only [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro l hl
  exact reducedImages_eq _ (switch_isPermutation p hp s) t m l
    (marked_preserved p hp s hl mark)

/-- The reduced unsigned face commutes, keeping the multiplicity of each
output. If the mark is outside all four cut paths the unreduced face
applies multiplicatively on the separate marked circle. -/
theorem reduced_face_commutes (p : Permutation) (hp : isPermutation p = true)
    (m : Port) (l : Labels) :
    (reducedTwoSaddles p .first .second m l).Perm (reducedTwoSaddles p .second .first m l) := by
  cases mark : l.get m
  · simp [reducedTwoSaddles, reducedImages, mark]
  · rw [reducedTwoSaddles_eq p hp .first .second m l mark,
      reducedTwoSaddles_eq p hp .second .first m l mark]
    exact face_commutes p hp l

theorem four_cases (a : Port) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  have ha := a.isLt
  have values : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
  rcases values with h | h | h | h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (.inl (Fin.ext h)))
  · exact .inr (.inr (.inr (Fin.ext h)))

def Quad.ofFunction (f : Port → α) : Quad α := (f 0, f 1, f 2, f 3)

theorem Quad.get_ofFunction (f : Port → α) (a : Port) :
    (Quad.ofFunction f).get a = f a := by
  rcases four_cases a with rfl | rfl | rfl | rfl <;> rfl

theorem ofFunction_isPermutation (f : Port → Port)
    (inj : ∀ a b, f a = f b → a = b) : isPermutation (Quad.ofFunction f) = true := by
  apply decide_eq_true
  change (ports.map f).Nodup
  have hn : ports.Nodup := by decide
  exact List.pairwise_map.mpr (hn.imp (fun ne eq => ne (inj _ _ eq)))

/-- The transposition of the two ports for this saddle. -/
def flipPort (s : Saddle) (i : Port) : Port :=
  if i = s.left then s.right else if i = s.right then s.left else i

theorem get_switch (p : Permutation) (s : Saddle) (i : Port) :
    (switch p s).get i = p.get (flipPort s i) := by
  rcases four_cases i with rfl | rfl | rfl | rfl <;> cases s <;> rfl

end Jones.Khovanov.FourTailFaces
