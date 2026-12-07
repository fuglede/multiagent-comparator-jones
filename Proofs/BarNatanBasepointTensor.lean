import Proofs.BarNatanBasisChange

/-! Moving the reduction mark between two circles preserves the quantum
filtration after conjugating the idempotent relabeling to the monomial basis. -/

namespace Jones.Khovanov.BarNatanBasepointTensor

open ComponentGraph ChainBasis Linearization BarNatanLocalAlgebra
open BarNatanBasisChange (coefficient)

/-- Enumerate ordered labelings with any prescribed labels. -/
def fixedLabelings (fixed : List Vertex → Option Bool) : Components → List Labeling
  | [] => [[]]
  | c :: cs =>
    let branch (x : Bool) := (fixedLabelings fixed cs).map fun l => (c,x) :: l
    match fixed c with
    | some x => branch x
    | none => branch false ++ branch true

theorem mem_fixedLabelings_iff (fixed : List Vertex → Option Bool) (cs : Components) (l : Labeling) :
    l ∈ fixedLabelings fixed cs ↔ l.map Prod.fst = cs ∧
      ∀ p ∈ l, ∀ x, fixed p.1 = some x → p.2 = x := by
  induction cs generalizing l with
  | nil => cases l <;> simp [fixedLabelings]
  | cons c cs ih =>
    cases l with
    | nil => cases h : fixed c <;> simp [fixedLabelings, h]
    | cons p l =>
      rcases p with ⟨d,x⟩
      cases x <;> cases h : fixed c <;>
        simp [fixedLabelings, h, List.mem_map, ih, and_assoc] <;> grind

theorem fixedLabelings_nodup (fixed : List Vertex → Option Bool) (cs : Components) :
    (fixedLabelings fixed cs).Nodup := by
  induction cs with
  | nil => simp [fixedLabelings]
  | cons c cs ih =>
    have nd (x : Bool) : ((fixedLabelings fixed cs).map fun l => (c,x) :: l).Nodup :=
      List.pairwise_map.mpr (ih.imp (by simp))
    cases h : fixed c with
    | some x => simpa [fixedLabelings, h] using nd x
    | none =>
      simp only [fixedLabelings, h, List.nodup_append]
      refine ⟨nd false, nd true, ?_⟩
      intro a ha b hb eq
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp hb
      simp at eq

/-- Enumerate reduced circle labelings with a specified marked circle. -/
def labelingsAt (marked : List Vertex) (cs : Components) : List Labeling :=
  fixedLabelings (fun c => if c = marked then some true else none) cs

theorem mem_labelingsAt_iff (marked : List Vertex) (cs : Components) (l : Labeling) :
    l ∈ labelingsAt marked cs ↔ l.map Prod.fst = cs ∧ ∀ p ∈ l, p.1 = marked → p.2 = true := by
  rw [labelingsAt, mem_fixedLabelings_iff]
  apply and_congr_right
  intro _
  constructor
  · intro test p hp eq
    exact test p hp true (by simp [eq])
  · intro test p hp x hx
    split at hx
    · rename_i eq
      exact (test p hp eq).trans (Option.some.inj hx)
    · simp at hx

/-- Reduced label degree with the specified circle marked. -/
def degreeAt (marked : List Vertex) (l : Labeling) : Int :=
  (l.map fun (c,x) => if c = marked then 0 else labelWeight x).sum

/-- Leave all colors fixed when `keep` is true, and complement every
color otherwise. -/
def recolor (keep : Bool) (l : Labeling) : Labeling :=
  l.map fun (c,x) => (c, if keep then x else !x)

/-- Keep the idempotent labeling if the new mark is X. Otherwise
complement all colors, ensuring that the new mark becomes X. -/
def moveMark (new : List Vertex) (l : Labeling) : Labeling :=
  recolor ((l.lookup new).getD false) l

def constraints (old new : List Vertex) (keep : Bool) (c : List Vertex) : Option Bool :=
  if c = old then some true else if c = new then some keep else none

/-- A branch of the change of reduction mark. The old mark has color X.
The branch fixes the idempotent color of the new mark before recoloring. -/
def branchCoefficient (old new : List Vertex) (keep : Bool) (cs : Components) (s t : Labeling) : Bool :=
  sum (fixedLabelings (constraints old new keep) cs) fun u =>
    coefficient s u && coefficient (recolor keep u) t

/-- Matrix coefficient of the mark-change map in the monomial basis,
for distinct marked circles. -/
def rebaseCoefficient (old new : List Vertex) (cs : Components) (s t : Labeling) : Bool :=
  branchCoefficient old new false cs s t ^^ branchCoefficient old new true cs s t

private def localCoefficient (keep a b : Bool) : Bool :=
  ((changeBasis a false && changeBasis (if keep then false else true) b) ^^
   (changeBasis a true && changeBasis (if keep then true else false) b))

private theorem keep_local (a b : Bool) : localCoefficient true a b = (a == b) :=
  changeBasis_squared a b

private theorem local_degree (a b : Bool) (h : localCoefficient false a b = true) :
    if localCoefficient true a b then labelWeight a = labelWeight b
    else labelWeight a + 2 ≤ labelWeight b := by
  cases a <;> cases b <;> simp_all [localCoefficient, changeBasis, labelWeight]

private theorem local_keep_implies_flip (a b : Bool) (h : localCoefficient true a b = true) :
    localCoefficient false a b = true := by
  cases a <;> cases b <;> simp_all [localCoefficient, changeBasis]

private def otherFactor (old new : List Vertex) (keep : Bool) : Labeling → Labeling → Bool
  | (c,a) :: s, (_,b) :: t =>
    (if c = old ∨ c = new then true else localCoefficient keep a b) && otherFactor old new keep s t
  | [], [] => true
  | _, _ => false

private def otherDegree (old new : List Vertex) (s : Labeling) : Int :=
  (s.map fun (c,x) => if c = old ∨ c = new then 0 else labelWeight x).sum

private def atCircle (c : List Vertex) (f : Bool → Bool) (l : Labeling) : Bool :=
  match l.lookup c with
  | some x => f x
  | none => true

private theorem lookup_none {l : Labeling} {c : List Vertex} (absent : c ∉ l.map Prod.fst) :
    l.lookup c = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have ne : (c == p.1) = false := Bool.eq_false_iff.mpr fun h =>
      absent (List.mem_cons.mpr (.inl (beq_iff_eq.mp h)))
    have rest : c ∉ l.map Prod.fst := fun h => absent (List.mem_cons.mpr (.inr h))
    simp [List.lookup, ne, ih rest]

private theorem lookup_some {l : Labeling} {c : List Vertex} (present : c ∈ l.map Prod.fst) :
    ∃ x, l.lookup c = some x := by
  induction l with
  | nil => simp at present
  | cons p l ih =>
    by_cases h : c = p.1
    · exact ⟨p.2, by simp [List.lookup, h]⟩
    · have hp : c ∈ l.map Prod.fst := (List.mem_cons.mp present).resolve_left h
      obtain ⟨x,hx⟩ := ih hp
      have ne : (c == p.1) = false := Bool.eq_false_iff.mpr fun e => h (beq_iff_eq.mp e)
      exact ⟨x, by simp [List.lookup, ne, hx]⟩

theorem lookup_eq_of_mem {l : Labeling} (nd : (l.map Prod.fst).Nodup)
    {p : List Vertex × Bool} (hp : p ∈ l) : l.lookup p.1 = some p.2 := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    rcases List.mem_cons.mp hp with rfl | inTail
    · cases p; exact List.lookup_cons_self
    · obtain ⟨absent,tailNd⟩ := List.nodup_cons.mp nd
      have ne : (p.1 == q.1) = false := Bool.eq_false_iff.mpr fun h =>
        absent ((beq_iff_eq.mp h) ▸ List.mem_map_of_mem inTail)
      simp [List.lookup, ne, ih tailNd inTail]

private theorem mem_branch_iff (old new : List Vertex) (different : old ≠ new) (keep : Bool)
    (cs : Components) (nd : cs.Nodup) (newIn : new ∈ cs) (u : Labeling) :
    u ∈ fixedLabelings (constraints old new keep) cs ↔
      u ∈ labelingsAt old cs ∧ (u.lookup new).getD false = keep := by
  rw [mem_fixedLabelings_iff, mem_labelingsAt_iff]
  constructor
  · rintro ⟨projection,fix⟩
    refine ⟨⟨projection,?_⟩,?_⟩
    · intro p hp eq
      exact fix p hp true (by simp [constraints, eq])
    · obtain ⟨p,hp,eq⟩ := List.mem_map.mp (projection.symm ▸ newIn)
      have h := fix p hp keep (by simp [constraints, eq, Ne.symm different])
      rw [← eq, lookup_eq_of_mem (projection.symm ▸ nd) hp, h]
      rfl
  · rintro ⟨⟨projection,fix⟩,selected⟩
    refine ⟨projection,fun p hp x hx => ?_⟩
    by_cases oldHere : p.1 = old
    · exact (fix p hp oldHere).trans (Option.some.inj (by simpa [constraints, oldHere] using hx))
    · by_cases newHere : p.1 = new
      · have val : p.2 = keep := by
          rw [← newHere, lookup_eq_of_mem (projection.symm ▸ nd) hp] at selected
          exact selected
        rw [constraints, ite_eq_right oldHere, ite_eq_left newHere] at hx
        exact val.trans (Option.some.inj hx)
      · simp [constraints, oldHere, newHere] at hx

private theorem branch_partition (old new : List Vertex) (different : old ≠ new)
    (cs : Components) (nd : cs.Nodup) (newIn : new ∈ cs) :
    ((fixedLabelings (constraints old new false) cs) ++ (fixedLabelings (constraints old new true) cs)).Perm
      (labelingsAt old cs) := by
  have f (keep : Bool) (u : Labeling) := mem_branch_iff old new different keep cs nd newIn u
  have distinct : ((fixedLabelings (constraints old new false) cs) ++
      (fixedLabelings (constraints old new true) cs)).Nodup := by
    refine List.nodup_append.mpr ⟨fixedLabelings_nodup _ _,fixedLabelings_nodup _ _,?_⟩
    intro u hu v hv eq
    subst v
    exact Bool.false_ne_true (((f false u).mp hu).2.symm.trans ((f true u).mp hv).2)
  apply (List.perm_ext_iff_of_nodup distinct (fixedLabelings_nodup _ _)).mpr
  intro u
  simp only [List.mem_append, f]
  cases (u.lookup new).getD false <;> simp [labelingsAt]

/-- The two branches sum to the change of basis, idempotent mark change,
and inverse change of basis on the full reduced resolution. -/
theorem rebaseCoefficient_matrix (old new : List Vertex) (different : old ≠ new)
    (cs : Components) (nd : cs.Nodup) (newIn : new ∈ cs) (s t : Labeling) :
    rebaseCoefficient old new cs s t =
      sum (labelingsAt old cs) (fun u => coefficient s u && coefficient (moveMark new u) t) := by
  rw [← sum_perm (branch_partition old new different cs nd newIn), sum_append]
  have branch (keep : Bool) : branchCoefficient old new keep cs s t =
      sum (fixedLabelings (constraints old new keep) cs)
        (fun u => coefficient s u && coefficient (moveMark new u) t) := by
    unfold branchCoefficient
    apply sum_congr
    intro u hu
    rw [moveMark, ((mem_branch_iff old new different keep cs nd newIn u).mp hu).2]
  rw [rebaseCoefficient, branch false, branch true]

@[simp] theorem recolor_circles (keep : Bool) (l : Labeling) : (recolor keep l).map Prod.fst = l.map Prod.fst := by
  simp [recolor, List.map_map, Function.comp_def]

@[simp] theorem moveMark_circles (new : List Vertex) (l : Labeling) : (moveMark new l).map Prod.fst = l.map Prod.fst :=
  recolor_circles _ _

theorem lookup_recolor (keep : Bool) (c : List Vertex) (l : Labeling) :
    (recolor keep l).lookup c = (l.lookup c).map (fun x => if keep then x else !x) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [recolor, List.map_cons, List.lookup]
    cases c == p.1
    · exact ih
    · rfl

@[simp] private theorem recolor_keep (l : Labeling) : recolor true l = l := by
  induction l <;> simp_all [recolor]

@[simp] private theorem recolor_flip_twice (l : Labeling) : recolor false (recolor false l) = l := by
  induction l <;> simp_all [recolor, List.map_map, Function.comp_def]

theorem marked_lookup (marked : List Vertex) (cs : Components) (nd : cs.Nodup) (inCs : marked ∈ cs)
    {l : Labeling} (valid : l ∈ labelingsAt marked cs) : l.lookup marked = some true := by
  obtain ⟨projection,fix⟩ := (mem_labelingsAt_iff _ _ _).mp valid
  obtain ⟨p,hp,m⟩ := List.mem_map.mp (projection.symm ▸ inCs)
  rw [← m, lookup_eq_of_mem (projection.symm ▸ nd) hp, fix p hp m]

theorem moveMark_mem (new : List Vertex) (cs : Components) (nd : cs.Nodup) (newIn : new ∈ cs)
    {l : Labeling} (projection : l.map Prod.fst = cs) : moveMark new l ∈ labelingsAt new cs := by
  refine (mem_labelingsAt_iff _ _ _).mpr ⟨(moveMark_circles _ _).trans projection,?_⟩
  intro p hp m
  have moveNd : ((moveMark new l).map Prod.fst).Nodup := by simpa [projection] using nd
  have result : (moveMark new l).lookup new = some true := by
    obtain ⟨x,hx⟩ := lookup_some (l := l) (projection.symm ▸ newIn)
    rw [moveMark, lookup_recolor, hx]
    cases x <;> rfl
  have val := lookup_eq_of_mem moveNd hp
  rw [m] at val
  exact Option.some.inj (val.symm.trans result)

theorem moveMark_back (old new : List Vertex) (cs : Components) (nd : cs.Nodup)
    (oldIn : old ∈ cs) (newIn : new ∈ cs) {l : Labeling} (valid : l ∈ labelingsAt old cs) :
    moveMark old (moveMark new l) = l := by
  have projection := ((mem_labelingsAt_iff _ _ _).mp valid).1
  have oldVal := marked_lookup old cs nd oldIn valid
  obtain ⟨x,hx⟩ := lookup_some (l := l) (projection.symm ▸ newIn)
  cases x with
  | false => simp [moveMark, hx, lookup_recolor, oldVal]
  | true => simp [moveMark, hx, oldVal]

@[simp] theorem moveMark_same (marked : List Vertex) (cs : Components) (nd : cs.Nodup)
    (inCs : marked ∈ cs) {l : Labeling} (valid : l ∈ labelingsAt marked cs) : moveMark marked l = l := by
  simp [moveMark, marked_lookup marked cs nd inCs valid]

theorem moveMark_compose (a b : List Vertex) (cs : Components) (aIn : a ∈ cs) (bIn : b ∈ cs)
    {l : Labeling} (projection : l.map Prod.fst = cs) : moveMark b (moveMark a l) = moveMark b l := by
  obtain ⟨x,hx⟩ := lookup_some (l := l) (projection.symm ▸ aIn)
  obtain ⟨y,hy⟩ := lookup_some (l := l) (projection.symm ▸ bIn)
  cases x <;> cases y <;> simp [moveMark, hx, hy, lookup_recolor]

theorem moveMark_perm (old new : List Vertex) (cs : Components) (nd : cs.Nodup)
    (oldIn : old ∈ cs) (newIn : new ∈ cs) :
    ((labelingsAt old cs).map (moveMark new)).Perm (labelingsAt new cs) := by
  have distinct : ((labelingsAt old cs).map (moveMark new)).Nodup := by
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ (fixedLabelings_nodup _ _))
    intro l m hl hm ne same
    exact ne ((moveMark_back old new cs nd oldIn newIn hl).symm.trans
      ((congrArg (moveMark old) same).trans (moveMark_back old new cs nd oldIn newIn hm)))
  apply (List.perm_ext_iff_of_nodup distinct (fixedLabelings_nodup _ _)).mpr
  intro l
  constructor
  · rintro member
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp member
    exact moveMark_mem new cs nd newIn ((mem_labelingsAt_iff _ _ _).mp hm).1
  · intro valid
    refine List.mem_map.mpr ⟨moveMark old l,?_,moveMark_back new old cs nd newIn oldIn valid⟩
    exact moveMark_mem old cs nd oldIn ((mem_labelingsAt_iff _ _ _).mp valid).1

private theorem labeling_cons {c : List Vertex} {cs : Components} {l : Labeling}
    (h : l.map Prod.fst = c :: cs) : ∃ x ls, l = (c,x) :: ls ∧ ls.map Prod.fst = cs := by
  cases l with
  | nil => simp at h
  | cons p ls =>
    obtain ⟨hp,hs⟩ := List.cons.inj h
    exact ⟨p.2, ls, congrArg (· :: ls) (Prod.ext hp rfl), hs⟩

theorem labelings_eq_at (marked : List Vertex) (cs : Components)
    (mark_iff : ∀ c ∈ cs, mark ∈ c ↔ c = marked) : labelings cs = labelingsAt marked cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have tail := ih (fun d hd => mark_iff d (List.mem_cons_of_mem _ hd))
    have head := mark_iff c List.mem_cons_self
    by_cases h : c = marked
    · have hm : mark ∈ marked := h ▸ head.mpr h
      subst c
      simp [labelings, tail, labelingsAt, fixedLabelings, hm]
    · have hm : mark ∉ c := fun member => h (head.mp member)
      simp [labelings, tail, labelingsAt, fixedLabelings, h, hm]

theorem labelDegree_eq_at (marked : List Vertex) (cs : Components) {s : Labeling}
    (projection : s.map Prod.fst = cs) (mark_iff : ∀ c ∈ cs, mark ∈ c ↔ c = marked) :
    labelDegree s = degreeAt marked s := by
  unfold labelDegree degreeAt
  congr 1
  apply List.map_congr_left
  intro p hp
  have inCs : p.1 ∈ cs := projection ▸ List.mem_map_of_mem hp
  simp [mark_iff p.1 inCs]

theorem coefficient_squared_fixed (fixed : List Vertex → Option Bool) (cs : Components)
    {s t : Labeling} (sValid : s ∈ fixedLabelings fixed cs) (tValid : t ∈ fixedLabelings fixed cs) :
    (sum (fixedLabelings fixed cs) fun m => coefficient s m && coefficient m t) = (s == t) := by
  induction cs generalizing s t with
  | nil =>
    have hs : s = [] := by simpa [fixedLabelings] using sValid
    have ht : t = [] := by simpa [fixedLabelings] using tValid
    subst s t
    rfl
  | cons c cs ih =>
    obtain ⟨sc,sFix⟩ := (mem_fixedLabelings_iff _ _ _).mp sValid
    obtain ⟨tc,tFix⟩ := (mem_fixedLabelings_iff _ _ _).mp tValid
    obtain ⟨a,s,rfl,sTail⟩ := labeling_cons sc
    obtain ⟨b,t,rfl,tTail⟩ := labeling_cons tc
    have tailS := (mem_fixedLabelings_iff fixed cs s).mpr
      ⟨sTail,fun p hp => sFix p (List.mem_cons_of_mem _ hp)⟩
    have tailT := (mem_fixedLabelings_iff fixed cs t).mpr
      ⟨tTail,fun p hp => tFix p (List.mem_cons_of_mem _ hp)⟩
    have branch (x : Bool) :
        (sum ((fixedLabelings fixed cs).map fun m => (c,x) :: m) fun m =>
          coefficient ((c,a) :: s) m && coefficient m ((c,b) :: t)) =
        (changeBasis a x && changeBasis x b && (s == t)) := by
      rw [sum_map_eq, ← ih tailS tailT, ← sum_and_left]
      apply sum_congr
      intro m _
      simp [BarNatanBasisChange.coefficient, Bool.and_assoc, Bool.and_left_comm]
    cases h : fixed c with
    | some x =>
      have ha : a = x := sFix (c,a) List.mem_cons_self x h
      have hb : b = x := tFix (c,b) List.mem_cons_self x h
      rw [fixedLabelings, h, branch, ha, hb]
      cases x <;> simp [changeBasis]
    | none =>
      rw [fixedLabelings, h, sum_append, branch, branch, ← Bool.and_xor_distrib_right, changeBasis_squared]
      apply Bool.eq_iff_iff.mpr
      simp [Bool.and_eq_true, beq_iff_eq]

private theorem branch_cons (old new c : List Vertex) (keep a b : Bool) (cs : Components)
    (s t : Labeling) :
    branchCoefficient old new keep (c :: cs) ((c,a) :: s) ((c,b) :: t) =
      ((match constraints old new keep c with
        | some x => changeBasis a x && changeBasis (if keep then x else !x) b
        | none => localCoefficient keep a b) && branchCoefficient old new keep cs s t) := by
  have term (x : Bool) :
      sum ((fixedLabelings (constraints old new keep) cs).map fun u => (c,x) :: u)
        (fun u => coefficient ((c,a) :: s) u && coefficient (recolor keep u) ((c,b) :: t)) =
      ((changeBasis a x && changeBasis (if keep then x else !x) b) &&
        branchCoefficient old new keep cs s t) := by
    rw [sum_map_eq, branchCoefficient, ← sum_and_left]
    apply sum_congr
    intro u _
    simp [recolor, BarNatanBasisChange.coefficient, Bool.and_assoc, Bool.and_left_comm]
  unfold branchCoefficient
  rw [fixedLabelings]
  cases fixed : constraints old new keep c with
  | some x => exact term x
  | none =>
    rw [sum_append, term, term, ← Bool.and_xor_distrib_right]
    rfl

private theorem branch_factor (old new : List Vertex) (different : old ≠ new) (keep : Bool)
    (cs : Components) (nd : cs.Nodup) {s t : Labeling} (sCircles : s.map Prod.fst = cs)
    (tCircles : t.map Prod.fst = cs)
    (sMarked : ∀ p ∈ s, p.1 = old → p.2 = true)
    (tMarked : ∀ p ∈ t, p.1 = new → p.2 = true) :
    branchCoefficient old new keep cs s t =
      (atCircle new (fun x => changeBasis x keep) s &&
       atCircle old (changeBasis keep) t && otherFactor old new keep s t) := by
  induction cs generalizing s t with
  | nil =>
    have hs : s = [] := by simpa using sCircles
    have ht : t = [] := by simpa using tCircles
    subst s t
    rfl
  | cons c cs ih =>
    obtain ⟨a,s,rfl,sc⟩ := labeling_cons sCircles
    obtain ⟨b,t,rfl,tc⟩ := labeling_cons tCircles
    obtain ⟨absent,tailNd⟩ := List.nodup_cons.mp nd
    rw [branch_cons, ih tailNd sc tc (fun p hp => sMarked p (List.mem_cons_of_mem _ hp))
      (fun p hp => tMarked p (List.mem_cons_of_mem _ hp))]
    by_cases oldHere : c = old
    · subst c
      have aX : a = true := sMarked (old,a) List.mem_cons_self rfl
      have missing := lookup_none (l := t) (show old ∉ t.map Prod.fst from tc.symm ▸ absent)
      have ne : (new == old) = false := Bool.eq_false_iff.mpr fun h => different (beq_iff_eq.mp h).symm
      simp [constraints, otherFactor, atCircle, List.lookup, ne, aX, changeBasis, missing,
        Bool.and_assoc, Bool.and_left_comm]
    · by_cases newHere : c = new
      · subst c
        have bX : b = true := tMarked (new,b) List.mem_cons_self rfl
        have missing := lookup_none (l := s) (show new ∉ s.map Prod.fst from sc.symm ▸ absent)
        have ne : (old == new) = false := Bool.eq_false_iff.mpr fun h => different (beq_iff_eq.mp h)
        simp [constraints, otherFactor, atCircle, List.lookup, oldHere, ne, bX, changeBasis, missing,
          Bool.and_assoc]
      · have neOld : (old == c) = false := Bool.eq_false_iff.mpr fun h => oldHere (beq_iff_eq.mp h).symm
        have neNew : (new == c) = false := Bool.eq_false_iff.mpr fun h => newHere (beq_iff_eq.mp h).symm
        simp [constraints, otherFactor, atCircle, List.lookup, oldHere, newHere, neOld, neNew,
          Bool.and_assoc, Bool.and_left_comm]

private theorem otherFactor_true_flip (old new : List Vertex) (cs : Components) {s t : Labeling}
    (sc : s.map Prod.fst = cs) (tc : t.map Prod.fst = cs)
    (same : otherFactor old new true s t = true) : otherFactor old new false s t = true := by
  induction cs generalizing s t with
  | nil =>
    have hs : s = [] := by simpa using sc
    have ht : t = [] := by simpa using tc
    subst s t
    rfl
  | cons c cs ih =>
    obtain ⟨a,s,rfl,sTail⟩ := labeling_cons sc
    obtain ⟨b,t,rfl,tTail⟩ := labeling_cons tc
    simp only [otherFactor, Bool.and_eq_true] at same ⊢
    refine ⟨?_,ih sTail tTail same.2⟩
    by_cases special : c = old ∨ c = new
    · simp [special]
    · exact (ite_eq_right special).trans
        (local_keep_implies_flip a b ((ite_eq_right special).symm.trans same.1))

private theorem otherFactor_weight (old new : List Vertex) (cs : Components) {s t : Labeling}
    (sc : s.map Prod.fst = cs) (tc : t.map Prod.fst = cs)
    (flip : otherFactor old new false s t = true) :
    otherDegree old new s + (if otherFactor old new true s t then 0 else 2) ≤ otherDegree old new t := by
  induction cs generalizing s t with
  | nil =>
    have hs : s = [] := by simpa using sc
    have ht : t = [] := by simpa using tc
    simp [hs, ht, otherFactor, otherDegree]
  | cons c cs ih =>
    obtain ⟨a,s,rfl,sTail⟩ := labeling_cons sc
    obtain ⟨b,t,rfl,tTail⟩ := labeling_cons tc
    simp only [otherFactor, Bool.and_eq_true] at flip
    have tail := ih sTail tTail flip.2
    change (if c = old ∨ c = new then 0 else labelWeight a) + otherDegree old new s +
        (if ((if c = old ∨ c = new then true else localCoefficient true a b) &&
          otherFactor old new true s t) then 0 else 2) ≤
      (if c = old ∨ c = new then 0 else labelWeight b) + otherDegree old new t
    by_cases special : c = old ∨ c = new
    · simpa only [special, ↓reduceIte, Bool.true_and, Int.zero_add] using tail
    · have head := local_degree a b ((ite_eq_right special).symm.trans flip.1)
      simp only [ite_eq_right special]
      cases h : localCoefficient true a b <;> cases k : otherFactor old new true s t <;>
        simp [h,k] at head tail ⊢ <;> omega

private theorem otherDegree_swap (old new : List Vertex) (l : Labeling) :
    otherDegree old new l = otherDegree new old l := by
  simp [otherDegree, or_comm]

private theorem degree_split (old new : List Vertex) (different : old ≠ new)
    (cs : Components) (nd : cs.Nodup) {s : Labeling} (sc : s.map Prod.fst = cs) :
    degreeAt old s = otherDegree old new s + ((s.lookup new).map labelWeight).getD 0 := by
  induction cs generalizing s with
  | nil =>
    have hs : s = [] := by simpa using sc
    subst s
    rfl
  | cons c cs ih =>
    obtain ⟨a,s,rfl,sTail⟩ := labeling_cons sc
    obtain ⟨absent,tailNd⟩ := List.nodup_cons.mp nd
    have tail := ih tailNd sTail
    simp only [degreeAt, otherDegree, List.map_cons, List.sum_cons]
    change (if c = old then 0 else labelWeight a) + degreeAt old s =
      (if c = old ∨ c = new then 0 else labelWeight a) + otherDegree old new s +
        ((List.lookup new ((c,a) :: s)).map labelWeight).getD 0
    rw [tail]
    by_cases newHere : c = new
    · subst c
      have missing := lookup_none (l := s) (show new ∉ s.map Prod.fst from sTail.symm ▸ absent)
      simp [Ne.symm different, missing, Int.add_comm]
    · have ne : (new == c) = false := Bool.eq_false_iff.mpr fun h => newHere (beq_iff_eq.mp h).symm
      simp [List.lookup, ne, newHere, Int.add_assoc]

/-- The monomial map obtained by changing the marked circle has no
nonzero coefficient that lowers the reduced quantum degree. -/
theorem rebaseCoefficient_filtration (old new : List Vertex) (different : old ≠ new)
    (cs : Components) (nd : cs.Nodup) (oldIn : old ∈ cs) (newIn : new ∈ cs)
    {s t : Labeling} (sCircles : s.map Prod.fst = cs) (tCircles : t.map Prod.fst = cs)
    (sMarked : ∀ p ∈ s, p.1 = old → p.2 = true)
    (tMarked : ∀ p ∈ t, p.1 = new → p.2 = true)
    (nonzero : rebaseCoefficient old new cs s t = true) : degreeAt old s ≤ degreeAt new t := by
  obtain ⟨a,lookupS⟩ := lookup_some (l := s) (sCircles.symm ▸ newIn)
  obtain ⟨b,lookupT⟩ := lookup_some (l := t) (tCircles.symm ▸ oldIn)
  have keepImpliesFlip := otherFactor_true_flip old new cs sCircles tCircles
  have degree := otherFactor_weight old new cs sCircles tCircles
  rw [rebaseCoefficient, branch_factor old new different false cs nd sCircles tCircles sMarked tMarked,
    branch_factor old new different true cs nd sCircles tCircles sMarked tMarked] at nonzero
  rw [degree_split old new different cs nd sCircles, degree_split new old (Ne.symm different) cs nd tCircles,
    otherDegree_swap new old t]
  simp only [atCircle, lookupS, lookupT, Option.map_some, Option.getD_some] at nonzero ⊢
  cases a <;> cases b <;> cases keep : otherFactor old new true s t <;>
    cases flip : otherFactor old new false s t <;>
    simp [changeBasis, keep, flip, labelWeight] at nonzero keepImpliesFlip degree ⊢ <;> omega

end Jones.Khovanov.BarNatanBasepointTensor
