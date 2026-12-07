import Proofs.KhovanovFilteredPivot

/-! The page quotients of a decreasing filtration over F₂. The page
index is the actual filtration increase, so quantum degree two
corresponds to the first reduced Bar–Natan differential. -/

namespace Jones.Khovanov.Pivot

variable {α β : Type} {grade : α → Int} {r q : Int}

theorem Above.lower {q' : Int} {v : Vector α} (above : Above grade q v) (le : q' ≤ q) :
    Above grade q' v := fun t below => above t (Int.lt_of_lt_of_le below le)

theorem Above.add {u v : Vector α} (left : Above grade q u) (right : Above grade q v) :
    Above grade q (add u v) := by
  intro t below
  simp [Pivot.add, left t below, right t below]

theorem above_zero (grade : α → Int) (q : Int) : Above grade q zero := fun _ _ => rfl

private theorem add_interchange (a b c d : Vector α) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  funext t
  simp only [Pivot.add, Bool.xor_assoc, Bool.xor_left_comm]

private theorem add_cancel_middle (a b c : Vector α) : add (add a b) (add b c) = add a c := by
  rw [add_assoc a b (add b c), ← add_assoc b b c, add_self, zero_add]

/-- A page representative lies at filtration q and has differential
at filtration q+r. -/
def PageCycle (d : Complex α) (grade : α → Int) (r q : Int) :=
  {v : Vector α // Above grade q v ∧ Above grade (q+r) (d.d v)}

variable {d : Complex α}

namespace PageCycle

def zero (d : Complex α) (grade : α → Int) (r q : Int) : PageCycle d grade r q :=
  ⟨Pivot.zero, above_zero grade q, by rw [d.map_zero]; exact above_zero grade (q+r)⟩

def add (x y : PageCycle d grade r q) : PageCycle d grade r q :=
  ⟨Pivot.add x.val y.val, x.property.1.add y.property.1, by
    rw [d.map_add]; exact x.property.2.add y.property.2⟩

end PageCycle

/-- Two representatives agree at page r if their difference equals
an earlier boundary modulo strictly higher filtration. -/
def PageRelated (x y : PageCycle d grade r q) : Prop :=
  ∃ w : Vector α, Above grade (q-r+1) w ∧ Above grade (q+1) (add (add x.val y.val) (d.d w))

def pageSetoid (d : Complex α) (grade : α → Int) (r q : Int) : Setoid (PageCycle d grade r q) where
  r := PageRelated
  iseqv := by
    constructor
    · intro x
      exact ⟨zero, above_zero _ _, by rw [add_self,d.map_zero]; exact above_zero _ _⟩
    · rintro x y ⟨w, hw, close⟩
      exact ⟨w, hw, by simpa only [add_comm y.val x.val] using close⟩
    · rintro x y z ⟨u, hu, xu⟩ ⟨v, hv, yv⟩
      refine ⟨add u v, hu.add hv, ?_⟩
      rw [d.map_add, ← add_cancel_middle x.val y.val z.val, add_interchange]
      exact xu.add yv

def FilteredPage (d : Complex α) (grade : α → Int) (r q : Int) := Quotient (pageSetoid d grade r q)

namespace FilteredPage

def ofCycle (v : PageCycle d grade r q) : FilteredPage d grade r q := Quotient.mk _ v

def zero (d : Complex α) (grade : α → Int) (r q : Int) : FilteredPage d grade r q :=
  ofCycle (PageCycle.zero d grade r q)

def add (x y : FilteredPage d grade r q) : FilteredPage d grade r q :=
  Quotient.liftOn₂ x y (fun u v => ofCycle (u.add v)) (by
    rintro u v u' v' ⟨w, support, close⟩ ⟨w', support', close'⟩
    apply Quotient.sound
    refine ⟨Pivot.add w w', support.add support', ?_⟩
    change Above grade (q+1)
      (Pivot.add (Pivot.add (Pivot.add u.val v.val) (Pivot.add u'.val v'.val)) (d.d (Pivot.add w w')))
    rw [d.map_add, add_interchange u.val v.val u'.val v'.val, add_interchange]
    exact close.add close')

theorem ofCycle_add (x y : PageCycle d grade r q) : ofCycle (x.add y) = add (ofCycle x) (ofCycle y) := rfl

theorem zero_add (x : FilteredPage d grade r q) : add (zero d grade r q) x = x := by
  refine Quotient.inductionOn x (fun u => ?_)
  exact congrArg ofCycle (Subtype.ext (Pivot.zero_add u.val))

theorem add_zero (x : FilteredPage d grade r q) : add x (zero d grade r q) = x := by
  refine Quotient.inductionOn x (fun u => ?_)
  exact congrArg ofCycle (Subtype.ext (Pivot.add_zero u.val))

theorem add_self (x : FilteredPage d grade r q) : add x x = zero d grade r q := by
  refine Quotient.inductionOn x (fun u => ?_)
  exact congrArg ofCycle (Subtype.ext (Pivot.add_self u.val))

theorem add_comm (x y : FilteredPage d grade r q) : add x y = add y x := by
  refine Quotient.inductionOn₂ x y (fun u v => ?_)
  exact congrArg ofCycle (Subtype.ext (Pivot.add_comm u.val v.val))

theorem add_assoc (x y z : FilteredPage d grade r q) : add (add x y) z = add x (add y z) := by
  refine Quotient.inductionOn₃ x y z (fun u v w => ?_)
  exact congrArg ofCycle (Subtype.ext (Pivot.add_assoc u.val v.val w.val))

theorem ofCycle_eq_iff (x y : PageCycle d grade r q) :
    ofCycle x = ofCycle y ↔ PageRelated x y :=
  ⟨fun eq => Quotient.exact eq, fun same => Quotient.sound same⟩

/-- Apply the differential to a representative and read its class at
the target filtration. -/
def differential (x : FilteredPage d grade r q) : FilteredPage d grade r (q+r) :=
  Quotient.liftOn x
    (fun z => ofCycle ⟨d.d z.val, z.property.2, by rw [d.square_zero]; exact above_zero _ _⟩)
    (by
      rintro u v ⟨w, _, close⟩
      apply Quotient.sound
      refine ⟨Pivot.add (Pivot.add u.val v.val) (d.d w), close.lower (by omega), ?_⟩
      change Above grade (q+r+1)
        (Pivot.add (Pivot.add (d.d u.val) (d.d v.val)) (d.d (Pivot.add (Pivot.add u.val v.val) (d.d w))))
      rw [d.map_add, d.map_add, d.square_zero, Pivot.add_zero, Pivot.add_self]
      exact above_zero _ _)

theorem differential_square (x : FilteredPage d grade r q) :
    differential (differential x) = zero d grade r (q+r+r) := by
  refine Quotient.inductionOn x (fun z => ?_)
  apply congrArg ofCycle
  exact Subtype.ext (d.square_zero z.val)

theorem differential_add (x y : FilteredPage d grade r q) :
    differential (x.add y) = (differential x).add (differential y) := by
  refine Quotient.inductionOn₂ x y (fun u v => ?_)
  exact congrArg ofCycle (Subtype.ext (d.map_add u.val v.val))

theorem differential_zero : differential (zero d grade r q) = zero d grade r (q+r) :=
  congrArg ofCycle (Subtype.ext d.map_zero)

end FilteredPage

/-- A linear chain map that preserves every filtration subspace. -/
structure FilteredChainMap (d₀ : Complex α) (g₀ : α → Int) (d₁ : Complex β) (g₁ : β → Int) where
  map : Vector α → Vector β
  map_add : ∀ u v, map (add u v) = add (map u) (map v)
  chain : ∀ v, map (d₀.d v) = d₁.d (map v)
  filtered : ∀ {p v}, Above g₀ p v → Above g₁ p (map v)

namespace FilteredChainMap

variable {g₁ : β → Int} {d₁ : Complex β} (f : FilteredChainMap d grade d₁ g₁)

def onCycle (x : PageCycle d grade r q) : PageCycle d₁ g₁ r q :=
  ⟨f.map x.val, f.filtered x.property.1, by rw [← f.chain]; exact f.filtered x.property.2⟩

theorem onCycle_related {x y : PageCycle d grade r q} (same : PageRelated x y) :
    PageRelated (f.onCycle x) (f.onCycle y) := by
  obtain ⟨w,support,close⟩ := same
  refine ⟨f.map w, f.filtered support, ?_⟩
  change Above g₁ (q+1) (add (add (f.map x.val) (f.map y.val)) (d₁.d (f.map w)))
  rw [← f.chain, ← f.map_add, ← f.map_add]
  exact f.filtered close

def onPage (x : FilteredPage d grade r q) : FilteredPage d₁ g₁ r q :=
  Quotient.liftOn x (fun z => FilteredPage.ofCycle (f.onCycle z))
    (fun _ _ same => Quotient.sound (f.onCycle_related same))

theorem onPage_add (x y : FilteredPage d grade r q) :
    f.onPage (x.add y) = (f.onPage x).add (f.onPage y) := by
  refine Quotient.inductionOn₂ x y (fun u v => ?_)
  exact congrArg FilteredPage.ofCycle (Subtype.ext (f.map_add u.val v.val))

theorem onPage_differential (x : FilteredPage d grade r q) :
    f.onPage x.differential = (f.onPage x).differential := by
  refine Quotient.inductionOn x (fun u => ?_)
  exact congrArg FilteredPage.ofCycle (Subtype.ext (f.chain u.val))

end FilteredChainMap

/-- At pages strictly beyond the filtration loss of a chain homotopy,
the homotopic composition acts as the identity. -/
theorem FilteredChainMap.onPage_inverse_of_homotopy {grade₁ : β → Int} {d₁ : Complex β}
    (f : FilteredChainMap d grade d₁ grade₁) (g : FilteredChainMap d₁ grade₁ d grade)
    (H : Vector α → Vector α) {loss : Int} (strict : loss < r)
    (shift : ∀ {p v}, Above grade p v → Above grade (p-loss) (H v))
    (homotopy : ∀ v, g.map (f.map v) = add (add v (d.d (H v))) (H (d.d v)))
    (x : FilteredPage d grade r q) : g.onPage (f.onPage x) = x := by
  refine Quotient.inductionOn x (fun z => ?_)
  apply Quotient.sound
  refine ⟨H z.val, (shift z.property.1).lower (by omega), ?_⟩
  change Above grade (q+1) (add (add (g.map (f.map z.val)) z.val) (d.d (H z.val)))
  rw [homotopy]
  have cancel (u v w : Vector α) : add (add (add (add u v) w) u) v = w := by
    rw [add_comm (add (add u v) w) u, ← add_assoc u (add u v) w,
      ← add_assoc u u v, add_self, zero_add, add_comm v w, add_assoc,
      add_self, add_zero]
  rw [cancel]
  exact (shift z.property.2).lower (by omega)

/-- Linear coordinates for an entire filtration grade of one page. -/
def HasPageRank (d : Complex α) (grade : α → Int) (r q : Int) (rank : Nat) : Prop :=
  ∃ read : FilteredPage d grade r q → Vector (Fin rank),
    (Function.Injective read ∧ Function.Surjective read) ∧
      ∀ a b, read (a.add b) = add (read a) (read b)

namespace Entry

variable [DecidableEq α] (e : Entry d)

def inclusionFiltered {step : Int} (gap : grade e.target - grade e.source ≤ step)
    (raises : RaisesFiltration grade step d) :
    FilteredChainMap e.reduced (fun a : e.Surviving => grade a.val) d grade where
  map := e.inclusion
  map_add := e.inclusion_add
  chain := e.include_chain
  filtered := e.inclusion_above gap raises

def retractFiltered {step : Int} (gap : grade e.target - grade e.source ≤ step)
    (raises : RaisesFiltration grade step d) :
    FilteredChainMap d grade e.reduced (fun a : e.Surviving => grade a.val) where
  map := e.retract
  map_add := e.retract_add
  chain := e.retract_chain
  filtered := e.retract_above gap raises

/-- Canceling a minimum pivot of gap less than r gives an isomorphism
on the r page, via the filtered inclusion and retraction. -/
theorem page_cancel {step : Int} (gap : grade e.target - grade e.source ≤ step)
    (raises : RaisesFiltration grade step d) (strict : step < r) :
    let up := (e.inclusionFiltered gap raises).onPage (r := r) (q := q)
    let down := (e.retractFiltered gap raises).onPage (r := r) (q := q)
    Function.LeftInverse up down ∧ Function.RightInverse up down := by
  constructor
  · intro x
    exact FilteredChainMap.onPage_inverse_of_homotopy (e.retractFiltered gap raises) (e.inclusionFiltered gap raises)
      e.h strict (e.homotopy_above gap) e.homotopy x
  · intro x
    refine Quotient.inductionOn x (fun z : PageCycle e.reduced (fun a : e.Surviving => grade a.val) r q => ?_)
    exact congrArg FilteredPage.ofCycle (Subtype.ext (e.retract_include z.val))

theorem pageRank_cancel_iff {step : Int} (gap : grade e.target - grade e.source ≤ step)
    (raises : RaisesFiltration grade step d) (strict : step < r) (rank : Nat) :
    HasPageRank d grade r q rank ↔ HasPageRank e.reduced (fun a : e.Surviving => grade a.val) r q rank := by
  let lift := e.inclusionFiltered gap raises
  let retract := e.retractFiltered gap raises
  obtain ⟨left, right⟩ := e.page_cancel (r := r) (q := q) gap raises strict
  constructor
  · rintro ⟨read, ⟨inj, onto⟩, linear⟩
    refine ⟨fun x => read (lift.onPage x), ⟨?_, ?_⟩, ?_⟩
    · exact inj.comp (right.injective)
    · intro v
      obtain ⟨x, rfl⟩ := onto v
      exact ⟨retract.onPage x, congrArg read (left x)⟩
    · intro x y
      change read (lift.onPage (x.add y)) = add (read (lift.onPage x)) (read (lift.onPage y))
      rw [lift.onPage_add, linear]
  · rintro ⟨read, ⟨inj, onto⟩, linear⟩
    refine ⟨fun x => read (retract.onPage x), ⟨?_, ?_⟩, ?_⟩
    · exact inj.comp (left.injective)
    · intro v
      obtain ⟨x, rfl⟩ := onto v
      exact ⟨lift.onPage x, congrArg read (right x)⟩
    · intro x y
      change read (retract.onPage (x.add y)) = add (read (retract.onPage x)) (read (retract.onPage y))
      rw [retract.onPage_add, linear]

end Entry

/-- When there are no differential terms below page r, its rank in
filtration q is the number of basis vectors in that filtration grade. -/
theorem pageRank_of_raises (raises : RaisesFiltration grade r d)
    (nodes : List {a : α // grade a = q}) (nd : nodes.Nodup) (complete : ∀ a, a ∈ nodes) :
    HasPageRank d grade r q nodes.length := by
  classical
  have onGrade (x y : PageCycle d grade r q) : PageRelated x y ↔
      ∀ a : {t : α // grade t = q}, x.val a.val = y.val a.val := by
    constructor
    · rintro ⟨w, hw, close⟩ a
      have boundaryAbove := raises hw
      have atA := close a.val (by rw [a.property]; omega)
      have boundaryZero := boundaryAbove a.val (by rw [a.property]; omega)
      change ((x.val a.val ^^ y.val a.val) ^^ d.d w a.val) = false at atA
      rw [boundaryZero, Bool.xor_false] at atA
      cases hx : x.val a.val <;> cases hy : y.val a.val <;> simp_all
    · intro same
      refine ⟨zero, above_zero _ _, ?_⟩
      rw [d.map_zero, add_zero]
      intro t below
      change (x.val t ^^ y.val t) = false
      by_cases low : grade t < q
      · rw [x.property.1 t low, y.property.1 t low]
        rfl
      · have atQ : grade t = q := by omega
        rw [same ⟨t,atQ⟩, Bool.xor_self]
  let read : FilteredPage d grade r q → Vector (Fin nodes.length) :=
    Quotient.lift (fun v i => v.val (nodes.get i).val) (fun u v same => funext (fun i => (onGrade u v).mp same (nodes.get i)))
  have getInj : Function.Injective nodes.get := fun i j eq => Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt eq)
  have onList (a : {t : α // grade t = q}) : ∃ i : Fin nodes.length, nodes.get i = a := by
    obtain ⟨i, valid, same⟩ := List.mem_iff_getElem.mp (complete a)
    exact ⟨⟨i,valid⟩,same⟩
  refine ⟨read, ⟨?_, ?_⟩, ?_⟩
  · intro h k
    refine Quotient.inductionOn₂ h k (fun x y same => ?_)
    apply Quotient.sound
    apply (onGrade x y).mpr
    intro a
    obtain ⟨i,rfl⟩ := onList a
    exact congrFun same i
  · intro v
    let rep (a : α) := if same : grade a = q then v ((onList ⟨a,same⟩).choose) else false
    have above : Above grade q rep := fun a low => dite_eq_right (Int.ne_of_lt low)
    refine ⟨FilteredPage.ofCycle ⟨rep, above, raises above⟩, ?_⟩
    funext i
    change rep (nodes.get i).val = v i
    unfold rep
    rw [dite_eq_left (nodes.get i).property]
    exact congrArg v (getInj ((onList (nodes.get i)).choose_spec))
  · intro h k
    exact Quotient.inductionOn₂ h k (fun _ _ => rfl)

end Jones.Khovanov.Pivot
