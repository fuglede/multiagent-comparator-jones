import Proofs.ConwayFinite

/-!
The finite list retains all ordered incidence data, shifted rational
slopes and full gluing matrices with both translation bits. Prove unique
parsing with arbitrary trailing data, then specialize to forests.
-/
namespace Jones.Arborescent.Catalogue
open Lean.Grind Tree Assembly

inductive Limb
  | tip (x : V)
  | fork (g : M) (r : V) (x y : Limb)
deriving Repr, DecidableEq

inductive Piece
  | triple (x y z : V)
  | joint (g : M) (r : V) (a b c d : Limb)
deriving Repr, DecidableEq

def Limb.write : Limb → List Int
  | .tip x => [0,x.q,x.p]
  | .fork g r x y => [1,g.a,g.b,g.c,g.d,r.q,r.p] ++ (x.write ++ y.write)

def Piece.write : Piece → List Int
  | .triple x y z => [0,0,x.q,x.p,0,y.q,y.p,0,z.q,z.p]
  | .joint g r a b c d => [1,1,g.a,g.b,g.c,g.d,r.q,r.p] ++
    ((a.write ++ b.write) ++ (c.write ++ d.write))

def record (F : List Piece) : List Int := F.flatMap Piece.write

theorem Limb.unique (x y : Limb) (s t : List Int) (h : x.write ++ s = y.write ++ t) :
    x = y ∧ s = t := by
  induction x generalizing y s t with
  | tip x =>
    cases x
    cases y with
    | tip y => cases y; simpa [write,and_assoc] using h
    | fork => simp [write] at h
  | fork g r a b i j =>
    cases y with
    | tip => simp [write] at h
    | fork u v c d =>
      cases g; cases u; cases r; cases v
      simp only [write,List.cons_append,List.nil_append,List.cons.injEq,List.append_assoc] at h
      obtain ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,h⟩ := h
      obtain ⟨rfl,h1⟩ := i c _ _ h
      obtain ⟨rfl,rfl⟩ := j d _ _ h1
      exact ⟨rfl,rfl⟩

theorem Piece.unique (x y : Piece) (s t : List Int) (h : x.write ++ s = y.write ++ t) :
    x = y ∧ s = t := by
  cases x with
  | triple a b c =>
    cases y with
    | joint => simp [write] at h
    | triple x y z =>
      cases a; cases b; cases c; cases x; cases y; cases z
      simp [write] at h; grind
  | joint g r a b c d =>
    cases y with
    | triple => simp [write] at h
    | joint u v e f i j =>
      cases g; cases u; cases r; cases v
      simp only [write,List.cons_append,List.nil_append,List.cons.injEq,List.append_assoc] at h
      obtain ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl,h⟩ := h
      obtain ⟨rfl,h1⟩ := a.unique e _ _ h
      obtain ⟨rfl,h2⟩ := b.unique f _ _ h1
      obtain ⟨rfl,h3⟩ := c.unique i _ _ h2
      obtain ⟨rfl,rfl⟩ := d.unique j _ _ h3
      exact ⟨rfl,rfl⟩

theorem injective (F G : List Piece) (h : record F = record G) : F = G := by
  induction F generalizing G with
  | nil =>
    cases G with
    | nil => rfl
    | cons g => cases g <;> simp [record,Piece.write] at h
  | cons f F i =>
    cases G with
    | nil => cases f <;> simp [record,Piece.write] at h
    | cons g G =>
      obtain ⟨rfl,v⟩ := f.unique g (record F) (record G) (by simpa [record] using h)
      rw [i G v]

def children : Option Slot → Type
  | none => Unit
  | some _ => Limb × Limb

def coord (s : Slot) := s.x.shift s.n
def bits (r : V) : V := ⟨r.q%2,r.p%2⟩

def branch {a : Slot} : {o : Option Slot} → Link a o → children o → Limb
  | _, .endBox _, _ => .tip (coord a)
  | _, .middle e, k => .fork e.marking.linearPart (bits e.r) k.1 k.2

def tree : {x : Branch} → {o : Option Slot} → Plan x o → children o
  | _, _, .leaf => ()
  | _, _, .node _ p g q h => (branch g (tree p),branch h (tree q))

def forest : {x : Presentation} → Picture x → List Piece
  | _, .empty => []
  | _, .single f _ _ _ => [.triple (coord f.a) (coord f.b) (coord f.c)]
  | _, .split p e q => [.joint e.marking.linearPart (bits e.r)
      (tree p).1 (tree p).2 (tree q).1 (tree q).2]
  | _, .sum p q => forest p ++ forest q

def both : {o : Option Slot} → children o → List Int
  | none, _ => []
  | some _, v => v.1.write ++ v.2.write

theorem child {o : Option Slot} {s : Slot} (g : Link s o) (k : children o) :
    (branch g k).write = link g ++ both (o:=o) k := by
  cases g with
  | endBox => rfl
  | middle => rfl

theorem plan_eq {x : Branch} {o : Option Slot} (p : Plan x o) :
    both (o:=o) (tree p) = plan p := by
  induction p with
  | leaf => rfl
  | node f p g q h i j =>
    rw [tree,plan]
    change (branch g (tree p)).write ++ (branch h (tree q)).write = _
    rw [child,child,i,j]

theorem exact_code {x : Presentation} (p : Picture x) : record (forest p) = code p := by
  induction p with
  | empty => rfl
  | single => rfl
  | split p e q =>
    rw [code,← plan_eq p,← plan_eq q]
    simp [forest,record,Piece.write,both,edge,bits]
  | sum p q i j =>
    rw [forest,code,← i,← j]
    simp [record]

theorem recover {x y : Presentation} {p : Picture x} {q : Picture y}
    (h : code p = code q) : forest p = forest q :=
  injective _ _ (by rw [exact_code,exact_code,h])

open Classical in
noncomputable def parse (w : List Int) : List Piece :=
  if h : ∃ f, record f = w then Classical.choose h else []

theorem parse_code {x : Presentation} (p : Picture x) : parse (code p) = forest p := by
  have t : ∃ f, record f = code p := ⟨_,exact_code p⟩
  unfold parse
  rw [dite_eq_left t]
  apply injective
  exact (Classical.choose_spec t).trans (exact_code p).symm

/-- A single finite list of ordered forests for the entire sublevel set.
No hypothesis about the size, depth or number of summands is needed. -/
theorem finite_level (n : Int) :
    ∃ L : List (List Piece), ∀ {x : Presentation} (p : Picture x),
      x.score.level ≤ n → forest p ∈ L := by
  refine ⟨(catalogue (63*n/2)).map parse,?_⟩
  intro x p h
  exact List.mem_map.mpr ⟨_,sublevel ⟨0,0⟩ ⟨0,0⟩ h,parse_code p⟩

theorem finite_stable (n : Int) :
    ∃ L : List (List Piece), ∀ {x : Presentation} (p : Picture x),
      x.score.curvature - 48*x.score.level ≤ n → forest (Stability.reduce p) ∈ L := by
  refine ⟨(catalogue (5*n/4)).map parse,?_⟩
  intro x p h
  exact List.mem_map.mpr ⟨_,stable ⟨0,0⟩ ⟨0,0⟩ h,parse_code _⟩

theorem finite_jones (n : Int) :
    ∃ L : List (List Piece), ∀ {x y : Raw.Expr} {w : Int} {v : Raw.Laurent.Poly},
      Raw.Laurent.Represents x y w v → V.UnitVal (Raw.Laurent.value v) →
      Raw.Laurent.curvature v ≤ n → ∀ ρ, ∃ b, ∃ p : Picture b, Raw.Trace ρ x y p ∧
        b.score.curvature = Raw.Laurent.curvature v ∧ forest p ∈ L := by
  refine ⟨(catalogue (5*n/24)).map parse,?_⟩
  intro x y w v h u k ρ
  obtain ⟨b,p,t,e,j⟩ := jones ρ ⟨0,0⟩ ⟨0,0⟩ h u k
  exact ⟨b,p,t,e,List.mem_map.mpr ⟨_,j,parse_code p⟩⟩

end Jones.Arborescent.Catalogue
