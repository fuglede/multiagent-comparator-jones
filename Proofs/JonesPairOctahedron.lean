import Init.Grind

/-!
Numerical lemmas for notes/jones-pair-octahedron.md.
The identifications of diagram invariants and the argument with twins
are proved on paper.
-/

namespace Jones.PairOctahedron

/-- Remainder modulo (1-t)^4 (1+t+t^2) (1+t^2), low coefficient first. -/
private structure Poly where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
  h : Int

private def start (v u : Int) : Poly :=
  let d := 2*(1-v-u)
  let a := d/2
  let b := (v+d)/2
  let p := -v-d+a
  let q := d-2*a+b
  let r := a-2*b
  ⟨1+p, q-p, r-q, b-r-p, p-q-b, q-r, r-b, b⟩

private def step (p : Poly) : Poly :=
  ⟨p.b+3*p.a, p.c-4*p.a, p.d+5*p.a, p.e-6*p.a,
   p.f+5*p.a, p.g-4*p.a, p.h+3*p.a, -p.a⟩

private def degree (p : Poly) : Nat :=
  if p.h ≠ 0 then 7 else if p.g ≠ 0 then 6 else if p.f ≠ 0 then 5 else
  if p.e ≠ 0 then 4 else if p.d ≠ 0 then 3 else if p.c ≠ 0 then 2 else
  if p.b ≠ 0 then 1 else 0

private abbrev Row := Nat × Nat × Nat × Int × Nat

private def rows (v u h : Nat) (p : Poly) : Nat → List Row
  | 0 => []
  | n+1 =>
    let q := step p
    let tail := rows v u (h+1) q n
    if q.a = 1 ∧ q.b ≤ 0 then (v, u, h+1, -q.b, degree q) :: tail else tail

private def table : List Row :=
  (List.range 8).flatMap fun i =>
    (List.range 3).flatMap fun u => rows (i+1) u 0 (start (i+1) u) (i+1)

-- v, comparison gap, genus, negative of the second coefficient, span.
set_option maxHeartbeats 800000 in
theorem shortTable : table =
    [(1,0,1,0,3), (2,0,1,1,5), (3,0,2,0,5), (3,1,1,1,7),
     (4,1,1,2,7), (4,1,2,1,7), (5,1,3,0,5), (5,2,1,2,7),
     (5,2,2,1,7), (6,2,1,3,7)] := by decide

/-- At most one component can have positive loss after its attachment. -/
theorem smallLoss (v c r span : Int) (hr : 1 ≤ r) (hc : c ≤ 2*v+2)
    (bounds : (v ≤ 1 ∧ 3 ≤ span) ∨ (v ≤ 3 ∧ 5 ≤ span) ∨ (v ≤ 4 ∧ 7 ≤ span)) :
    c-r-span ≤ 2 := by omega

theorem singleLarge (v w : Int) (total : v+w ≤ 8) (large : 5 ≤ v) : w ≤ 3 := by omega

/-- Span five for v = 5 requires genus three and second coefficient zero. -/
theorem five (c r span : Int) (hc : c ≤ 12) (hr : 1 ≤ r)
    (width : 7 ≤ span ∨ (span = 5 ∧ (c = 12 → r = 3))) :
    c-r-span ≤ 5 := by omega

/-- The worst possible margin from a single large component.
The last assumption is the rank gain from the chain of twins. -/
theorem strictMargin (x v u extra c r loss : Int)
    (hx : 0 ≤ x ∧ x ≤ 3) (hv : 5 ≤ v ∧ v ≤ 8) (hu : 0 ≤ u ∧ u ≤ 2)
    (he : 0 ≤ extra) (hc : c ≤ 2*v+2) (hr : 1 ≤ r)
    (budget : x+v+(if x = 0 ∨ x = 3 then 1 else 0)+u+extra ≤ 9)
    (fiveCase : v = 5 ∧ 1 ≤ u → loss ≤ 5)
    (sixCase : v = 6 ∧ u = 2 → loss ≤ 6)
    (ordinary : (v = 5 ∧ 1 ≤ u) ∨ (v = 6 ∧ u = 2) ∨ loss ≤ c-r-8)
    (chain : 7 ≤ v ∧ u = 0 ∧ extra = 0 → 3 ≤ r+2*v+2-c) :
    0 < 8-2*x+2-loss := by omega

end Jones.PairOctahedron
