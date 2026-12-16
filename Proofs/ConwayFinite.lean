import Proofs.ConwayCatalogue

/-!
Serialize an ordered forest of marked trees in prefix order. A component
starts with 0 for a triple, 1 for an edge. A rational slot is 0 followed
by (q,p). An internal edge is 1 followed by its four matrix entries and
its two translation bits. All slots are recorded after balanced shifts.
Empty summands and parentheses between summands are discarded.
-/
namespace Jones.Arborescent.Catalogue
open Lean.Grind Tree Assembly

def link {a : Slot} : {o : Option Slot} → Link a o → List Int
  | _, .endBox _ => leaf a
  | _, .middle e => edge e

def plan : {x : Branch} → {o : Option Slot} → Plan x o → List Int
  | _, _, .leaf => []
  | _, _, .node _ p g q h => (link g ++ plan p) ++ (link h ++ plan q)

def code : {b : Presentation} → Picture b → List Int
  | _, .empty => []
  | _, .single f _ _ _ => [0] ++ ((leaf f.a ++ leaf f.b) ++ leaf f.c)
  | _, .split p e q => [1] ++ ((edge e ++ plan p) ++ plan q)
  | _, .sum p q => code p ++ code q

def spare : Option Slot → Int
  | none => 0
  | some _ => 16

variable {s t : V} {c d : Int} {x : Branch} {o : Option Slot} {b : Presentation}

theorem nil_cost : Account 0 [] 0 := by
  exact ⟨by decide,by decide,by simp⟩

theorem attach {a : Slot} {p : Plan x o} {g : Link a o}
    (i : Account (spare o) (plan p) c) (j : g.Words s t d) :
    Account 8 (link g ++ plan p) (c+d) := by
  rw [Int.add_comm]
  cases g with
  | endBox u => exact (leaf_cost u j).join i
  | middle e => exact ((edge_cost (e:=e) j).join i).lower (by simp [spare])

theorem plan_cost {p : Plan x o} (h : p.Words s t c) : Account (spare o) (plan p) c := by
  induction p generalizing c with
  | leaf => exact (show c = 0 from h).symm ▸ nil_cost
  | node f p g q k i j =>
    obtain ⟨a,b,c,d,u,v,w,l,rfl⟩ := h
    rw [Int.add_assoc (a+b)]
    exact (attach (i u) v).join (attach (j w) l)

theorem tag (i : Int) (h : i = 0 ∨ i = 1) : Account (-1) [i] 0 := by
  refine ⟨by decide,by simp,?_⟩
  intro j u
  have := one 0
  simp at u; omega

theorem size {p : Picture b} (h : p.Words s t c) : Account 0 (code p) c := by
  induction p generalizing c with
  | empty => exact (show c = 0 from h).symm ▸ nil_cost
  | single f a b' d =>
    obtain ⟨i,j,k,x,y,z,rfl⟩ := h
    obtain ⟨ea,eb,ec⟩ := f.denoms
    have X := leaf_cost (a:=f.a) (by omega) x
    have Y := leaf_cost (a:=f.b) (by omega) y
    have Z := leaf_cost (a:=f.c) (by omega) z
    have H := (tag 0 (.inl rfl)).join ((X.join Y).join Z)
    rw [Int.zero_add] at H
    exact H.lower (by simp)
  | split p e q =>
    obtain ⟨i,j,k,x,y,z,rfl⟩ := h
    have H := (tag 1 (.inr rfl)).join
      (((edge_cost (e:=e) y).join (plan_cost x)).join (plan_cost z))
    rw [Int.zero_add,Int.add_comm j i] at H
    exact H.lower (by simp [spare])
  | sum p q i j =>
    obtain ⟨a,b,u,v,rfl⟩ := h
    exact (i u).join (j v)

def alphabet (k : Int) : List Int :=
  (List.range (2*k+1).toNat).map (fun n : Nat => (n:Int)-k)

def strings (k : Int) : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => [] :: (alphabet k).flatMap (fun i => (strings k n).map (i :: ·))

def catalogue (n : Int) := strings (radius n) (12*n).toNat

theorem enumerated (k : Int) (n : Nat) (p : List Int) (a : p.length ≤ n)
    (u : ∀ i ∈ p, -k ≤ i ∧ i ≤ k) : p ∈ strings k n := by
  induction n generalizing p with
  | zero =>
    have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [strings,this]
  | succ n ih =>
    cases p with
    | nil => simp [strings]
    | cons i p =>
      have t := u i (by simp)
      have e : i ∈ alphabet k := by
        apply List.mem_map.mpr
        exact ⟨(i+k).toNat,List.mem_range.mpr (by omega),by omega⟩
      simp only [List.length_cons] at a
      have g := ih p (by omega) (fun j h => u j (by simp [h]))
      rw [strings]
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨i,e,List.mem_map.mpr ⟨p,g,rfl⟩⟩))

theorem member {p : Picture b} (h : p.Words s t c) {n : Int} (u : c ≤ n) :
    code p ∈ catalogue n := by
  obtain ⟨_,m,j⟩ := size h
  apply enumerated _ _ _ (by omega)
  intro i e
  have := j i e
  have := mono u
  omega

theorem sublevel (s t : V) {p : Picture b} {n : Int} (h : b.score.level ≤ n) :
    code p ∈ catalogue (63*n/2) := by
  obtain ⟨_,_,_,_,_,c,w,j,_⟩ := Assembly.main s t p
  exact member w (by omega)

theorem stable {p : Picture b} {n : Int} (s t : V)
    (h : b.score.curvature - 48*b.score.level ≤ n) :
    code (Stability.reduce p) ∈ catalogue (5*n/4) := by
  obtain ⟨c,w,j,_⟩ := Stability.deficits s t p b.score.cost (by omega)
  exact member w (by omega)

theorem jones {x y : Raw.Expr} {w n : Int} {v : Raw.Laurent.Poly}
    (ρ : Raw.Marks) (s t : V) (r : Raw.Laurent.Represents x y w v)
    (u : V.UnitVal (Raw.Laurent.value v)) (h : Raw.Laurent.curvature v ≤ n) :
    ∃ b, ∃ p : Picture b, Raw.Trace ρ x y p ∧ b.score.curvature = Raw.Laurent.curvature v ∧
      code p ∈ catalogue (5*n/24) := by
  obtain ⟨b,p,f,e,_,_,_,_,_,_,c,hc,_,a,_⟩ := r.bounds u ρ s t
  exact ⟨b,p,f,e,member hc (by omega)⟩

end Jones.Arborescent.Catalogue
