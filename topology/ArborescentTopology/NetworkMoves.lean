import ArborescentTopology.NetworkCuts

/-!
# Reidemeister replacements in arbitrary exterior diagrams
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

variable {α : Type}

variable {ι κ : Type}

open Sum

def curlGates (s b : Bool) (a c : ι) : PatchList ι 1 :=
  if b then [.crossing s (inl a) (inr 0) (inr 0) (inl c)]
  else [.crossing s (inr 0) (inl a) (inl c) (inr 0)]

def bigonGates (s i j : Bool) (a b c d : ι) : PatchList ι 2 :=
  [.oriented s i j (inl a) (inl b) (inr 0) (inr 1),
    .oriented (!s) i j (inr 0) (inr 1) (inl c) (inl d)]

def triangleL (s i j k : Bool) (a b c d e f : ι) : PatchList ι 3 :=
  [.oriented s i j (inl a) (inl b) (inr 0) (inr 1),
    .oriented s i k (inr 0) (inl c) (inl d) (inr 2),
    .oriented s j k (inr 1) (inr 2) (inl e) (inl f)]

def triangleR (s i j k : Bool) (a b c d e f : ι) : PatchList ι 3 :=
  [.oriented s j k (inl b) (inl c) (inr 0) (inr 1),
    .oriented s i k (inl a) (inr 1) (inr 2) (inl f),
    .oriented s i j (inr 2) (inr 0) (inl d) (inl e)]

variable [Fintype α]

theorem Palette.curl_insert (h : Palette x α) (s b : Bool) (a c : ι) (g : ι → α) :
    internal x g (curlGates s b a c) = weightList x g [.wire a c] := by
  rw [internal,sum_one]
  cases b
  · simp only [curlGates,Bool.false_eq_true,ite_false,weightList,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,Gate.cost]
    exact h.curl_bottom s (g a) (g c)
  simp only [curlGates,ite_true,weightList,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,Gate.cost]
  exact h.curl_top s (g a) (g c)

theorem Palette.bigon_insert (h : Palette x α) (s i j : Bool) (a b c d : ι) (g : ι → α) :
    internal x g (bigonGates s i j a b c d) = weightList x g [.wire a c,.wire b d] := by
  rw [internal,sum_two]
  simp only [bigonGates,weightList,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,Gate.oriented_cost]
  exact h.two s i j (g a) (g b) (g c) (g d)

theorem Palette.triangle_insert (h : Palette x α) (s i j k : Bool) (a b c d e f : ι) (g : ι → α) :
    internal x g (triangleL s i j k a b c d e f) =
    internal x g (triangleR s i j k a b c d e f) := by
  rw [internal,internal,sum_three,sum_three]
  simp only [triangleL,triangleR,weightList,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,Gate.oriented_cost]
  exact h.three s i j k (g a) (g b) (g c) (g d) (g e) (g f)

def Gate.reverse : Gate ι → Gate ι
  | .wire a b => .wire b a
  | .crossing k a b u v => .crossing k u v a b

omit [Fintype α] in
theorem Gate.reverse_cost (x : ℝ) (g : ι → α) (w : Gate ι) :
    Gate.cost x g w.reverse = Gate.cost x g w := by
  cases w with
  | wire => exact same_symm _ _
  | crossing k a b u v =>
    simp only [Gate.reverse,Gate.cost,box_eq,cross,same_symm (g u) (g b),same_symm (g v) (g a)]
    ring

omit [Fintype α] in
theorem reverse_weight (x : ℝ) (g : ι → α) (A : List (Gate ι)) :
    weightList x g (A.map Gate.reverse) = weightList x g A := by
  unfold weightList
  rw [List.map_map]
  exact congrArg List.prod (List.map_congr_left (fun _ _ => Gate.reverse_cost ..))

/-- A finite derivation using only edge names, incidence, signs and strand directions. -/
inductive Move : Network → Network → Prop
  | refl (N) : Move N N
  | symm {N M} : Move N M → Move M N
  | trans {N M P} : Move N M → Move M P → Move N P
  | rename {ι κ : Type} [Fintype ι] [Fintype κ] {A : List (Gate ι)} {B : List (Gate κ)}
      (e : ι ≃ κ) (p : (A.map (Gate.map e)).Perm B) : Move (network ι A) (network κ B)
  | reverse {ι : Type} [Fintype ι] (A : List (Gate ι)) :
      Move (network ι (A.map Gate.reverse)) (network ι A)
  | unit {ι : Type} [Fintype ι] (A : List (Gate ι)) (a) :
      Move (network ι (.wire a a :: A)) (network ι A)
  | tieEdge {ι : Type} [Fintype ι] (a : ι) (V : PatchList ι 1) :
      Move (network _ (tie a V)) (network _ (collapse a V))
  | one {ι : Type} [Fintype ι] (A : List (Gate ι)) (s b a c) :
      Move (insert A (curlGates s b a c)) (network _ (.wire a c :: A))
  | two {ι : Type} [Fintype ι] (A : List (Gate ι)) (s i j a b c d) :
      Move (insert A (bigonGates s i j a b c d)) (network _ (.wire a c :: .wire b d :: A))
  | three {ι : Type} [Fintype ι] (A : List (Gate ι)) (s i j k a b c d e f) :
      Move (insert A (triangleL s i j k a b c d e f)) (insert A (triangleR s i j k a b c d e f))

theorem Move.total {N M} (h : Palette x α) (p : Move N M) :
    Model.total x α N = Model.total x α M := by
  induction p with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | rename e p => exact total_change _ _ e p
  | reverse A => simp only [total_network,reverse_weight]
  | unit A a =>
    simp only [total_network,weightList,List.map_cons,List.prod_cons,Gate.cost,same_self,one_mul]
  | tieEdge a V =>
    rw [total_split,total_network]
    exact Finset.sum_congr rfl fun _ _ => tied ..
  | one A s b a c => exact replace A (h.curl_insert s b a c)
  | two A s i j a b c d => exact replace A (h.bigon_insert s i j a b c d)
  | three A s i j k a b c d e f => exact exchange A (h.triangle_insert s i j k a b c d e f)

theorem Move.equal (p : Move (ofVisits π c) (ofVisits τ d)) : Equal π c τ d := by
  intro x α t h
  rw [← total_visits,← total_visits]
  exact p.total h

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
