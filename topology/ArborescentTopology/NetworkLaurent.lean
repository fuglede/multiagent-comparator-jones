import ArborescentTopology.LaurentSums

/-!
# Integral Laurent expansions for arbitrary finite networks of crossings and wires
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

variable {f g : ℝ → ℝ} {a b : ℤ → ℤ}

def Tests (N : Network) (f : ℝ → ℝ) :=
  Laurent f ∧ ∀ (x : ℝ) (α : Type) [Fintype α], Palette x α → total x α N = f x

def strings (p : List (ι × ι)) := p.map (fun v => Gate.wire v.1 v.2)

def strand (p : List (ι × ι)) (i j : ι) := (i,j) ∈ p

def obeys (p : List (ι × ι)) (g : ι → α) := ∀ i j, strand p i j → g i = g j

def literal (p : List (ι × ι)) (α : Type) :
    {g : ι → α // obeys p g} ≃ (Quot (strand p) → α) where
  toFun g := Quot.lift g.val g.prop
  invFun v := ⟨v ∘ Quot.mk _,fun _ _ h => congrArg v (Quot.sound h)⟩
  left_inv _ := rfl
  right_inv v := funext fun y => by obtain ⟨i,rfl⟩ := Quot.exists_rep y;rfl

theorem strings_weight (x : ℝ) (g : ι → α) (p : List (ι × ι)) :
    weightList x g (strings p) = if obeys p g then 1 else 0 := by
  induction p with
  | nil => simp [strings,weightList,obeys,strand]
  | cons h l ih =>
    obtain ⟨u,v⟩ := h
    have q : obeys ((u,v)::l) g ↔ g u = g v ∧ obeys l g := by
      unfold obeys strand
      simp only [List.mem_cons,Prod.mk.injEq]
      exact ⟨fun a => ⟨a _ _ (.inl ⟨rfl,rfl⟩),fun _ _ t => a _ _ (.inr t)⟩,
        fun ⟨h,a⟩ i j t => by rcases t with ⟨rfl,rfl⟩|t;exact h;exact a _ _ t⟩
    change weightList x g (Gate.wire u v :: strings l) = _
    rw [weightList,List.map_cons,List.prod_cons,Gate.cost]
    change same (g u) (g v) * weightList x g (strings l) = _
    rw [ih]
    simp only [q,same]
    split_ifs <;> simp_all

variable [Fintype ι]

theorem strings_tests (p : List (ι × ι)) :
    Tests (network _ (strings p)) (fun x => delta x ^ Nat.card (Quot (strand p))) := by
  refine ⟨Laurent.delta.pow _,?_⟩
  intro x α _ h
  have t := Nat.card_congr (literal p α)
  rw [Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype] at t
  rw [total_network]
  simp only [strings_weight]
  rw [← Finset.sum_filter,Finset.sum_const,t,nsmul_eq_mul,mul_one,Nat.cast_pow,h.size]

theorem total_crossing (x : ℝ) (α : Type) [Fintype α] (s : Bool) (a b u v : ι)
    (L : List (Gate ι)) :
    total x α (network _ (.crossing s a b u v :: L)) =
      parameter x s * total x α (network _ (.wire a v :: .wire b u :: L)) -
        (parameter x s)^2 * total x α (network _ (.wire a b :: .wire u v :: L)) := by
  simp only [total_network,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g _
  simp only [weightList,List.map_cons,List.prod_cons,Gate.cost,box_eq,cross]
  ring

theorem network_tests (L : List (Gate ι)) (p : List (ι × ι)) :
    ∃ f, Tests (network _ (strings p ++ L)) f := by
  induction L generalizing p with
  | nil => rw [List.append_nil];exact ⟨_,strings_tests p⟩
  | cons w L ih =>
    have j (x) (α : Type) [Fintype α] :
        total x α (network _ (strings p ++ w :: L)) =
          total x α (network _ (w :: (strings p ++ L))) := by
      rw [total_network,total_network]
      apply Finset.sum_congr rfl
      intro g _
      simp only [weightList,List.map_append,List.map_cons,List.prod_append,List.prod_cons]
      ring
    cases w with
    | wire a b =>
      obtain ⟨f,t,r⟩ := ih ((a,b)::p)
      exact ⟨f,t,fun x α _ h => (j x α).trans (r x α h)⟩
    | crossing s a b u v =>
      obtain ⟨f,t,r⟩ := ih ((a,v)::(b,u)::p)
      obtain ⟨g,l,w⟩ := ih ((a,b)::(u,v)::p)
      refine ⟨_,((Laurent.parameter s).mul t).sub (((Laurent.parameter s).pow 2).mul l),?_⟩
      intro x α _ h
      rw [j,total_crossing]
      exact congrArg₂ (· - ·) (congrArg (_ * ·) (r x α h)) (congrArg (_ * ·) (w x α h))

theorem Network.tests (N : Network) : ∃ f, Tests N f := network_tests N.gates []

def Network.value (N : Network) := N.tests.choose

theorem Network.laurent (N : Network) : Laurent N.value := N.tests.choose_spec.1

theorem Network.test (N : Network) [Fintype α] (h : Palette x α) : total x α N = N.value x :=
  N.tests.choose_spec.2 x α h

theorem Move.value {M N} (p : Move M N) (t : x ≠ 0) : M.value x = N.value x := by
  refine M.laurent.test N.laurent ?_ t
  intro x α _ h
  rw [← M.test h,← N.test h]
  exact p.total h

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
