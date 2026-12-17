import ArborescentTopology.DiskExchange

/-!
# Homeomorphisms joining two capped tangle balls along disjoint disks
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball Comparison Set
open Weave (Pairs)

abbrev SphereMap := RoundThree ≃ₜ RoundThree

/-- Each transition is from the opposite ball to the indicated ball. -/
structure Transitions {α : Type} (j : α → Plane → Boundary) (K : Bool → Set RoundThree) where
  region : α → Set RoundThree
  disjoint : ∀ i k, i ≠ k → Disjoint (region i) (region k)
  step : Bool → α → SphereMap
  undo : ∀ b i, (step b i).symm = step (!b) i
  lands : ∀ b i, MapsTo (step b i) body (region i)
  deeper : ∀ b i k, i ≠ k → MapsTo (step b i) (region k) (region i \ body)
  touch : ∀ b i x, x ∈ body → step b i x ∈ body → step b i x = x ∧ x ∈ range rim
  fixed : ∀ b i p, p ∈ unit → step b i (rim (j i p)) = rim (j i p)
  full : ∀ b i p, p ∈ unit → body ∪ step b i '' body ∈ 𝓝 (rim (j i p))
  marked : ∀ b i, (∀ x, step b i x ∈ K b ↔ x ∈ K (!b)) ∨ Disjoint (region i) (K b)

variable {α : Type} {j : α → Plane → Boundary} {K : Bool → Set RoundThree}

theorem transitions {F : Set Boundary} (u : Grid.Disks F α j)
    (k : ∀ b, Pairs (K b) (Equator : Set RoundThree))
    {f : α → Space → RoundThree} (d : ∀ i, FlatDisk (j i) (f i))
    (p : ∀ i l, i ≠ l → Disjoint (range (f i)) (range (f l)))
    (m : ∀ b i x, f i x ∈ K b ↔ j i x.1 ∈ corners) :
    Nonempty (Transitions j K) := by
  let P (i) := j i 0 ∈ corners
  have v (i) := (d i).chart.comp flatten.isOpenEmbedding
  have a (b i) (t : P i) (x) : (f i ∘ flatten) x ∈ K b ↔ x ∈ line := by
    rw [Function.comp_apply,m]
    change j i x.1 ∈ corners ↔ x.1 = 0
    exact ⟨u.marks _ _,fun h => h.symm ▸ t⟩
  choose h t using fun i => exchange (v i) (k true) (k false) (a true i) (a false i)
  let g (b : Bool) (i : α) := if b then (h i).symm else h i
  have e (b i) : Exchange (f i ∘ flatten) (K (!b)) (K b) (P i) (g b i) := by
    cases b
    · exact t i
    exact (t i).symm
  have r (i) : upper (f i) ⊆ range (f i) := by rintro _ ⟨x,rfl⟩;exact ⟨_,rfl⟩
  have y (i l) (q : i ≠ l) := (p _ _ q).mono (r i) (r l)
  have w (b i) : MapsTo (g b i) body (upper (f i)) :=
    fun _ l => ((e _ _).inside _).mpr ((d _).beyond l)
  refine ⟨⟨fun i => upper (f i),y,g,?_,w,?_,?_,fun b i _ l => (e b i).fixed _ ((d i).on_face l),
    fun b i _ l => (d i).joined l (e b i),?_⟩⟩
  · intro b i
    cases b <;> rfl
  · intro b i l q x z
    have n : x ∉ upper (f i) := fun c => disjoint_left.mp (y i l q) c z
    exact ⟨((e b i).inside _).mpr ((eq_univ_iff_forall.mp (cells_all _) _).resolve_left n),
      fun c => n (((e b i).outside x).mp ((d i).beyond c))⟩
  · intro b i x l q
    have s := (d i).tangent q (w b i l)
    have z := (e b i).fixed _ ⟨w b i l,s.1⟩
    exact ⟨(g b i).injective z,(g b i).injective z ▸ s.2⟩
  intro b i
  by_cases z : P i
  · exact .inl ((e b i).marked z)
  right
  apply disjoint_left.mpr
  intro x a b'
  obtain ⟨y,rfl⟩ := r i a
  have l := (m b i y).mp b'
  exact z (by unfold P;rwa [← u.marks i y.1 l])

end Jones.Arborescent.Pillow.Geometry.Brown
