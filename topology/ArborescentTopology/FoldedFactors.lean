import ArborescentTopology.FoldNormal

/-!
# Reading generators of each factor from a stable labelled graph
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

namespace Folding

variable {E D : List (Edge F)} {a b c o : ℕ}

theorem Normal.factor (h : Normal E a x b) (v : F i) (e : x = of v) :
    Walk (shade E i) a x b := by
  cases h with
  | start => exact .start _
  | @push _ m _ j u y p r q d =>
    have l := len_of_le v
    rw [← e] at l
    rcases d with t|⟨k,_,t,s⟩
    · have h := q.one t
      rw [t,mul_one] at e ⊢
      have c : j = i := by
        by_contra n
        have b : v ≠ 1 := fun z => (singleton p).1.ne (by rw [e,z,map_one])
        have m := (singleton p).1.reverse.glue (singleton b).1 n
        exact m.ne (by rw [e,inv_mul_cancel])
      rw [← c,← h]
      exact r
    rw [(singleton p).1.add s t,(singleton p).2] at l
    have := s.positive
    omega

theorem Stable.loop (s : Stable E) (u : Full E o) (v : F i) : Walk (shade E i) o (of v) o :=
  ((u (of v)).normal s).factor _ rfl

theorem Stable.sealed (s : Stable E) (u : Full E o) {e : Edge F} (h : e ∈ E) :
    e.src = o ↔ e.dst = o := by
  have t : Walk (shade E e.color) e.src e.label e.dst := .step (shade_iff.mpr ⟨h,rfl⟩)
  obtain ⟨g,b⟩ := e.belongs
  have w := s.loop u g
  rw [b] at w
  constructor
  · intro l
    rw [l] at t
    have v := w.back.join t
    rw [inv_mul_cancel] at v
    exact (s _ _ _ v).symm
  intro l
  rw [l] at t
  have v := t.join w.back
  rw [mul_inv_cancel] at v
  exact s _ _ _ v

theorem Stable.size {n : ℕ} (s : Stable E) (b : Budget E n) : E.length ≤ n := by
  obtain ⟨o,V,u,t,v⟩ := b
  have q (x) (l : x ∈ V) : x = o := by
    obtain ⟨g,p⟩ := t x l
    exact (p.keeps (fun y => y = o) (fun _ m => s.sealed u m)).mp rfl
  have k : V.card ≤ 1 := Finset.card_le_one.mpr (fun a z b y => (q a z).trans (q b y).symm)
  omega

def Edge.read (i : Bool) (e : Edge F) : F i :=
  if v : e.color = i then
    (show e.label ∈ (of (M := F) (i := i)).range by rw [← v];exact e.belongs).choose
  else 1

theorem Edge.read_of {e : Edge F} (k : e.color = i) : of (e.read i) = e.label := by
  rw [read,dite_eq_left k]
  exact (show e.label ∈ (of (M := F) (i := i)).range by rw [← k];exact e.belongs).choose_spec

def gens (E : List (Edge F)) (i : Bool) := (shade E i).map (Edge.read i)

theorem Walk.in_factor (h : Walk (shade E i) a x b) (H : Subgroup (F i))
    (d : ∀ v ∈ gens E i, v ∈ H) : x ∈ H.map (of (M := F)) := by
  induction h with
  | start => exact Subgroup.one_mem _
  | step l => exact ⟨_,d _ (List.mem_map_of_mem l),Edge.read_of (shade_iff.mp l).2⟩
  | join _ _ r t => exact Subgroup.mul_mem _ r t
  | back _ r => exact Subgroup.inv_mem _ r

theorem Stable.generate (s : Stable E) (u : Full E o) (i : Bool) :
    Subgroup.closure {x | x ∈ gens E i} = ⊤ := by
  apply (Subgroup.eq_top_iff' _).mpr
  intro x
  obtain ⟨y,h,e⟩ := (s.loop u x).in_factor (Subgroup.closure {a | a ∈ gens E i})
    (fun _ t => Subgroup.subset_closure t)
  exact of_injective i e ▸ h

theorem size (E : List (Edge F)) : (gens E false).length + (gens E true).length = E.length := by
  simp only [gens,List.length_map,shade]
  induction E with
  | nil => rfl
  | cons e E ih =>
    cases h : e.color <;> simp [h] at ih ⊢ <;> omega

end Folding

end Jones.Arborescent.Pillow.Geometry.Reduced
