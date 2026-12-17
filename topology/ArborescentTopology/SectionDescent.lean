import ArborescentTopology.LayerSupport

/-!
# Transporting a covering section from the upper face through the whole layer
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball Graph Patch
attribute [local irreducible] Ball.pt hem

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
    {r : W → RoundThree} {τ : W → W}

namespace Layer

variable {L : Layer K} (T : Travel L r) (h : BranchMap r τ K)
    {s t : I} {x y : Boundary} {u v : L.Mid r}
    {E : Type} [TopologicalSpace E] {p : E → W} {a : I × L.Mid r → E}

variable [CompactSpace W] [T2Space W]
variable (c : IsCoveringMap p) (b : Continuous a) (d : ∀ t u, p (a (t,u)) = T.go (t,u))
    (start : ∀ u v, T.go (0,u) = T.go (0,v) → a (0,u) = a (0,v))

include h c b d in
theorem Travel.collapsed (u : L.Mid r)
    (w : ∀ x y, L.run (x,u.val.1) = L.run (y,u.val.1)) (s t : I) : a (s,u) = a (t,u) := by
  have v : (fun s : I => a (s,u)) = fun _ => a (t,u) := by
    refine c.eq_of_comp_eq (b.comp (continuous_id.prodMk continuous_const)) continuous_const ?_ t rfl
    funext y
    exact (d _ _).trans ((T.constant h u w y).trans ((T.constant h u w t).symm.trans (d _ _).symm))
  exact congrFun v s

include h c b d start in
theorem Travel.finish (u : L.Mid r) (k : L.run (1,u.val.1) ∈ K) :
    a (1,u) = a (1,L.partner h u) := by
  classical
  have := L.above_connected h
  let R (t : I) := {z : L.above r | z.val.1.val = L.run (t,z.val.2.val.1)}
  let A := R 0
  let B := R 1
  have o (t) : IsClosed (R t) :=
    isClosed_eq continuous_subtype_val.fst.subtype_val
      (L.cont.comp (continuous_const.prodMk continuous_subtype_val.snd.subtype_val.fst))
  have all : A ∪ B = Set.univ := Set.eq_univ_of_forall (fun z => z.prop)
  let g (z : L.above r) := if z ∈ A then a (0,z.val.2) else a (1,z.val.2)
  have f (z : L.above r) (m : z ∈ B) : g z = a (1,z.val.2) := by
    unfold g
    split
    · rename_i v
      have w : L.run (0,z.val.2.val.1) = L.run (1,z.val.2.val.1) := Eq.trans (Eq.symm v) m
      exact T.collapsed h c b d _ ((L.same w).2.resolve_left zero_ne_one) _ _
    rfl
  have cont : Continuous g := by
    have l : ContinuousOn g A := (b.comp (continuous_const.prodMk continuous_subtype_val.snd)).continuousOn.congr
      (fun z v => ite_eq_left v)
    have t : ContinuousOn g B := (b.comp (continuous_const.prodMk continuous_subtype_val.snd)).continuousOn.congr f
    have v := l.union_of_isClosed t (o 0) (o 1)
    rwa [all,continuousOn_univ] at v
  let flip (z : L.above r) : L.above r := ⟨(z.val.1,L.partner h z.val.2),z.prop⟩
  have cv : Continuous flip := (continuous_subtype_val.fst.prodMk
    ((L.partner_cont h).comp continuous_subtype_val.snd)).subtype_mk _
  have mem (z : L.above r) (t : I) (q : z ∈ R t) : L.run (t,z.val.2.val.1) ∈ K := by
    rw [← show z.val.1.val = L.run (t,_) from q]
    exact z.val.1.prop
  have j : p ∘ g = p ∘ (g ∘ flip) := by
    funext z
    by_cases q : z ∈ A
    · have l : flip z ∈ A := q
      simp only [Function.comp_apply,g,ite_eq_left q,ite_eq_left l,d]
      exact branch_unique h (by rw [T.over];exact mem z 0 q) (by rw [T.over,T.over];rfl)
    have l : z ∈ B := (show z ∈ A ∪ B from z.prop).resolve_left q
    simp only [Function.comp_apply,f _ l,f (flip z) (show flip z ∈ B from l),d]
    exact branch_unique h (by rw [T.over];exact mem z 1 l) (by rw [T.over,T.over];rfl)
  obtain ⟨x,_,n⟩ := L.meets
  obtain ⟨y,e⟩ := h.quotient.surjective (L.run (half,x))
  let z : L.above r := ⟨(⟨_,n⟩,⟨(x,y),e⟩),Or.inl rfl⟩
  have w : g z = g (flip z) := by
    simp only [g,ite_eq_left (show z ∈ A from rfl),ite_eq_left (show flip z ∈ A from rfl)]
    exact start _ _ (branch_unique h (by rw [T.over];exact n) (by rw [T.over,T.over];rfl))
  have eq := c.eq_of_comp_eq cont (cont.comp cv) j z w
  let y : L.above r := ⟨(⟨_,k⟩,u),Or.inr rfl⟩
  exact (f y rfl).symm.trans ((congrFun eq y).trans (f (flip y) rfl))

include h c b d start in
theorem Travel.descend (e : T.go (s,u) = T.go (t,v)) : a (s,u) = a (t,v) := by
  obtain ⟨w,j⟩ := L.same ((T.over _ _).symm.trans ((congrArg r e).trans (T.over _ _)))
  have flat (m : ∀ i j, L.run (i,u.val.1) = L.run (j,u.val.1)) : a (s,u) = a (t,v) := by
    have z : u = v := Subtype.ext (Prod.ext w
      ((T.constant h u m _).symm.trans (e.trans (T.constant h v (by rwa [← w]) _))))
    rw [← z]
    exact T.collapsed h c b d u m s t
  rcases j with rfl|m
  · by_cases k : L.run (s,u.val.1) ∈ K
    · rcases L.clear k with rfl|rfl|m
      · exact start _ _ e
      · rcases mid_pair h w with rfl|z
        · rfl
        rw [z]
        exact (T.finish h c b d start v (by rwa [← w])).symm
      exact flat m
    rw [T.backward h e k]
  exact flat m

end Layer

end Jones.Arborescent.Pillow.Geometry.Comparison
