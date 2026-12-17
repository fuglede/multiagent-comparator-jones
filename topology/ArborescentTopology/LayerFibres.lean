import ArborescentTopology.LayerTravel

/-!
# Fibres of vertical transport in a double cover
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

theorem mid_pair (d : u.val.1 = v.val.1) : u = v ∨ u = L.partner h v :=
  ((h.orbit _ _).mp (u.prop.trans (by rw [d];exact v.prop.symm))).imp
    (fun e => Subtype.ext (Prod.ext d e)) (fun e => Subtype.ext (Prod.ext d e))

variable [CompactSpace W] [T2Space W]

include h in
theorem agree_along {f g : I → W} (b : Continuous f) (c : Continuous g)
    (w : ∀ t, r (f t) = r (g t)) (o : ∀ t, r (f t) ∉ K) (j : I) (d : f j = g j) : f = g := by
  let f' (t : I) : ↥(r ⁻¹' Kᶜ) := ⟨f t,o t⟩
  let g' (t : I) : ↥(r ⁻¹' Kᶜ) := ⟨g t,show r (g t) ∉ K by rw [← w];exact o t⟩
  have l : f' = g' := h.complement.eq_of_comp_eq (b.subtype_mk _) (c.subtype_mk _)
    (funext fun s => Subtype.ext (w s)) j (Subtype.ext d)
  exact funext fun s => congrArg Subtype.val (congrFun l s)

include h in
theorem Travel.backward (e : T.go (t,u) = T.go (t,v)) (b : L.run (t,u.val.1) ∉ K) :
    u = v := by
  have d := (L.same ((T.over t u).symm.trans ((congrArg r e).trans (T.over t v)))).1
  let f (z : L.Mid r) (s : I) := T.go (toward s t,z)
  have a (z) : Continuous (f z) :=
    T.cont.comp ((toward_cont.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)
  have p := agree_along h (a u) (a v)
    (fun s => by unfold f;rw [T.over,T.over,d])
    (fun s => by unfold f;rw [T.over];exact L.toward_away b s)
    1 (by unfold f;rw [toward_end];exact e)
  have q := congrFun p 0
  unfold f at q
  rw [toward_start,T.mid,T.mid] at q
  exact Subtype.ext (Prod.ext d q)

include h in
theorem Travel.onto {w : W} (e : r w = L.run (t,x)) : ∃ u, u.val.1 = x ∧ T.go (t,u) = w := by
  obtain ⟨z,m⟩ := h.quotient.surjective (L.run (half,x))
  let u : L.Mid r := ⟨(x,z),m⟩
  let v := L.partner h u
  have a : r (T.go (t,u)) = r w := (T.over t u).trans e.symm
  have b : r (T.go (t,v)) = r w := (T.over t v).trans e.symm
  by_cases k : r w ∈ K
  · exact ⟨u,rfl,branch_unique h k a⟩
  rcases (h.orbit _ _).mp a with j|j
  · exact ⟨u,rfl,j⟩
  rcases (h.orbit _ _).mp b with l|l
  · exact ⟨v,rfl,l⟩
  have q := T.backward h (j.trans l.symm) (show L.run (t,u.val.1) ∉ K by rw [← T.over,a];exact k)
  have y : r z ∈ K := (h.fixed _).mpr (congrArg (fun y : L.Mid r => y.val.2) q.symm)
  rw [m,← toward_start t] at y
  exact (L.toward_away (show L.run (t,x) ∉ K by rwa [← e]) _ y).elim

include h in
theorem Travel.constant (u : L.Mid r) (b : ∀ x y, L.run (x,u.val.1) = L.run (y,u.val.1))
    (t : I) : T.go (t,u) = u.val.2 := by
  have d (s : I) : r (T.go (s,u)) = r u.val.2 := (T.over s u).trans ((b s half).trans u.prop.symm)
  by_cases k : r u.val.2 ∈ K
  · exact branch_unique h k (d t)
  have f : (fun s : I => T.go (s,u)) = fun _ => u.val.2 :=
    agree_along h (T.cont.comp (continuous_id.prodMk continuous_const)) continuous_const d
      (fun s => by rw [d];exact k) half (T.mid u)
  exact congrFun f t

end Layer

end Jones.Arborescent.Pillow.Geometry.Comparison
