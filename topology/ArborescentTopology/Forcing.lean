import ArborescentTopology.Propagation

/-!
# Generating the branched double from selected overcrossings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram
attribute [local irreducible] Ball.pt hem atHeight

variable {K : Set RoundThree} {n m : ℕ}

namespace Crossings

variable (D : Crossings K n)

/-- The only possible boundary points of an open region of agreement
are undercrossings whose overcrossing is outside it. -/
def Follows (G : Set K) : Prop :=
  IsOpen G ∧ ∀ y ∈ _root_.closure G, y ∉ G → ∃ i, y = D.lo i ∧ D.hi i ∉ G

/-- A list of overcrossings forcing the entire knot by the undercrossing rule. -/
def Forces (v : Fin m → Fin n) : Prop :=
  ∀ G, D.Follows G → (∀ j, D.hi (v j) ∈ G) → G = Set.univ

variable (P : HeightPair K)

theorem upper (i : Fin n) : ∃ x, (D.hi i).val = P.layer.run (0,x) := by
  obtain ⟨x,a,_⟩ := coordinates (P.positive _ (D.hi i).prop)
  refine ⟨x,((P.ends _ (P.positive _ (D.hi i).prop) a).1.mpr ?_).symm⟩
  rcases P.faces _ (D.hi i).prop with b|b
  · exact b
  have t := D.above i
  rw [b,D.same i] at t
  rcases P.faces _ (D.lo i).prop with l|l
  · rw [l] at t
    exact (not_lt.mpr (P.order _) t).elim
  rw [l] at t
  exact (lt_irrefl _ t).elim

theorem under {x : Boundary} {t : I} {y z : K} (e : y.val = P.layer.run (t,x))
    (f : z.val = P.layer.run (0,x)) (a : y ≠ z) : ∃ i, y = D.lo i ∧ z = D.hi i := by
  change y.val = atHeight x (P.line t x) at e
  change z.val = atHeight x (P.line 0 x) at f
  have k : view y.val = view z.val := by rw [e,f,view_at,view_at]
  have h : altitude y.val ≤ altitude z.val := by
    rw [e,f,altitude_at,altitude_at,P.line_start]
    exact (P.between t x).2
  rcases (D.pair y z k).resolve_left a with ⟨i,⟨b,d⟩|w⟩
  · rw [b,d] at h
    exact (not_lt.mpr h (D.above i)).elim
  exact ⟨i,w⟩

theorem follows {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W} (h : BranchMap r τ K)
    {E : Type} [TopologicalSpace E] {p : E → W} (c : IsCoveringMap p)
    {R : P.layer.Roof r p} {T : P.layer.Travel r} (A : Layer.Propagation R T) :
    D.Follows A.good := by
  refine ⟨(A.open_pairs h c).1,?_⟩
  intro y l m
  obtain ⟨x,t,z,e,f,d,g⟩ := A.obstruction h c l m
  obtain ⟨i,b,rfl⟩ := D.under P e f d
  exact ⟨i,b,g⟩

theorem samples {v : Fin m → Fin n} (a : D.Forces v) : Nonempty (P.caps.Seeds m) := by
  choose x u using D.upper P
  have b (i) : P.caps.cap false (pt 1 (x i)) = (D.hi i).val :=
    (P.caps.wall false (x i)).trans (u i).symm
  refine ⟨fun i => pt 1 (x (v i)),fun i => by rw [b];exact (D.hi _).prop,?_⟩
  intro W _ _ _ r τ S h E _ p f g c l j d y k
  let R := S.roof l j
  obtain ⟨T⟩ := P.layer.travel h
  obtain ⟨A⟩ := R.propagate T c
  have all : A.good = Set.univ := a _ (D.follows P h c A)
    (fun i => (A.upper h c (u (v i))).mpr (d i))
  obtain ⟨z,rfl⟩ := P.caps.clear false k
  let w : K := ⟨_,k⟩
  have e : w.val = P.layer.run (0,z) := P.caps.wall false z
  exact (A.upper h c e).mp (by rw [all];exact Set.mem_univ _)

include D in
theorem generators {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W} (h : BranchMap r τ K) (j : Standard τ)
    (t : Projection K n) (k : IsCircle K)
    {v : Fin (m+1) → Fin n} (a : D.Forces v) (w : W) :
    ∃ f : Fin m → FundamentalGroup W w, Subgroup.closure (Set.range f) = ⊤ := by
  obtain ⟨P,_⟩ := t.graphs k (Nat.zero_le _ |>.trans_lt (v 0).isLt)
  obtain ⟨U⟩ := D.samples P a
  exact U.generators h j w

end Crossings

end Jones.Arborescent.Pillow.Geometry.Screen
