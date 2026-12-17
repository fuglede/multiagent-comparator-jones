import ArborescentTopology.ExtendHeights

/-!
# Realizing a division into overpasses and underpasses by two height graphs
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison
attribute [local irreducible] Ball.pt hem

variable {K : Set RoundThree} {n : ℕ}

/-- Closed upper and lower portions of the knot, with their ordering at
every common projected point. -/
structure Passes (K : Set RoundThree) where
  up : Set RoundThree
  down : Set RoundThree
  compactUp : IsCompact up
  compactDown : IsCompact down
  union : up ∪ down = K
  touch : (up ∩ down).Nonempty
  over : Set.InjOn view up
  under : Set.InjOn view down
  order : ∀ x ∈ up, ∀ y ∈ down, view x = view y → altitude y ≤ altitude x

namespace Passes

variable (A : Passes K)

theorem up_sub : A.up ⊆ K := Set.subset_union_left.trans A.union.subset

theorem down_sub : A.down ⊆ K := Set.subset_union_right.trans A.union.subset

theorem pair (h : Projection K n) (k : IsConnected K) :
    ∃ P : HeightPair K, ∀ x ∈ K, altitude x = P.top.val (view x) ↔ x ∈ A.up := by
  obtain ⟨f,a⟩ := GraphHeight.interpolate h A.compactUp A.up_sub A.over
  obtain ⟨b,t⟩ := GraphHeight.interpolate h A.compactDown A.down_sub A.under
  have v := A.compactUp.image_of_continuousOn (h.view_cont.mono A.up_sub)
  have w := A.compactDown.image_of_continuousOn (h.view_cont.mono A.down_sub)
  have e : ∀ p ∈ (view '' A.up) ∩ (view '' A.down), b.val p ≤ f.val p := by
    rintro _ ⟨⟨x,u,rfl⟩,y,d,m⟩
    rw [a _ u,← m,t _ d]
    exact A.order x u y d m.symm
  obtain ⟨g,l,c,r⟩ := GraphHeight.raise v w (A.touch.left.image view) e
  have i (x) (u : x ∈ A.up) : altitude x = g.val (view x) :=
    ((l (Set.mem_image_of_mem _ u)).trans (a x u)).symm
  have j (x) (d : x ∈ A.down) : altitude x = (b.lesser g).val (view x) :=
    ((min_eq_left (c _ (Set.mem_image_of_mem view d))).trans (t _ d)).symm
  have m (x) (q : x ∈ K) : x ∈ A.up ∨ x ∈ A.down := show x ∈ A.up ∪ A.down by rwa [A.union]
  obtain ⟨y,u,d⟩ := A.touch
  let P : HeightPair K := ⟨g,b.lesser g,fun _ => min_le_right _ _,k,h.poles,
    fun x q => (m x q).imp (i x) (j x),y,A.up_sub u,i y u,j y d⟩
  refine ⟨P,fun x q => ⟨?_,i x⟩⟩
  intro o
  rcases m x q with z|z
  · exact z
  obtain ⟨p,hp,e⟩ := r _ (Set.mem_image_of_mem view z) (o.symm.trans (t x z).symm)
  have v : altitude p = altitude x := by rw [i _ hp,e];exact o.symm
  exact coordinate_inj (h.poles _ (A.up_sub hp)) (h.poles x q) e v ▸ hp

/-- Only the upper branch locus enters the generator bound. -/
structure Pieces (A : Passes K) (m : ℕ) where
  piece : Fin m → Set RoundThree
  conn : ∀ i, IsConnected (piece i)
  cover : ∀ x, x ∈ A.up ↔ ∃ i, x ∈ piece i

theorem pull_connected {f : Ball → RoundThree} (h : IsEmbedding f) {S : Set RoundThree}
    (c : IsConnected S) (d : S ⊆ Set.range f) : IsConnected (f ⁻¹' S) := by
  have : Nonempty Ball := ⟨pt 1 (mark (false,false))⟩
  have k : ContinuousOn (Function.invFun f) S :=
    h.continuousOn_iff.mpr (continuousOn_id.congr (fun _ q => Function.invFun_eq (d q)))
  have e : f ⁻¹' S = Function.invFun f '' S := by
    ext x
    constructor
    · exact fun a => ⟨_,a,Function.leftInverse_invFun h.injective x⟩
    rintro ⟨y,b,rfl⟩
    rw [Set.mem_preimage,Function.invFun_eq (d b)]
    exact b
  rw [e]
  exact c.image _ k

variable {A} {m : ℕ}

theorem Pieces.graphs (U : A.Pieces m) (h : Projection K n) (k : IsConnected K) :
    ∃ P : HeightPair K, Nonempty (P.caps.Upper m) := by
  obtain ⟨P,e⟩ := A.pair h k
  have f (x) (b : x ∈ K) : x ∈ Set.range (P.caps.cap false) ↔ x ∈ A.up :=
    (P.cap_iff x b).trans (e x b)
  refine ⟨P,⟨fun i => P.caps.cap false ⁻¹' U.piece i,fun i =>
    pull_connected (P.caps.embed _) (U.conn i) ?_,?_⟩⟩
  · intro x l
    have t := (U.cover x).mpr ⟨i,l⟩
    exact (f x (A.up_sub t)).mpr t
  intro x
  change P.caps.cap false x ∈ K ↔ ∃ i, P.caps.cap false x ∈ U.piece i
  rw [← U.cover]
  exact ⟨fun z => (f _ z).mp (Set.mem_range_self x),fun z => A.up_sub z⟩

theorem Pieces.generators {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W} (U : A.Pieces (m+1)) (h : Projection K n)
    (k : IsConnected K) (b : BranchMap r τ K) (j : Standard τ) (x : W) :
    ∃ f : Fin m → FundamentalGroup W x, Subgroup.closure (Set.range f) = ⊤ := by
  obtain ⟨_,⟨V⟩⟩ := U.graphs h k
  exact V.generators b j x

end Passes

end Jones.Arborescent.Pillow.Geometry.Screen
