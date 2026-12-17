import ArborescentTopology.Budgeted

/-!
# Removing signed factors from a minimum Conway presentation saves ten crossings per factor
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly

variable {K L M J : Set RoundThree} {i j m n m' n' : ℤ} {ρ : Marks}
    {s : Forest} {p : Picture s}

open Graph (SphereFactors SphereSum)
open Comparison (ball_lift ball_product)

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W}

open Reduced (GroupCounts HasFive FiveIndex)

open Trimming (Trim Cut)

/-- Minimum over all Conway presentations of the embedded link,
with arbitrary marking and no restriction on the tree. -/
def conwayMin (K : Set RoundThree) :=
  sInf {n : ℕ | ∃ P : Presentation K, P.left.count + P.right.count = n}

theorem conway_le (P : Presentation K) : conwayMin K ≤ P.left.count + P.right.count :=
  Nat.sInf_le (s := {n | ∃ Q : Presentation K, Q.left.count + Q.right.count = n}) ⟨P,rfl⟩

theorem conway_minimum (P : Presentation K) :
    ∃ Q : Presentation K, Q.left.count + Q.right.count = conwayMin K :=
  Nat.sInf_mem (s := {n | ∃ Q : Presentation K, Q.left.count + Q.right.count = n})
    ⟨_,P,rfl⟩

theorem conway_projection (P : Presentation K) :
    Screen.HasProjection K (conwayMin K) ∧ Screen.crossings K ≤ conwayMin K := by
  obtain ⟨Q,e⟩ := conway_minimum P
  rw [← e]
  exact ⟨Screen.presented_projection Q,(Screen.minimum Q).2⟩

theorem conway_congr (e : Ambient K L) : conwayMin K = conwayMin L := by
  have v : {n | ∃ P : Presentation K, P.left.count + P.right.count = n} =
      {n | ∃ Q : Presentation L, Q.left.count + Q.right.count = n} := by
    ext n
    exact ⟨fun ⟨P,h⟩ => ⟨⟨_,_,e.symm.trans P.realizes⟩,h⟩,
      fun ⟨Q,h⟩ => ⟨⟨_,_,e.trans Q.realizes⟩,h⟩⟩
  exact congrArg sInf v

theorem KnotCounts.save (a : KnotCounts K n m) (P : Presentation K)
    (l : 0 ≤ i) (r : i ≤ m) :
    ∃ (J : Set RoundThree) (Q : Presentation J), Trim K J i ∧ KnotCounts J (n-i) (m-i) ∧
      (Q.left.count:ℤ)+Q.right.count + 10*i ≤ (P.left.count:ℤ)+P.right.count := by
  rcases l.eq_or_lt with rfl|e
  · exact ⟨_,P,.keep (Screen.ambient_refl _),by simpa using a,by omega⟩
  have c := a.cover.1.connected
  have u := a.unit P
  have d := (oriented_represents _ _ (P.single c)).det u
  obtain ⟨s,p,t,b⟩ := Budget.budgeted _ _ (fun _ => ⟨0,0⟩) d
  have f : KnotCounts K (components s) (sphericalCount s) := ⟨P,_,s,p,c,u,t,rfl,rfl⟩
  obtain ⟨_,k⟩ := a.unique f
  obtain ⟨A,x,h⟩ := P.left.placed
  obtain ⟨B,y,j⟩ := P.right.placed
  obtain ⟨D,z,_,w,v,q⟩ := b x y
    (P.realizes.trans ((numerator_relative h j).symm.transport Three.round)) i e (r.trans_eq k)
  obtain ⟨Q,g⟩ := (Trimming.capped w).presentation (Screen.ambient_refl _)
  rw [Diagram.cost,Diagram.cost] at q
  exact ⟨_,Q,v,trim_counts v a,by omega⟩

theorem KnotCounts.minimum_save (a : KnotCounts K n m) (l : 0 ≤ i) (r : i ≤ m) :
    ∃ J, BallRemoval K J i ∧ KnotCounts J (n-i) (m-i) ∧
      (conwayMin J:ℤ) + 10*i ≤ conwayMin K := by
  obtain ⟨P,_⟩ := id a
  obtain ⟨Q,b⟩ := conway_minimum P
  obtain ⟨J,R,t,f,u⟩ := a.save Q l r
  have := conway_le R
  exact ⟨J,ball_removal t a.cover.1 f.cover.1,f,by omega⟩

theorem KnotCounts.lower (a : KnotCounts K n m) : 10*m ≤ (conwayMin K:ℤ) := by
  obtain ⟨_,_,_,v⟩ := a.minimum_save a.nonnegative.1 le_rfl
  omega

end Jones.Arborescent.Pillow.Geometry.Direct
