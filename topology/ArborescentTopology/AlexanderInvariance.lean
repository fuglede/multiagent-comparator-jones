import ArborescentTopology.SymmetricDelta

/-!
# Independence of the homeomorphism type of the unmarked exterior
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Polynomial

theorem inverse_matrix {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℚ)
    (l : A*B = 1) (r : B*A = 1) {u : ℚ} (t : Normalized A.charpoly u) :
    B.charpoly = A.charpoly := by
  have h : IsUnit A := ⟨⟨A,B,l,r⟩,rfl⟩
  have k := t.even
  rw [Matrix.charpoly_natDegree_eq_dim] at k
  have v : A.charpoly.coeff 0 = 1 :=
    (congrArg (fun p : ℚ[X] => p.coeff 0) t.reciprocal.symm).trans
      ((coeff_zero_reverse _).trans A.charpoly_monic.leadingCoeff)
  rw [← Matrix.inv_eq_right_inv l,Matrix.charpoly_inv _ h,← Matrix.reverse_charpoly,t.reciprocal,
    Matrix.det_eq_sign_charpoly_coeff,v,k.neg_one_pow,k.neg_one_pow,mul_one,
    Ring.inverse_one,map_one,one_mul,one_mul]

theorem inverse_polynomial {B : Type} [AddCommGroup B] [Module ℚ B] [Module.Finite ℚ B]
    (S T : Module.End ℚ B) (l : S*T = 1) (r : T*S = 1) {u : ℚ} (t : Normalized S.charpoly u) :
    T.charpoly = S.charpoly := by
  classical
  let b := Module.Free.chooseBasis ℚ B
  rw [← LinearMap.charpoly_toMatrix S b] at t ⊢
  rw [← LinearMap.charpoly_toMatrix T b]
  exact inverse_matrix _ _ (by rw [← LinearMap.toMatrix_mul,l,LinearMap.toMatrix_one])
    (by rw [← LinearMap.toMatrix_mul,r,LinearMap.toMatrix_one]) t

theorem change_sign {B : Type} [TopologicalSpace B] {c : Cochain B ℤ} (h : Closed c)
    [Module.Finite ℚ (H1 (Sheet c))] {u : ℚ} (t : Normalized (characteristic h) u)
    {s : ℤ} (j : V.UnitVal s) : (actionOne h s).charpoly = characteristic h := by
  rcases j with rfl|rfl
  · rfl
  apply inverse_polynomial (actionOne h 1) _ _ _ t
  · exact LinearMap.ext fun x => (action_add h 1 (-1) x).trans (action_zero h x)
  exact LinearMap.ext fun x => (action_add h (-1) 1 x).trans (action_zero h x)

open Jones.Arborescent.Boundary (det)

theorem exterior_order (d : Diagram) (a : Primitive d.raw.vec) (z : Plane) (m : V)
    (j : det m d.raw.vec = 1) :
    ∃ c : Cochain (Piece.diagram d).X ℤ, ∃ h : Closed c,
      Generator h ∧ ∃ _ : Module.Finite ℚ (H1 (Sheet c)),
        characteristic h = polynomial d a z m := by
  obtain ⟨c,h,g,t,_,_,F,k⟩ := diagram d a z
  have b := diagram_finite d a 1 one_ne_zero c h t
  have u := k m
  rw [j] at u
  have := finite_dual d a z
  exact ⟨c,h,g,b,intertwines _ _ F u⟩

theorem invariant {d e : Diagram} (a : Primitive d.raw.vec) (b : Primitive e.raw.vec)
    {z w : Plane} {m n : V} (j : det m d.raw.vec = 1) (k : det n e.raw.vec = 1)
    (f : (Piece.diagram d).X ≃ₜ (Piece.diagram e).X) :
    polynomial d a z m = polynomial e b w n := by
  obtain ⟨c,h,P,l,x⟩ := exterior_order d a z m j
  obtain ⟨v,u,Q,r,y⟩ := exterior_order e b w n k
  have := (Piece.diagram d).cover.connected
  have := (diagram_extension d).local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := (Piece.diagram d).X)
  obtain ⟨F,s,p,t⟩ := deck_invariant h u P Q f
  have T := jet e b w n k
  rw [← y] at T ⊢
  rw [← x,← change_sign u T p]
  exact (intertwines _ _ F (fun a => by simpa using (t 1 a).symm)).symm

end Jones.Arborescent.Pillow.Geometry.Alexander
