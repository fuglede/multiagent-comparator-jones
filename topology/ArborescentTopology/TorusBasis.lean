import ArborescentTopology.BoundaryLoops

/-!
# The two slope loops form an integral basis at every base point of the torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

attribute [local instance] Branched.two_pos
variable {X G : Type} [TopologicalSpace X] [AddCommGroup G]

theorem evaluate_injective [CompactSpace X] [T2Space X] [ConnectedSpace X]
    (p : LocalExtension X) {c : Cochain X G} (h : Closed c) (x : X)
    (u : ∀ {H : Type} [AddCommGroup H] {d : Cochain X H}, Closed d →
      ∃ f : G →+ H, Exact (change f c - d)) :
    Function.Injective (evaluate h x) := by
  have := p.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := X)
  obtain ⟨s⟩ := p.small_loops
  obtain ⟨d,k,t⟩ := s.all_evaluations x (AddMonoidHom.id (First X x))
  obtain ⟨f,e⟩ := u k
  rw [same_evaluation (h.map f) k x,t,evaluate_map h] at e
  exact Function.LeftInverse.injective (g := f) fun a => DFunLike.congr_fun e a

theorem Row.map {H : Type} [AddCommGroup H] {c : Cochain Torus G} {a b : G}
    (h : Row c a b) (f : G →+ H) : Row (change f c) (f a) (f b) := by
  obtain ⟨F,u,v⟩ := h
  exact ⟨f ∘ F,fun x => (u x).map f,fun z k => by simp [v,map_zsmul]⟩

def combine (a b : G) : ℤ × ℤ →+ G :=
  AddMonoidHom.mk' (fun d => d.1 • a + d.2 • b) (by
    rintro ⟨i,j⟩ ⟨k,l⟩
    simp only [Prod.fst_add,Prod.snd_add,add_zsmul]
    abel)

theorem basis_injective {c : Cochain Torus (ℤ × ℤ)} (h : Closed c)
    (r : Row c (1,0) (0,1)) (x : Torus) : Function.Injective (evaluate h x) := by
  apply evaluate_injective torus_extension h x
  intro H _ d k
  obtain ⟨a,b,t⟩ := k.row
  refine ⟨combine a b,((r.map _).exact_iff t).mpr ?_⟩
  simp [combine]

theorem basis_value {c : Cochain Torus (ℤ × ℤ)} (h : Closed c)
    (r : Row c (1,0) (0,1)) (z : Plane) (d : V) :
    evaluate h (wrap z) (cycle z d) = (d.q,d.p) := by
  rw [cycle_value h r]
  ext <;> simp

theorem torus_basis (z : Plane) :
    ∃ e : First Torus (wrap z) ≃+ ℤ × ℤ, ∀ d : V, e (cycle z d) = (d.q,d.p) := by
  obtain ⟨c,h,r⟩ := Row.realize ((1,0) : ℤ × ℤ) (0,1)
  have b : Function.Surjective (evaluate h (wrap z)) := by
    rintro ⟨i,j⟩
    exact ⟨_,basis_value h r z ⟨i,j⟩⟩
  exact ⟨AddEquiv.ofBijective _ ⟨basis_injective h r _,b⟩,basis_value h r z⟩

theorem cycle_onto (z : Plane) : Function.Surjective (cycle z) := by
  obtain ⟨e,k⟩ := torus_basis z
  intro b
  exact ⟨⟨(e b).1,(e b).2⟩,e.injective (k _)⟩

theorem chart_image (g : M.Marking) (z : Plane) (d : V) :
    HEq (induced (lift_continuous g) (wrap z) (cycle z d))
      (cycle (affine g z) (g.linearPart.act d)) := by
  obtain ⟨c,h,r⟩ := Row.realize ((1,0) : ℤ × ℤ) (0,1)
  have t {u v : Torus} (x : First Torus u) (y : First Torus v)
      (e : u = v) (a : evaluate h _ x = evaluate h _ y) : HEq x y := by
    subst v
    exact heq_of_eq (basis_injective h r u a)
  exact t _ _ (lift_wrap g z) (cycle_chart h r g z d)

end Jones.Arborescent.Pillow.Geometry.Periods
