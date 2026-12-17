import ArborescentTopology.Schoenflies

/-!
# Reading an additive period on a subgroup of a transport group
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods

theorem label_cosets {A G H : Type} [AddCommGroup A] [Group G] [Group H]
    {φ : H →* G} (t : Function.Injective φ) (d : H →* Multiplicative A) :
    ∃ f : G → A, ∀ h x, f (φ h * x) = (d h).toAdd + f x := by
  let S (x : G) := Set.range (fun h => φ h * x)
  have a (x) : (S x).Nonempty := ⟨_,1,rfl⟩
  let r (x) := (a x).some
  have v (h x) : r (φ h * x) = r x := by
    have e : S (φ h * x) = S x := by
      ext y
      constructor
      · rintro ⟨g,rfl⟩
        exact ⟨g*h,by dsimp only;rw [map_mul,mul_assoc]⟩
      rintro ⟨g,rfl⟩
      exact ⟨g * h⁻¹,by dsimp only;rw [map_mul,map_inv,mul_assoc,inv_mul_cancel_left]⟩
    unfold r Set.Nonempty.some
    congr 1
    rw [e]
  choose g k using fun x => (show r x ∈ S x from (a x).some_mem)
  have p (x) : φ (g x) * x = r x := k x
  have u (h x) : g (φ h * x) * h = g x := by
    apply t
    apply mul_right_cancel (b := x)
    rw [map_mul,mul_assoc,p,v,p]
  refine ⟨fun x => -(d (g x)).toAdd,?_⟩
  intro h x
  have m := congrArg (fun y => (d y).toAdd) (u h x)
  rw [map_mul] at m
  change (d (g (φ h * x))).toAdd + (d h).toAdd = (d (g x)).toAdd at m
  dsimp only
  rw [← m]
  abel

variable {X W G : Type} [TopologicalSpace X] [TopologicalSpace W] [Group G]

theorem simple_primitive [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (w : System W G) (s : Periods.Small W) (f : C(X,W)) :
    ∃ t : X → G, ∀ x, ∀ᶠ y in 𝓝 x, w.increment s (f x) (f y) * t x = t y := by
  obtain ⟨o⟩ := (inferInstance : Nonempty X)
  obtain ⟨p,_⟩ := routes o
  let a := w.pullback f
  refine ⟨fun x => a.val (p x),?_⟩
  intro x
  filter_upwards [pathComponentIn_mem_nhds (f.continuous.continuousAt (x := x)
    (s.near (f x)))] with y h
  obtain ⟨q,b⟩ := h
  rw [w.read_path s (q.map f.continuous) b,_root_.Path.Homotopic.Quotient.mk_map]
  change a.val (.mk q) * a.val (p x) = _
  rw [← a.trans,Subsingleton.elim ((p x).trans (.mk q)) (p y)]

end Jones.Arborescent.Pillow.Geometry.Holonomy
