import ArborescentTopology.TorusBasis

/-!
# The kernel of the actual boundary inclusion is the primitive slope
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Jones.Arborescent.Boundary (det dot Orders Peripheral peripheral)

variable {X : Type} [TopologicalSpace X] {i : Torus → X} {v m : V}

theorem Primitive.companion (p : Primitive v) : ∃ m : V, det m v = 1 := by
  obtain ⟨a,b,e⟩ := p
  exact ⟨⟨b,-a⟩,by simp only [det];grind⟩

def covector (v : V) : V := ⟨v.p,-v.q⟩

theorem covector_order (v : V) : Orders (covector v) v := by
  constructor <;> simp only [dot,covector,V.pair,V.dual] <;> ring

theorem covector_value (v d : V) : dot (covector v) d = det d v := by
  simp only [covector,det,dot];ring

theorem Profile.row_injective [CompactSpace X] [T2Space X] [ConnectedSpace X]
    (p : Profile i v) (k : Continuous i) (l : LocalExtension X)
    {c : Cochain X ℤ} (h : Closed c) (u : Traces i v c (-1)) (x : X) :
    Function.Injective (evaluate h x) := by
  apply evaluate_injective l h x
  intro H _ d t
  obtain ⟨a,b,_⟩ := p.restrict t
  let f := zmultiplesHom H (-a)
  exact ⟨f,(p.exact_iff k (h.map f) t (u.map f) b).mpr (by simp [f])⟩

/-- Inclusion on the abelianized fundamental group, based on the
marked torus. The sign of the interior generator is chosen so that
the image of any determinant-one meridian is +1. -/
def Coordinates (k : Continuous i) (v : V) (z : Plane) :=
  ∃ e : First X (i (wrap z)) ≃+ ℤ,
    ∀ d : V, e (induced k (wrap z) (cycle z d)) = det d v

variable [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem Profile.coordinates (p : Profile i v) (k : Continuous i) (l : LocalExtension X)
    (z : Plane) : Coordinates k v z := by
  obtain ⟨c,h,u⟩ := p.extend (-1 : ℤ)
  have f (d : V) : evaluate h _ (induced k (wrap z) (cycle z d)) = det d v := by
    rw [cycle_inclusion k h u,zsmul_eq_mul,Int.cast_id,det];ring
  obtain ⟨m,e⟩ := p.primitive.companion
  have b : Function.Surjective (evaluate h (i (wrap z))) := by
    intro n
    refine ⟨_,(f (m.sign n)).trans ?_⟩
    simp only [det,V.sign] at e ⊢
    grind
  exact ⟨AddEquiv.ofBijective _ ⟨p.row_injective k l h u _,b⟩,f⟩

omit [CompactSpace X] [T2Space X] [ConnectedSpace X] in
theorem Coordinates.peripheral {k : Continuous i} {z : Plane}
    (c : Coordinates k v z) (e : det m v = 1) :
    Peripheral (covector v) m v ∧
    (∀ d, induced k (wrap z) (cycle z d) = 0 ↔ ∃ n : ℤ, d = v.sign n) ∧
    (∀ x, ∃ n : ℤ, x = n • induced k (wrap z) (cycle z m)) := by
  obtain ⟨f,t⟩ := c
  have b := Jones.Arborescent.Boundary.peripheral (covector_order v) e
  refine ⟨b,fun d => ?_,fun x => ⟨f x,f.injective ?_⟩⟩
  · rw [← f.injective.eq_iff,map_zero,t,← covector_value,b.longitude]
  rw [map_zsmul,t,e,zsmul_eq_mul,Int.cast_id,mul_one]

theorem diagram_longitude (d : Diagram) (a : Primitive d.raw.vec) (z : Plane) :
    Coordinates (Piece.diagram d).cover.embedding.continuous d.raw.vec z := by
  have := (Piece.diagram d).cover.connected
  exact (diagram_profile d a).coordinates _ (diagram_extension d) z

end Jones.Arborescent.Pillow.Geometry.Periods
