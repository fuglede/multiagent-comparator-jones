import ArborescentTopology.CyclicComponents

/-!
# Restrictions to the two pieces and their common annulus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {c : Cochain X ℤ} {n : ℤ}

structure Indexing (c : Cochain X ℤ) (n : ℤ) where
  index : Sheet c → ZMod n.natAbs
  onto : Function.Surjective index
  near : ∀ p, ∀ᶠ q in 𝓝 p, index q = index p
  paths : ∀ p q, Joined p q ↔ index p = index q
  shift : ∀ p k, index (move k p) = index p + k

def Indexing.transport (a : Indexing c n) {d : Cochain Y ℤ} (f : Sheet d ≃ₜ Sheet c)
    (e : ∀ p k, f (move k p) = move k (f p)) : Indexing d n where
  index := a.index ∘ f
  onto := a.onto.comp f.surjective
  near p := f.continuous.continuousAt.eventually (a.near (f p))
  paths p q := by
    change Joined p q ↔ a.index (f p) = a.index (f q)
    rw [← a.paths]
    exact ⟨fun h => h.map f.continuous,
      fun h => by simpa using h.map f.symm.continuous⟩
  shift p k := by simp only [Function.comp_apply,e,a.shift]

def indexing [PathConnectedSpace X] (h : Closed c) (a : Generator h) (n : ℤ) :
    Indexing (scaled n c) n :=
  ⟨residue,residue_onto _,residue_local h,components h a,residue_move⟩

variable [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem trace_index {i : Torus → X} {v : V} (p : Profile i v) (k : Continuous i)
    (l : LocalExtension X) (h : Closed c) (t : Traces i v c (-n)) :
    Nonempty (Indexing c n) := by
  obtain ⟨d,r,m⟩ := p.extend (-1 : ℤ)
  have := l.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := X)
  have s : Traces i v (scaled n d) (-n) := by
    simpa [scaled] using m.map (zmultiplesHom ℤ n)
  have j := (p.exact_iff k (scaled_closed r n) h s t).mpr rfl
  obtain ⟨F,_,e⟩ := same h (scaled_closed r n) j
  exact ⟨(indexing r (generator p k l r m) n).transport F e⟩

variable {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B} {x y : V}

omit [CompactSpace X] [T2Space X] [ConnectedSpace X] in
theorem weights (p : Profile C.port x) (q : Profile D.port y) (a : Primitive (x.sum y))
    {b : Cochain (attachments C D).Space ℤ}
    (h : Closed b) (t : Traces (outer C D) (x.sum y) b (-n)) :
    Traces C.port x (pull b (attachments C D).left) (-(n*y.q)) ∧
    Traces D.port y (pull b (attachments C D).right) (-(n*x.q)) ∧
    Circ (pull (pull b (attachments C D).left) (attachments C D).l) (-(n*x.q*y.q)) := by
  obtain ⟨u,j,_⟩ := p.restrict (h.pullback (attachments C D).left_continuous)
  obtain ⟨v,k,_⟩ := q.restrict (h.pullback (attachments C D).right_continuous)
  obtain ⟨g,rfl,rfl⟩ := a.split (horizontal_boundary C D h j k).2
  obtain rfl : g = -n := (traces_sum h j k).unique t a
  refine ⟨?_,?_,?_⟩
  · convert j using 1
    simp [mul_comm]
  · convert k using 1
    simp [mul_comm]
  convert Row.belt_period j true using 1
  all_goals first | rfl | simp [mul_comm,mul_left_comm]

end Jones.Arborescent.Pillow.Geometry.Alexander
