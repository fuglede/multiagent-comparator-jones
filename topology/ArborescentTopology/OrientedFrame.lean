import ArborescentTopology.AxesFrame

/-!
# An oriented pair of coordinate axes at every crossing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch

variable {K : Set RoundThree} {n : ℕ}

namespace LocalCrossing

variable {P : Projection K n} {x y : K}

variable (F : Frame P x y)

def Frame.rechart {v w : K} (L : Plane ≃ₜ Plane) (p : Bool → Bool) (t : Bool → I ≃ₜ I)
    (l : L 0 = 0) (b : ∀ i s, L (axis i s) = axis (p i) (t i s))
    (d : F.f (p false) (t false half) = v) (e : F.f (p true) (t true half) = w) :
    Frame P v w where
  f i := F.f (p i) ∘ t i
  cont i := (F.cont _).comp (t i).continuous
  first := d
  second := e
  put := F.put ∘ L
  get := L.symm ∘ F.get
  near := by
    have q := F.near
    have a : ∀ᶠ u in 𝓝 (L 0), F.get (F.put u) = u ∧ map F.put (𝓝 u) = 𝓝 (F.put u) := by rwa [l]
    filter_upwards [L.continuous.continuousAt.eventually a] with z h
    simp only [Function.comp_apply,h.1,Homeomorph.symm_apply_apply,← map_map,L.map_nhds_eq,h.2,and_self]
  draw i s := by simp only [Function.comp_apply,F.draw,b]
  trace i s := by simp only [Function.comp_apply,F.trace,← b,Homeomorph.symm_apply_apply]

def Frame.swap : Frame P y x := F.rechart (Homeomorph.prodComm ℝ ℝ) (!·)
  (fun _ => Homeomorph.refl _) rfl (by rintro (_|_) _ <;> rfl) F.second F.first

def flipCoord (i : Bool) : ℝ ≃ₜ ℝ :=
  if i then Homeomorph.refl _ else Homeomorph.neg ℝ

theorem flip_zero (i) : flipCoord i 0 = 0 := by cases i <;> simp [flipCoord]

theorem flip_axis (i) (s) : flipCoord i (coord s) = coord (orient i s) := by
  cases i
  · change -(2*s.val-1) = 2*(1-s.val)-1
    ring
  rfl

def Frame.direct (t : Bool → Bool) : Frame P x y := F.rechart
  ((flipCoord (t false)).prodCongr (flipCoord (t true))) id (orient ∘ t)
  (Prod.ext (flip_zero _) (flip_zero _)) (by
    rintro (_|_) s <;> simp [axis,flip_axis,flip_zero]) (by
    rw [Function.comp_apply,orient_half];exact F.first) (by
    rw [Function.comp_apply,orient_half];exact F.second)

theorem ordered_frame (e : Angle ≃ₜ K) (P : Projection K n) (D : Crossings K n) (i : Fin n) :
    ∃ B : Frame P (D.hi i) (D.lo i), ∀ b, Ordered e (B.f b) := by
  have t := P.transverse _ (show view (D.hi i).val ∈ doubles view K from
    ⟨_,(D.hi i).prop,_,(D.lo i).prop,mt Subtype.ext (D.disjoint i i),rfl,(D.same i).symm⟩)
  obtain ⟨a,b,m,j,l,⟨F⟩⟩ := frame P t
  have w (z : K) (p : P.project z = P.project (D.hi i)) : z = D.hi i ∨ z = D.lo i := by
    have u := P.project_eq.mp p
    rcases P.binary _ z.prop _ (D.hi i).prop _ (D.lo i).prop u (u.trans (D.same i)) with q|q|q
    · exact .inl (Subtype.ext q)
    · exact .inr (Subtype.ext q)
    exact (D.disjoint i i (Subtype.ext q)).elim
  have k : Nonempty (Frame P (D.hi i) (D.lo i)) := by
    rcases w a j with rfl|rfl <;> rcases w b l with rfl|rfl
    · exact (m rfl).elim
    · exact ⟨F⟩
    · exact ⟨F.swap⟩
    exact (m rfl).elim
  obtain ⟨B⟩ := k
  choose v r using fun i => order e (B.cont i) (B.inj i)
  exact ⟨B.direct v,r⟩

end LocalCrossing

end Jones.Arborescent.Pillow.Geometry.Screen
