import ArborescentTopology.DiskOpen

/-!
# Following a connected proper arc through the developed pieces
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Set Ball Comparison Direct

variable {α : Type} {j : α → Plane → Boundary} {K : Bool → Set RoundThree}
    {r : Ball → RoundThree} {D : Transitions j K} {l : Bool → Ball → SphereMap}
    {x y : Ball} {b c e : Bool} {f g : SphereMap}

open SumBall
open Weave (Pairs)

variable {A : Bool → Set Ball} {S : Set Ball}

theorem RoundCap.ends {A : Set Ball} {M : Set RoundThree} (c : RoundCap A M) :
    StandardNear A corners := by
  obtain ⟨d,a,v⟩ := c.collar
  exact ⟨d,a,fun r h p => (c.piece _).symm.trans (v r h false p)⟩

theorem orient_pair (k : ∀ b, RoundCap (A b) (K b)) {z : RoundThree}
    (a : z ∈ range (hemi b)) :
    orientSide b z ∈ K b ↔ z ∈ halves (A false) (A true) := by
  obtain ⟨y,rfl⟩ := a
  rw [orient_hemi,(k b).piece,half_mem (k false).ends (k true).ends]
  cases b <;> rfl

theorem Labels.marked (t : Labels r D l) (v : Continuous r)
    (k : ∀ b, RoundCap (A b) (K b))
    (p : ∀ z, r z ∈ halves (A false) (A true) ↔ z ∈ S)
    (s : IsConnected S) :
    ∃ L, Pairs L (Equator : Set RoundThree) ∧ ∀ z, develop r l z ∈ L ↔ z ∈ S := by
  obtain ⟨w,m⟩ := s.nonempty
  obtain ⟨b,a⟩ := on_side r w
  let L := l b w '' K b
  have eq (x) (i) (d : x ∈ sideOf r i) :
      develop r l x ∈ L ↔ ((l b w)⁻¹ * l i x) (orientSide i (r x)) ∈ K b := by
    rw [t.agree d,show L = l b w '' K b from rfl,Screen.in_image]
    rfl
  have y (x) (i) (d : x ∈ sideOf r i) : orientSide i (r x) ∈ K i ↔ x ∈ S :=
    (orient_pair k d).trans (p _)
  have z : develop r l w ∈ L := ⟨_,(y w b a).mpr m,(t.agree a).symm⟩
  have j (x) (h : x ∈ S) : ∀ᶠ u in 𝓝[S] x, develop r l x ∈ L ↔ develop r l u ∈ L := by
    filter_upwards [(t.near v x).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u q n
    obtain ⟨i,d⟩ := on_side r u
    obtain ⟨d',e⟩ := q _ d
    rw [eq x i d',eq u i d,e]
    have g := (orient_body _ _).mpr d
    have g' := (orient_body _ _).mpr d'
    rcases (t.relative v a d').marks with f|f
    · exact iff_of_true ((f _ g').mpr ((y _ _ d').mpr h)) ((f _ g).mpr ((y _ _ d).mpr n))
    exact iff_of_false (f _ g') (f _ g)
  refine ⟨L,Pairs.trans (Pairs.symm ⟨_,rfl⟩) (k b).knot,?_⟩
  intro x
  constructor
  · intro h
    obtain ⟨i,d⟩ := on_side r x
    rw [eq x i d] at h
    have g := (orient_body _ _).mpr d
    rcases (t.relative v a d).marks with f|f
    · exact (y _ _ d).mp ((f _ g).mp h)
    exact (f _ g h).elim
  intro h
  exact (s.isPreconnected.induction₂ (fun x u => develop r l x ∈ L ↔ develop r l u ∈ L)
    j (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) m h).mp z

theorem separated_straight (k : ∀ b, RoundCap (A b) (K b))
    (v : IsEmbedding r) (o : IsOpen (r '' Ball.edgeᶜ)) (d : SeparatedContact r)
    (p : ∀ z, r z ∈ halves (A false) (A true) ↔ z ∈ S) (s : IsConnected S)
    (u : StandardNear S poles) : Relative S rays := by
  obtain ⟨_,_,_,w⟩ := d
  obtain ⟨D⟩ := cap_transitions k w
  obtain ⟨_,t⟩ := labels v.continuous w D
  obtain ⟨L,h,g⟩ := t.marked v.continuous k p s
  exact paired_straight u (t.embedding v) (t.open_inside v o) h (fun x _ => g x)

end Jones.Arborescent.Pillow.Geometry.Brown
