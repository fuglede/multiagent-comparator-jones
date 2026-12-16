import ArborescentTopology.FinitePictures

/-!
# Finitely many ambient classes with determinant one and bounded curvature
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Listing

open Topology unitInterval Ball SumBall Screen Insertion

open Raw.Laurent Three

def crossingBox (b : Bool) := action (M.twist (exponent b)) ⟨0,0⟩ flat

def seeds (S : Boxes) :=
  Set.range crossingBox ∪ (fun z : Set Ball × Set Ball => join z.1 z.2) '' (S ×ˢ S)

theorem finite_seeds {S : Boxes} (h : S.Finite) : (seeds S).Finite :=
  (Set.finite_range _).union ((h.prod h).image _)

theorem positive_count {S : Boxes} {n : ℕ} (a : Covers S n) (d : Diagram)
    (h : d.wires ≠ .ring) (z : 0 < d.count) (m : d.count ≤ n+1) : Rep (seeds S) d := by
  induction d with
  | horizontal | vertical => exact (lt_irrefl _ z).elim
  | tile b =>
    have e : crossingBox b ∈ seeds S := Or.inl ⟨b,rfl⟩
    exact ⟨_,collared_flat.marking _ _ (Redraw.twist_det _),
      .start (include_orbit e),(single_crossing b).symm⟩
  | turn d ih => exact (ih (fun u => h (by rw [Diagram.wires,u];rfl)) z m).turn
  | translate k d ih => exact (ih h z m).shifted k
  | sum d e ih jh =>
    rw [Diagram.count] at z m
    rw [Diagram.wires] at h
    have l : d.wires ≠ .ring := fun u => h (by rw [u];rfl)
    have r : e.wires ≠ .ring := fun u => h (by rw [u];cases d.wires <;> rfl)
    by_cases w : d.count = 0
    · exact (jh r (by omega) (by omega)).left (zero_count l w) h
    by_cases t : e.count = 0
    · exact (ih l (by omega) (by omega)).right (zero_count r t) h
    obtain ⟨A,u,b,g⟩ := a d l (by omega)
    obtain ⟨B,v,c,f⟩ := a e r (by omega)
    have p : join A B ∈ seeds S := Or.inr ⟨(A,B),⟨u,v⟩,rfl⟩
    exact ⟨_,b.sum c,.start (include_orbit p),join_relative g f⟩

def trivialBoxes : Boxes := {flat,Screen.vertical}

theorem finite_open (n : ℕ) : ∃ S : Boxes, S.Finite ∧ Covers S n := by
  have t : trivialBoxes.Finite := (Set.finite_singleton _).insert _
  have f : Covers trivialBoxes 0 := by
    intro d h z
    rcases zero_count h (by omega) with ⟨_,e⟩ | ⟨_,e⟩
    · exact ⟨_,Or.inl rfl,collared_flat,e⟩
    · exact ⟨_,Or.inr rfl,vertical_collared,e⟩
  induction n with
  | zero => exact ⟨_,t,f⟩
  | succ n ih =>
    obtain ⟨S,u,a⟩ := ih
    refine ⟨trivialBoxes ∪ hull (seeds S),t.union (finite_hull (finite_seeds u)),?_⟩
    intro d h z
    rcases Nat.eq_zero_or_pos d.count with e | e
    · obtain ⟨_,g,c,v⟩ := f d h e.le
      exact ⟨_,Or.inl g,c,v⟩
    obtain ⟨_,c,b,v⟩ := positive_count a d h e z
    exact ⟨_,Or.inr b.mem,c,v⟩

def knots (n : ℕ) : Set (Set RoundThree) :=
  {K | IsConnected K ∧ ∃ P : Diagram.Presentation K, P.left.count + P.right.count ≤ n}

theorem finite_closed (n : ℕ) :
    ∃ S : Set (Set RoundThree), S.Finite ∧ ∀ K ∈ knots n, ∃ L ∈ S, Ambient K L := by
  obtain ⟨S,f,a⟩ := finite_open n
  let g (z : Set Ball × Set Ball) := Three.round '' numerator z.1 z.2
  refine ⟨_,(f.prod f).image g,?_⟩
  rintro K ⟨h,P,t⟩
  obtain ⟨A,l,_,r⟩ := a P.left (P.single h).1 (by omega)
  obtain ⟨B,u,_,v⟩ := a P.right (P.single h).2.1 (by omega)
  exact ⟨_,⟨(A,B),⟨l,u⟩,rfl⟩,P.realizes.trans ((numerator_relative r v).transport Three.round)⟩

theorem finite_curvature (k : ℤ) :
    ∃ S : Set (Set RoundThree), S.Finite ∧
      ∀ {K : Set RoundThree} (P : Diagram.Presentation K), IsConnected K →
        V.UnitVal (value P.coefficients) → curvature P.coefficients ≤ k →
        ∃ L ∈ S, Ambient K L := by
  obtain ⟨S,f,a⟩ := finite_closed ((5*k/24).toNat)
  refine ⟨S,f,?_⟩
  intro K P h u c
  obtain ⟨_,_,p,_,_,_,_,_,_,n,w,_,_,l,_⟩ :=
    reduction_bound P h u (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  obtain ⟨Q,e,_,_⟩ := trace_projection P p w
  exact a K ⟨h,Q, by omega⟩

/-- Linear and quadratic coefficients of the formal expansion at -1.
The binomial coefficient j(j-1)/2 also applies to negative powers. -/
def linearTerm (v : Poly) := weight v (fun j => -(parity j * j))
def quadraticTerm (v : Poly) := weight v (fun j => parity j * (j*(j-1)/2))

theorem taylor (v : Poly) :
    firstMoment v = -linearTerm v ∧
    secondMoment v = 2*quadraticTerm v - linearTerm v := by
  unfold firstMoment secondMoment linearTerm quadraticTerm
  induction v with
  | nil => simp [Raw.Laurent.weight]
  | cons p v ih =>
    obtain ⟨a,j⟩ := p
    have e : 2*(j*(j-1)/2) = j*(j-1) := by
      have m : j*(j-1)%2 = 0 := by
        rw [Int.mul_emod]
        have d : j%2 = 0 ∧ (j-1)%2 = 1 ∨ j%2 = 1 ∧ (j-1)%2 = 0 := by omega
        rcases d with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> rfl
      omega
    simp only [Raw.Laurent.weight]
    rw [ih.1,ih.2]
    constructor
    · ring
    · have q : j^2 = 2*(j*(j-1)/2)+j := by rw [e]; ring
      rw [q]
      ring

theorem finite_jets (a b c : ℤ) (u : V.UnitVal a) :
    ∃ S : Set (Set RoundThree), S.Finite ∧
      ∀ {K : Set RoundThree} (P : Diagram.Presentation K), IsConnected K →
        value P.coefficients = a → linearTerm P.coefficients = b →
        quadraticTerm P.coefficients = c → ∃ L ∈ S, Ambient K L := by
  obtain ⟨S,f,g⟩ := finite_curvature ((-b)^2-a*(2*c-b))
  refine ⟨S,f,?_⟩
  intro K P h i j k
  apply g P h (i.symm ▸ u)
  obtain ⟨r,s⟩ := taylor P.coefficients
  rw [curvature,r,s,i,j,k]

theorem finite_level (l : ℤ) :
    ∃ S : Set (Set RoundThree), S.Finite ∧
      ∀ {K : Set RoundThree} (P : Diagram.Presentation K), IsConnected K →
        ∀ {ρ : Raw.Marks} {z : Tree.Presentation} {p : Assembly.Picture z} {s t : V} {c : ℤ},
        Raw.Trace ρ P.left.raw P.right.raw p → p.Words s t c →
        2*c ≤ 63*z.score.level → z.score.level ≤ l → ∃ L ∈ S, Ambient K L := by
  obtain ⟨S,f,g⟩ := finite_closed ((63*l/2).toNat)
  refine ⟨S,f,?_⟩
  intro K P h ρ z p s t c v w e b
  obtain ⟨Q,a,_,_⟩ := trace_projection P v w
  exact g K ⟨h,Q, by omega⟩

end Jones.Arborescent.Pillow.Geometry.Listing
