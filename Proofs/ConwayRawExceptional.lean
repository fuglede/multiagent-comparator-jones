import Proofs.ConwayIntegralSlots

/-!
Recognition and evaluation of the entire (2,3,q) family. The entries
of each column may have arbitrary phase. The only other inputs are the
three denominators and the signed unit determinant.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

variable {x y z : C}

theorem SS (x : C) : S (S x) = N x := by rfl
theorem NN (x : C) : N (N x) = x := by
  apply eqC <;> simp only [N,Exceptional.minus,neg] <;> grind
theorem scale_S (g : J) (x : C) : scale g (S x) = S (scale g x) := by
  apply eqC <;> simp only [scale,S,rotate,mul,neg] <;> grind
theorem scale_B (g : J) (x : C) : scale g (B x) = B (scale g x) := by
  apply eqC <;> simp only [scale,B,Exceptional.inverseTwist,mul,neg,add] <;> grind
theorem scale_N (g : J) (x : C) : scale g (N x) = N (scale g x) := by
  apply eqC <;> simp only [scale,N,Exceptional.minus,mul,neg] <;> grind

theorem axis_scale (r : Rational x) (q : x.b.c = 0) : ∃ g, Phase g ∧ x = scale g H := by
  obtain ⟨h,i⟩ := r.axis q
  exact ⟨_,h,by rw [scale_H,← i]⟩

theorem left_box (h : Rational x) (a : x.a.c = 2) (b : x.b.c = -1) :
    ∃ g, Phase g ∧ x = N (scale g Exceptional.left) := by
  obtain ⟨g,j,e⟩ := axis_scale h.rot.back.back (by
    simp only [B,Exceptional.inverseTwist,S,rotate,neg,mul,add,a,b]; grind)
  refine ⟨g,j,?_⟩
  change x = N (scale g (S (D (D H))))
  rw [scale_S,scale_D,scale_D,← e,(cancel _).1,(cancel _).1,SS,NN]

theorem right_box (h : Rational x) (a : x.a.c = 3) (b : x.b.c = 1) :
    ∃ g, Phase g ∧ x = scale g Exceptional.right := by
  obtain ⟨g,j,e⟩ := axis_scale h.rot.down.down.down (by
    simp only [D,twist,S,rotate,neg,mul,add,a,b]; grind)
  refine ⟨g,j,?_⟩
  change x = scale g (N (S (B (B (B H)))))
  rw [scale_N,scale_S,scale_B,scale_B,scale_B,← e,
      (cancel _).2,(cancel _).2,(cancel _).2,SS,NN]

def six (z : C) := D (D (D (D (D (D (S z))))))

theorem transfer_six (x z : C) :
    K (N (B (B (B (B (B (B (S x)))))))) (six z) = K x z := by
  rw [K_N]
  unfold K six
  iterate 6 rw [pair_B,(cancel _).2]
  rw [pair_S,SS,commute x,pair_N,commute z]
  simp only [kappa,neg]; grind

theorem forced (x y : C) (a : x.a.c = 1) (b : x.b.c = 0)
    (h : Rational y) (i : y.b.c = 1) :
    K x y = kappa (Surgery.ratio x y.a.c 0) := by
  have t := h.flat
  have j := h.unit_b (Or.inl i)
  simp only [K,kappa,pair,join,mul,neg,shift,add,Surgery.ratio,a,b,i,f] at t j ⊢
  grind

theorem evaluate_six (h : Rational z) (u : 6*z.b.c-z.a.c = 1) :
    K (join Exceptional.left Exceptional.right) z = 132*z.b.c^2-84*z.b.c := by
  have r : Rational (six z) := h.rot.down.down.down.down.down.down
  have a : (six z).a.c = z.b.c := by simp only [six,D,twist,S,rotate,mul]; grind
  have b : (six z).b.c = 1 := by simp only [six,D,twist,S,rotate,neg,mul,add]; grind
  obtain ⟨_,_,_,_,x,y,_⟩ := Exceptional.coefficients
  rw [← transfer_six]
  change K Exceptional.base (six z) = _
  rw [forced _ _ x y r b,a]
  have j := Exceptional.polynomial (-z.b.c) 0
  rw [show - -z.b.c = z.b.c by grind] at j
  grind

theorem fixed_signs (r : Rational x) (s : Rational y) (t : Rational z)
    (i : x.a.c = 2) (j : y.a.c = 3) (a : x.b.c = -1) (b : y.b.c = 1)
    (h : Det (join x y) z) :
    ∃ n : Int, z.a.c^2 = (6*(n:Rat)+1)^2 ∧
      K (join x y) z = 132*(n:Rat)^2+84*(n:Rat) := by
  obtain ⟨⟨_,p⟩,_,w⟩ := t.lattice.coords
  change z.b.c = p at w
  have v : 6*z.b.c-z.a.c = 1 ∨ 6*z.b.c-z.a.c = -1 := by
    simp only [Det,pair,join,mul,neg,add,shift,i,j,a,b] at h; grind
  obtain ⟨g,u,rfl⟩ := left_box r i a
  obtain ⟨f,l,rfl⟩ := right_box s j b
  rw [add_N,K_N,add_phase,K_scale u,add_comm,add_phase,K_scale l,add_comm]
  rcases v with v|v
  · have := evaluate_six t v
    exact ⟨-p,by grind,by grind⟩
  · have k := evaluate_six t.negative (by simp only [N,Exceptional.minus,neg]; grind)
    rw [K_symm,K_N,K_symm] at k
    simp only [N,Exceptional.minus,neg] at k
    exact ⟨p,by grind,by grind⟩

def Family (x y z : C) :=
  ∃ n : Int, z.a.c^2 = (6*(n:Rat)+1)^2 ∧
    K (join x y) z = 132*(n:Rat)^2+84*(n:Rat)

theorem shifted (r : Rational x) (s : Rational y) (t : Rational z)
    (i : x.a.c = 2) (j : y.a.c = 3) (h : Det (join x y) z)
    (m n : Int) (a : x.b.c+m*x.a.c = -1) (b : y.b.c+n*y.a.c = 1) :
    Family x y z := by
  obtain ⟨F,G,u⟩ := powers m
  obtain ⟨L,P,v⟩ := powers n
  have e : pair (join (F x) (L y)) (P (G z)) = pair (join x y) z := by
    rw [add_comm,v.triple,add_comm,u.triple]
  have k := fixed_signs (u.rat r) (v.rat s) (v.flip.rat (u.flip.rat t))
    ((u.coords x).1.trans i) ((v.coords y).1.trans j)
    ((u.coords x).2.trans a) ((v.coords y).2.trans b) (by unfold Det; rwa [e])
  unfold K at k
  rw [e,(v.flip.coords _).1,(u.flip.coords _).1] at k
  exact k

theorem family (r : Rational x) (s : Rational y) (t : Rational z)
    (i : x.a.c = 2) (j : y.a.c = 3) (h : Det (join x y) z) :
    Family x y z := by
  obtain ⟨⟨q,p⟩,a,b⟩ := r.lattice.coords
  obtain ⟨⟨e,k⟩,c,d⟩ := s.lattice.coords
  obtain ⟨w,o⟩ := t.lattice.coords
  change x.a.c = q at a
  change x.b.c = p at b
  change y.a.c = e at c
  change y.b.c = k at d
  have l : q = 2 := Rat.intCast_inj.mp (by grind)
  have f : e = 3 := Rat.intCast_inj.mp (by grind)
  subst q; subst e
  have g := ((At.sum (x := x) (y := y) (a := ⟨2,p⟩) (b := ⟨3,k⟩)
    ⟨a,b⟩ ⟨c,d⟩).unit o).mp h
  simp only [V.UnitVal,V.sum,V.pair] at g
  have p' : p%2 ≠ 0 := by
    intro bad
    have e : p = 2*(p/2) := by omega
    have eq : 2*3*w.p+(p*3+2*k)*w.q = 2*(3*w.p+(p/2*3+k)*w.q) := by
      conv => lhs; rw [e]
      grind
    omega
  have k' : k%3 ≠ 0 := by
    intro bad
    have e : k = 3*(k/3) := by omega
    have eq : 2*3*w.p+(p*3+2*k)*w.q = 3*(2*w.p+(p+2*(k/3))*w.q) := by
      conv => lhs; rw [e]
      grind
    omega
  have up : ∀ a : Int, a%2 ≠ 0 → ∃ m : Int, a+m*2 = -1 :=
    fun a g => ⟨-(a/2)-1,by omega⟩
  rcases (show k%3 = 1 ∨ (-k)%3 = 1 by omega) with u|u
  · obtain ⟨m,v⟩ := up p p'
    have g : k+(-(k/3))*3 = 1 := by omega
    have j1 := congrArg (fun z : Int => (z:Rat)) v
    have j2 := congrArg (fun z : Int => (z:Rat)) g
    exact shifted r s t i j h m (-(k/3)) (by grind) (by grind)
  · obtain ⟨m,v⟩ := up (-p) (by omega)
    have g : -k+(-((-k)/3))*3 = 1 := by omega
    have j1 := congrArg (fun z : Int => (z:Rat)) v
    have j2 := congrArg (fun z : Int => (z:Rat)) g
    have h' : Det (join (mirror x) (mirror y)) (mirror z) := by
      unfold Det at *
      rw [add_mir,pair_mir]
      simp only [neg,bar]; grind
    have u' := shifted r.mir s.mir t.mir i j h' m (-((-k)/3))
      (by simp only [mirror,bar,neg]; grind) (by simp only [mirror,bar,neg]; grind)
    unfold Family at u'
    rw [add_mir,K_mir] at u'
    exact u'

end Jones.Arborescent.Raw
