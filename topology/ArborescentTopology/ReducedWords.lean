import ArborescentTopology.GapConverse

/-!
# Syllables and endpoints in the free product of two groups
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

def letters (x : CoprodI F) : List (Σ i, F i) := by
  classical
  exact (Word.equiv x).toList

def len (x : CoprodI F) := (letters x).length

def Runs (i j : Bool) (x : CoprodI F) := ∃ w : NeWord F i j, w.prod = x

theorem letters_one : letters (1 : CoprodI F) = [] := by
  classical
  change (Word.equiv (Word.equiv.symm (Word.empty : Word F))).toList = []
  rw [Equiv.apply_symm_apply]
  rfl

theorem len_one : len (1 : CoprodI F) = 0 := by rw [len,letters_one];rfl

theorem letters_inj : Function.Injective (letters (F := F)) := by
  classical
  exact fun _ _ h => Word.equiv.injective (Word.ext h)

theorem letters_prod (w : NeWord F i j) : letters w.prod = w.toList := by
  classical
  change (Word.equiv (Word.equiv.symm w.toWord)).toList = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem runs_of_ne (a : x ≠ 1) : ∃ i j, Runs i j x := by
  classical
  have b : Word.equiv x ≠ Word.empty := by
    intro e
    apply a
    apply letters_inj
    rw [letters_one]
    exact congrArg Word.toList e
  obtain ⟨i,j,w,h⟩ := NeWord.of_word _ b
  exact ⟨i,j,w,(congrArg Word.equiv.symm h).trans (Word.equiv.symm_apply_apply x)⟩

theorem Runs.positive (r : Runs i j x) : 0 < len x := by
  obtain ⟨w,rfl⟩ := r
  rw [len,letters_prod]
  exact List.length_pos_iff.mpr w.toList_ne_nil

theorem Runs.ne (r : Runs i j x) : x ≠ 1 := by
  rintro rfl
  have := r.positive
  rw [len_one] at this
  omega

theorem singleton {a : F i} (h : a ≠ 1) : Runs i i (of a) ∧ len (of a) = 1 := by
  let w := NeWord.singleton (M := F) a h
  have e : w.prod = of a := NeWord.prod_singleton a h
  exact ⟨⟨w,e⟩,by rw [← e,len,letters_prod];rfl⟩

theorem Runs.reverse (r : Runs i j x) : Runs j i x⁻¹ := by
  obtain ⟨w,rfl⟩ := r
  exact ⟨w.inv,w.inv_prod⟩

theorem Runs.glue (r : Runs i j x) (t : Runs k l y) (a : j ≠ k) : Runs i l (x * y) := by
  obtain ⟨u,rfl⟩ := r
  obtain ⟨v,rfl⟩ := t
  exact ⟨u.append a v,NeWord.append_prod⟩

theorem Runs.list (r : Runs i j x) (t : Runs k l y) (a : j ≠ k) :
    letters (x*y) = letters x ++ letters y := by
  obtain ⟨u,rfl⟩ := r
  obtain ⟨v,rfl⟩ := t
  rw [← NeWord.append_prod (w₁ := u) (w₂ := v) (hne := a),letters_prod,
    letters_prod,letters_prod,NeWord.toList]

theorem Runs.add (r : Runs i j x) (t : Runs k l y) (a : j ≠ k) : len (x*y) = len x + len y := by
  rw [len,r.list t a,List.length_append]
  rfl

theorem first_ne (w : NeWord F i j) :
    ∃ a : F i, a ≠ 1 ∧ ((i = j ∧ w.prod = of a) ∨
      ∃ k t, i ≠ k ∧ Runs k j t ∧ w.prod = of a * t) := by
  induction w with
  | singleton a h => exact ⟨a,h,.inl ⟨rfl,NeWord.prod_singleton a h⟩⟩
  | @append i j k l u e v ih _ =>
    obtain ⟨a,h,r⟩ := ih
    refine ⟨a,h,.inr ?_⟩
    rw [NeWord.append_prod]
    have b : Runs k l v.prod := ⟨v,rfl⟩
    rcases r with ⟨rfl,c⟩|⟨m,t,d,s,g⟩
    · exact ⟨k,v.prod,e,b,by rw [c]⟩
    exact ⟨m,t*v.prod,d,s.glue b e,by rw [g,mul_assoc]⟩

theorem Runs.first (r : Runs i j x) :
    ∃ a : F i, a ≠ 1 ∧ ((i = j ∧ x = of a) ∨
      ∃ k t, i ≠ k ∧ Runs k j t ∧ x = of a * t) := by
  obtain ⟨w,rfl⟩ := r
  exact first_ne w

theorem Runs.last (r : Runs i j x) :
    ∃ a : F j, a ≠ 1 ∧ ((i = j ∧ x = of a) ∨
      ∃ k t, k ≠ j ∧ Runs i k t ∧ x = t * of a) := by
  obtain ⟨a,h,p⟩ := r.reverse.first
  refine ⟨a⁻¹,inv_ne_one.mpr h,?_⟩
  rcases p with ⟨e,b⟩|⟨k,t,d,s,b⟩
  · exact .inl ⟨e.symm,by rw [map_inv,← b,inv_inv]⟩
  exact .inr ⟨k,t⁻¹,Ne.symm d,s.reverse,by rw [map_inv,← mul_inv_rev,← b,inv_inv]⟩

theorem len_of_le (a : F i) : len (of a) ≤ 1 := by
  by_cases h : a = 1
  · rw [h,map_one,len_one];decide
  exact (singleton h).2.le

theorem Runs.hits (s : Runs i j y) (a : F i) : len (of a * y) ≤ len y := by
  obtain ⟨b,h,t⟩ := s.first
  rcases t with ⟨rfl,rfl⟩|⟨k,t,d,p,rfl⟩
  · rw [← map_mul,(singleton h).2]
    exact len_of_le _
  rw [((singleton h).1.add p d),← mul_assoc,← map_mul]
  by_cases v : a * b = 1
  · rw [v,map_one,one_mul];omega
  rw [((singleton v).1.add p d),(singleton v).2,(singleton h).2]

theorem len_step (a : F i) (x : CoprodI F) : len (of a * x) ≤ 1 + len x := by
  by_cases g : a = 1
  · rw [g,map_one,one_mul];omega
  by_cases u : x = 1
  · rw [u,mul_one,(singleton g).2];omega
  obtain ⟨k,l,s⟩ := runs_of_ne u
  by_cases e : i = k
  · subst k
    exact (s.hits a).trans (by omega)
  rw [(singleton g).1.add s e,(singleton g).2]

theorem len_product (x y : CoprodI F) : len (x*y) ≤ len x + len y := by
  by_cases u : x = 1
  · rw [u,one_mul,len_one,zero_add]
  obtain ⟨i,j,p⟩ := runs_of_ne u
  obtain ⟨a,h,t⟩ := p.first
  rcases t with ⟨_,rfl⟩|⟨k,t,d,q,rfl⟩
  · rw [(singleton h).2]
    exact len_step _ _
  rw [mul_assoc, (singleton h).1.add q d,(singleton h).2]
  have e := len_product t y
  have b := len_step a (t*y)
  omega
termination_by len x
decreasing_by subst x; rw [(singleton h).1.add q d,(singleton h).2];omega

theorem Runs.loss (r : Runs i j x) (t : Runs j k y) : len (x*y) < len x + len y := by
  obtain ⟨a,h,u⟩ := r.last
  have b := t.hits a
  rcases u with ⟨_,rfl⟩|⟨m,z,d,p,rfl⟩
  · rw [(singleton h).2];omega
  rw [mul_assoc,p.add (singleton h).1 d,(singleton h).2]
  have := len_product z (of a*y)
  omega

end Jones.Arborescent.Pillow.Geometry.Reduced
