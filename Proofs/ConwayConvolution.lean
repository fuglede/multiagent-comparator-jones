import Proofs.ConwayCircle

/-!
Test a Laurent polynomial against arbitrary functions, with a free
exponent shift. This gives a faithful convolution action including
repeated and cancelling coefficients. We use it for the converse.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

namespace Moves
open Laurent

abbrev Test := Int → Int

def act (p : Poly) (f : Test) (n : Int) := weight p (fun k => f (n+k))
def ways (p : Pairing) (f g : Test) (n : Int) := act p.1 f n + act p.2 g n
def top (p : Pairing) (f : Test) := ways p (act loop f) f
def bottom (p : Pairing) (f : Test) := ways p f (act loop f)
def close (p q : Pairing) := numerator (compose p q)

theorem linear (p : Poly) (f g : Test) (k : Int) (n : Int) :
    act p (fun i => k*f i + g i) n = k*act p f n + act p g n := by
  unfold act
  induction p with
  | nil => simp [weight]
  | cons v p i => obtain ⟨_,_⟩ := v; simp only [weight]; grind

theorem distribute (p : Poly) (f g : Test) (n : Int) :
    act p (fun i => f i + g i) n = act p f n + act p g n := by
  simpa using linear p f g 1 n

theorem shifted (p : Poly) (f : Test) (n k : Int) :
    act p (fun i => f (i+k)) n = act p f (n+k) := by
  unfold act
  have E : (fun i => f (n+i+k)) = (fun i => f (n+k+i)) := by
    funext i; rw [show n+i+k=n+k+i by omega]
  rw [E]

theorem act_cons (a k : Int) (p : Poly) (f : Test) (n : Int) :
    act ((a,k)::p) f n = a*f (n+k)+act p f n := rfl

theorem act_nil (f : Test) (n : Int) : act [] f n = 0 := rfl

theorem interchange (p q : Poly) (f : Test) (n : Int) :
    act p (act q f) n = act q (act p f) n := by
  induction p with
  | nil =>
    simp only [act_nil]
    change 0 = weight q (fun _ => 0)
    induction q with
    | nil => rfl
    | cons h q i => obtain ⟨_,_⟩ := h; simp only [weight]; grind
  | cons h p i =>
    obtain ⟨a,k⟩ := h
    have e : act ((a,k)::p) f = (fun i => a*f (i+k)+act p f i) := rfl
    rw [act_cons,e,linear,shifted,i]

theorem prod_act (p q : Poly) (f : Test) (n : Int) :
    act (product p q) f n = act p (act q f) n := by
  unfold act
  rw [weight_product]
  simp only [Int.add_assoc]

theorem add_act (p q : Poly) (f : Test) (n : Int) :
    act (p++q) f n = act p f n + act q f n := weight_add _ _ _

theorem sum_act (p q : Pairing) (f g : Test) (n : Int) :
    ways (compose p q) f g n = ways p (ways q f g) (ways q g (act loop g)) n := by
  unfold ways
  simp only [compose,add_act,prod_act]
  rw [interchange loop,prod_act,distribute,distribute]
  omega

theorem top_act (p : Pairing) (f : Test) (n : Int) :
    act (numerator p) f n = top p f n := by
  rw [numerator,add_act,prod_act,interchange loop]
  unfold top ways; omega

theorem pair_act (p q : Pairing) (f : Test) (n : Int) :
    act (close p q) f n = ways p (top q f) (bottom q f) n := by
  rw [close,top_act,top,sum_act]
  rfl

theorem symm_act (p q : Pairing) (f : Test) (n : Int) :
    act (close p q) f n = act (close q p) f n := by
  simp only [pair_act,top,bottom]
  unfold ways
  rw [distribute,distribute,distribute,distribute]
  rw [interchange p.1 q.1,interchange p.2 q.2,interchange p.1 q.2,interchange p.2 q.1]
  omega

theorem cycle_act (p q r : Pairing) (f : Test) (n : Int) :
    act (close (compose p q) r) f n = act (close (compose q r) p) f n := by
  rw [pair_act,sum_act,symm_act _ p,pair_act]
  have e : act loop (bottom r f) = bottom r (act loop f) := by
    funext k
    unfold bottom ways
    rw [distribute,interchange loop r.1,interchange loop r.2]
  have u : top (compose q r) f = ways q (top r f) (bottom r f) := by
    funext i; exact sum_act q r (act loop f) f i
  have v : bottom (compose q r) f = ways q (bottom r f) (bottom r (act loop f)) := by
    funext i; exact sum_act q r f (act loop f) i
  rw [e,u,v]

theorem assoc_act (p q r : Pairing) (f g : Test) (n : Int) :
    ways (compose (compose p q) r) f g n = ways (compose p (compose q r)) f g n := by
  have E (u v : Test) : ways (compose q r) u v =
      ways q (ways r u v) (ways r v (act loop v)) := funext (sum_act q r u v)
  have e : act loop (ways r g (act loop g)) = ways r (act loop g) (act loop (act loop g)) := by
    funext j
    unfold ways
    rw [distribute,interchange loop r.1,interchange loop r.2]
  rw [sum_act,sum_act,sum_act p (compose q r),E,E,e]

theorem swap_act (p q : Pairing) (f g : Test) (n : Int) :
    ways (compose p q) f g n = ways (compose q p) f g n := by
  rw [sum_act,sum_act q p]
  unfold ways
  rw [distribute,distribute,distribute,distribute]
  rw [interchange p.1 q.1,interchange p.2 q.2,interchange p.1 q.2,interchange p.2 q.1]
  omega

theorem transfer_act (p q r : Pairing) (f : Test) (n : Int) :
    act (close (compose p q) r) f n = act (close q (compose p r)) f n := by
  rw [cycle_act,cycle_act,symm_act q,pair_act,swap_act r p,pair_act]

theorem slide_act (p q r z : Pairing) (f : Test) (n : Int) :
    act (close (compose (compose p q) r) z) f n =
      act (close (compose q r) (compose p z)) f n := by
  rw [← transfer_act,pair_act,assoc_act,pair_act]

theorem root_act {x y a b : Expr} (r : Root x y a b) (f : Test) (n : Int) :
    act (closed x y) f n = act (closed a b) f n := by
  induction r with
  | same => rfl
  | swap => exact symm_act _ _ _ _
  | cycle => exact cycle_act _ _ _ _ _
  | down | back => exact transfer_act _ _ _ _ _
  | @turn x y =>
    change act (close ((bracket x).2,(bracket x).1) (bracket y)) f n =
      act (close (bracket x) ((bracket y).2,(bracket y).1)) f n
    rw [pair_act,pair_act]
    have h (p : Pairing) : top (p.2,p.1) f = bottom p f ∧ bottom (p.2,p.1) f = top p f := by
      constructor <;> funext k <;> simp only [top,bottom,ways] <;> omega
    rw [(h _).1,(h _).2]
    exact Int.add_comm _ _
  | thenDo _ _ i j => exact i.trans j

theorem loop_act (f : Test) (n : Int) :
    act loop f n = -f (n+2)-f (n-2) := by
  simp [loop,act_cons,act_nil,Int.sub_eq_add_neg]

theorem den_act (p : Pairing) (f : Test) (n : Int) :
    act (close p (bracket Vt)) f n = bottom p f n := by
  have e : top (bracket Vt) f = f ∧ bottom (bracket Vt) f = act loop f := by
    constructor <;> funext k <;> simp [top,bottom,bracket,ways,act_cons,act_nil]
  rw [pair_act,e.1,e.2]
  rfl

theorem flat_act (p : Pairing) (f : Test) (n : Int) :
    act (close p (bracket O)) f n = top p f n := by
  have e : top (bracket O) f = act loop f ∧ bottom (bracket O) f = f := by
    constructor <;> funext k <;> simp [top,bottom,bracket,ways,act_cons,act_nil]
  rw [pair_act,e.1,e.2]
  rfl

theorem split_act (p q : Pairing) (f : Test) (n : Int) :
    bottom (compose p q) f n = bottom p (bottom q f) n := by
  have e : act loop (bottom q f) = bottom q (act loop f) := by
    funext k
    unfold bottom ways
    rw [distribute,interchange loop q.1,interchange loop q.2]
  rw [bottom,sum_act,bottom,e]
  rfl

end Moves
end Jones.Arborescent.Raw
