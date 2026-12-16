import Proofs.ConwayPrune
import Proofs.ConwayAssembly

/-!
Derive marked plans from reduced syntax. The matrix at each internal
edge is determined by the actual sequence of operators. Translations
are arbitrary inputs indexed by their addresses, one per edge.
-/
namespace Jones.Arborescent.Raw
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

open Tree Connector Assembly
abbrev Marks := List Bool → V
def side (ρ : Marks) (i : Bool) : Marks := fun l => ρ (i::l)

def Uses (g : M) (r : V) {a : Slot} : {o : Option Slot} → Link a o → Prop
  | _, .endBox _ => True
  | _, .middle e => e.g = g ∧ e.r = r

inductive Built : Marks → Expr → M → {b : Branch} → {o : Option Slot} → Plan b o → Prop
  | leaf {ρ} : Built ρ .flat M.one .leaf
  | turn {ρ d g b o} {p : Plan b o} : Built ρ d g p → Built ρ (.turn d) (M.turn.mul g) p
  | down {ρ d g b o} {p : Plan b o} : Built ρ d g p → Built ρ (.down d) ((M.twist 1).mul g) p
  | back {ρ d g b o} {p : Plan b o} : Built ρ d g p → Built ρ (.back d) ((M.twist (-1)).mul g) p
  | node {ρ : Marks} {x y : Expr} {g h : M} {v b c o u} {f : Frame v} {p : Plan b o} {q : Plan c u}
      {i : Link f.b o} {j : Link f.c u} :
      f.b.x = orient x.vec → f.c.x = orient y.vec →
      Built (side ρ false) x g p → Uses g (ρ [false]) i →
      Built (side ρ true) y h q → Uses h (ρ [true]) j →
      Built ρ (.sum x y) M.one (.node f p i q j)

def Ports (x a : V) (g : M) : Option Slot → Prop
  | none => True
  | some b => g.det = 1 ∧ V.Projective (g.act b.w) x ∧ V.Projective (g.adj.act a) b.x

variable {x y z a b : V} {g h : M} {o : Option Slot}

theorem twice_sign (x : V) : (x.sign (-1)).sign (-1) = x := by
  apply V.eq <;> simp [V.sign]

theorem rev (u : V.Projective x y) : V.Projective y x := by
  rcases u with rfl|rfl
  · exact .inl rfl
  exact .inr (twice_sign _).symm

theorem chain (u : V.Projective x y) (t : V.Projective y z) : V.Projective x z := by
  rcases u with rfl|rfl
  · exact t
  rcases t with rfl|rfl
  · exact .inr rfl
  exact .inl (twice_sign _)

theorem carries (g : M) (u : V.Projective x y) : V.Projective (g.act x) (g.act y) := by
  rcases u with rfl|rfl
  · exact .inl rfl
  right; apply V.eq <;> simp only [V.sign,M.act] <;> grind

theorem sum_sign (u : V.Projective x y) (v : V.Projective a b) :
    V.Projective (x.sum a) (y.sum b) := by
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · exact .inl rfl
  · right; apply V.eq <;> simp only [V.sign,V.sum] <;> grind
  · right; apply V.eq <;> simp only [V.sign,V.sum] <;> grind
  · left; apply V.eq <;> simp only [V.sign,V.sum] <;> grind

theorem signed (x : V) : V.Projective (orient x) x := by
  unfold orient; split
  · exact .inl rfl
  exact .inr rfl

theorem action (g h : M) (x : V) : (g.mul h).act x = g.act (h.act x) := by
  apply V.eq <;> simp only [M.act,M.mul] <;> grind

theorem reverse_mul (g h : M) : (g.mul h).adj = h.adj.mul g.adj := by
  apply M.eq <;> simp only [M.adj,M.mul] <;> grind

theorem Ports.pre (u : Ports x (h.adj.act a) g o) (k : h.det = 1) :
    Ports (h.act x) a (h.mul g) o := by
  cases o with
  | none => trivial
  | some l =>
    obtain ⟨i,j,m⟩ := u
    simp only [Ports]
    rw [M.det_mul,k,i,action,reverse_mul,action]
    exact ⟨rfl,carries _ j,m⟩

theorem Ports.link {s : Slot} (p : Ports x a g o)
    (c : V.Projective s.x x) (d : V.Projective s.w a)
    (n : o = none → 2 ≤ s.x.q) (r : V) : ∃ t : Link s o, Uses g r t := by
  cases o with
  | none => exact ⟨.endBox (n rfl),trivial⟩
  | some m =>
    obtain ⟨u,i,j⟩ := p
    let e : Edge s m := ⟨g,r,u,chain i (rev c),chain (carries _ d) j⟩
    exact ⟨.middle e,rfl,rfl⟩

theorem Ports.edge {s t : Slot} (p : Ports x y g (some s)) (q : Ports y x h (some t))
    (r : V) : ∃ e : Edge s t, e.g = g.adj.mul h ∧ e.r = r := by
  obtain ⟨i,j,k⟩ := p
  obtain ⟨u,v,w⟩ := q
  refine ⟨⟨g.adj.mul h,r,?_,?_,?_⟩,rfl,rfl⟩
  · rw [M.det_mul,u]; simp only [M.adj,M.det] at *; grind
  · rw [action]; exact chain (carries _ v) k
  · rw [reverse_mul,show g.adj.adj = g by rfl,action]; exact chain (carries _ j) w

theorem frame {k : Int} {p q r : C} (u : V.UnitVal (x.pair (y.sum z)))
    (e : Local (label (orient x).q (orient y).q (orient z).q k) p q r) :
    ∃ f : Frame (label (orient x).q (orient y).q (orient z).q k),
      f.a.x = orient x ∧ f.b.x = orient y ∧ f.c.x = orient z := by
  have hx := (orientation x).1
  have hy := (orientation y).1
  have hz := (orientation z).1
  have h := orient_unit u
  obtain ⟨l,m,n,bal,i,j,t⟩ := V.mark _ _ _ hx hy hz h
  obtain ⟨p,q,r,_⟩ := V.shifted_connector (orient x) (orient y) (orient z) l m n bal
  rw [p] at i
  rw [q] at j
  rw [r] at t
  refine ⟨⟨⟨_,_,l,hx,h,i⟩,⟨_,_,m,hy,?_,j⟩,⟨_,_,n,hz,?_,t⟩,bal,rfl,rfl,rfl,rfl,
    e.ok.2⟩,rfl,rfl,rfl⟩
  · rwa [V.rotate_pair] at h
  · rwa [V.rotate_pair,V.rotate_pair] at h

end Jones.Arborescent.Raw
