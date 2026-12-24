import SizeDepth.Uniform.Compose
import Shared.Complexity.PolyTime.Tactic
import Shared.Complexity.PolyTime.Binary.Nat

/-! Each way of building formulas preserves uniformity. With these rules the library's tactic `polytime` proves that a family is
uniform by following its definition. -/

noncomputable section

namespace SizeDepth

open Complexity

variable {Ω ν ν' : Type}

/-- A digit of a number, at a position that is written in binary. -/
theorem ptime_testBit {e : Ω → Tree} {p l : Ω → ℕ} (hp : BTime e p) (hl : BTime e l) :
    PTime e fun ω => (p ω).testBit (l ω) := by
  obtain ⟨k, hk, lt⟩ := hp.exists_length
  refine (hp.testBit (.minBinary hl hk)).congr fun ω => ?_
  rcases le_total (l ω) (k ω) with le | le
  · rw [min_eq_left le]
  · rw [min_eq_right le, Nat.testBit_lt_two_pow (lt ω), Nat.testBit_lt_two_pow ((lt ω).trans_le (Nat.pow_le_pow_right two_pos le))]

namespace Op

/-- The formula with this operation at the root and these children. -/
def node {ι : Type} (a b : Expr ν ι) : Op ν → Expr ν ι
  | const v => .const v
  | guess n j => .guess n j
  | add => a + b
  | mul => a * b
  | sum n k => .sum n k a

def rename (ρ : ν → ν') : Op ν → Op ν'
  | const v => const v
  | guess n j => guess (ρ n) j
  | add => add
  | mul => mul
  | sum n k => sum (ρ n) k

variable [Coded ν] [Coded ν'] {e : Ω → Tree} {o : Ω → Op ν}

@[ptime] theorem ptime_parts (h : PTime e o) : PTime e fun ω => (o ω).parts := h

@[ptime] theorem ptime_rename [Finite ν] (ρ : ν → ν') (h : PTime e o) : PTime e fun ω => (o ω).rename ρ :=
  have h := ptime_parts h
  show PTime e fun ω => ((o ω).rename ρ).parts from
    (h.fst.pair ((h.snd.fst.optionMap (f := fun _ => ρ) (.of_finite ρ)).pair h.snd.snd)).congr fun ω => by
      rcases o ω with (_ | _) | _ | _ | _ | _ <;> rfl

end Op

namespace Uniform

variable [Coded ν] [Coded ν'] {ι κ : Ω → Type} [∀ ω, Coded (ι ω)] [∀ ω, Coded (κ ω)] {e : Ω → Tree}
  {F G : ∀ ω, Expr ν (ι ω)}

theorem leaf (h : PTime e fun ω => (F ω).label) (leaf : ∀ ω side, F ω = (F ω).child side) : Uniform e F :=
  ⟨{ Node := fun _ => Unit, expr := fun ω _ => F ω, root := fun _ => (), child := fun _ _ _ => ()
     expr_root := fun _ => rfl, expr_child := fun ω _ => leaf ω
     short := .const _, ptime_root := .const _, ptime_child := fun _ => .const _, ptime_label := h.weaken }⟩

@[ptime] theorem ite {c : Ω → Prop} [∀ ω, Decidable (c ω)] (hc : PDec e c) (hF : Uniform e F) (hG : Uniform e G) :
    Uniform e fun ω => if c ω then F ω else G ω :=
  branch hc ((hF.pull _ ptree_sub).congr fun p => ite_eq_left p.2) ((hG.pull _ ptree_sub).congr fun p => ite_eq_right p.2)

@[ptime] theorem dite {c : Ω → Prop} [∀ ω, Decidable (c ω)] {F : ∀ ω, c ω → Expr ν (ι ω)} {G : ∀ ω, ¬c ω → Expr ν (ι ω)}
    (hc : PDec e c) (hF : Uniform (sub e c) fun p => F p.1 p.2) (hG : Uniform (sub e fun ω => ¬c ω) fun p => G p.1 p.2) :
    Uniform e fun ω => if h : c ω then F ω h else G ω h :=
  branch hc (hF.congr fun p => dite_eq_left p.2) (hG.congr fun p => dite_eq_right p.2)

@[ptime] theorem zero : Uniform e fun ω => (0 : Expr ν (ι ω)) := leaf (.inr (.const (Op.const false))) fun _ _ => rfl
@[ptime] theorem one : Uniform e fun ω => (1 : Expr ν (ι ω)) := leaf (.inr (.const (Op.const true))) fun _ _ => rfl

@[ptime] theorem bit {b : Ω → Bool} (h : PTime e b) : Uniform e fun ω => (.const (b ω) : Expr ν (ι ω)) :=
  (ite (.eq h (.const true)) one zero).congr fun ω => by cases b ω <;> rfl

@[ptime] theorem var {i : ∀ ω, ι ω} (h : PTime e i) : Uniform e fun ω => (.var (i ω) : Expr ν (ι ω)) :=
  leaf (.inl h) fun _ _ => rfl

@[ptime] theorem guess {n : Ω → ν} {j : Ω → ℕ} (hn : PTime e n) (hj : BTime e j) :
    Uniform e fun ω => (.guess (n ω) (j ω) : Expr ν (ι ω)) :=
  leaf (.inr (f := fun ω => Op.guess (n ω) (j ω)) ((PTime.const (2 : Fin 6)).pair (hn.some.pair hj))) fun _ _ => rfl

@[ptime] theorem node {o : Ω → Op ν} (ho : PTime e o) (hF : Uniform e F) (hG : Uniform e G) :
    Uniform e fun ω => (o ω).node (F ω) (G ω) := by
  -- First the node alone, with two variables as its children. The root is called `none`.
  let child (side : Bool) (p : Fin 6 × Option Bool) : Option Bool :=
    p.2.or (if p.1 ≤ 2 then none else some (side && p.1 != 5))
  have label : PTime (ext e fun _ => Option Bool) fun p => p.2.elim (Sum.inr (o p.1)) fun n => .inl n := by ptime
  have alone : Uniform e fun ω => (o ω).node (.var false) (.var true) :=
    ⟨{ Node := fun _ => Option Bool
       expr := fun ω n => n.elim ((o ω).node (.var false) (.var true)) .var
       root := fun _ => none
       child := fun ω n side => child side ((o ω).parts.1, n)
       expr_root := fun _ => rfl
       expr_child := by rintro ω (_ | n) (_ | _) <;> rcases o ω with (_ | _) | _ | _ | _ | _ <;> rfl
       short := .const _
       ptime_root := .const _
       ptime_child := fun side =>
         (PTime.of_finite (child side)).subst (f := fun _ => child side) ((Op.ptime_parts ho).fst.weaken.pair .var)
       ptime_label := label.congr (by rintro ⟨ω, _ | n⟩ <;> dsimp only <;> cases o ω <;> rfl) }⟩
  exact (alone.subst (f := fun ω side => if side = true then G ω else F ω) (by ptime)).congr fun ω => by cases o ω <;> rfl

@[ptime] theorem add (hF : Uniform e F) (hG : Uniform e G) : Uniform e fun ω => F ω + G ω := node (.const Op.add) hF hG
@[ptime] theorem mul (hF : Uniform e F) (hG : Uniform e G) : Uniform e fun ω => F ω * G ω := node (.const Op.mul) hF hG

@[ptime] theorem sum {n : Ω → ν} {k : Ω → ℕ} (hn : PTime e n) (hk : BTime e k) (hF : Uniform e F) :
    Uniform e fun ω => .sum (n ω) (k ω) (F ω) :=
  node (o := fun ω => .sum (n ω) (k ω)) ((PTime.const (5 : Fin 6)).pair (hn.some.pair hk)) hF hF

@[ptime] theorem sumElim {β γ : Ω → Type} [∀ ω, Coded (β ω)] [∀ ω, Coded (γ ω)] {s : ∀ ω, β ω ⊕ γ ω}
    {f : ∀ ω, β ω → Expr ν (ι ω)} {g : ∀ ω, γ ω → Expr ν (ι ω)} (hs : PTime e s) (hf : Uniform (ext e β) fun p => f p.1 p.2)
    (hg : Uniform (ext e γ) fun p => g p.1 p.2) : Uniform e fun ω => Sum.elim (f ω) (g ω) (s ω) := by
  have right (p : {ω // (s ω).getLeft? = none}) : ∃ c, s p.1 = .inr c := by have := p.2; cases h : s p.1 <;> simp_all
  have left (p : {ω // ¬(s ω).getLeft? = none}) : ∃ b, s p.1 = .inl b := by have := p.2; cases h : s p.1 <;> simp_all
  choose c hc using right
  choose b hb using left
  have pc : PTime (sub e _) c := PTree.snd (hs.restrict.congr fun p => (hc p).symm)
  have pb : PTime (sub e _) b := PTree.snd (hs.restrict.congr fun p => (hb p).symm)
  refine branch (c := fun ω => (s ω).getLeft? = none) (.eq hs.getLeft? .none) ?_ ?_
  · exact (hg.pull (fun p : Subtype _ => ⟨p.1, c p⟩) (ptree_sub.node pc)).congr fun p => congrArg _ (hc p)
  · exact (hf.pull (fun p : Subtype _ => ⟨p.1, b p⟩) (ptree_sub.node pb)).congr fun p => congrArg _ (hb p)

/-- **Rewriting a uniform formula node by node.** Each node is replaced by a formula `body` that depends on its label and on
a state in the finite type `σ`, and whose leaves may call for the rewritten children. -/
theorem rewrite {σ : Type} [Coded σ] [Finite σ] (hF : Uniform e F) (T : ∀ ω, σ → Expr ν (ι ω) → Expr ν' (κ ω))
    (body : ∀ ω, σ → ι ω ⊕ Op ν → Expr ν' (κ ω ⊕ σ × Bool))
    (eq : ∀ ω s a, T ω s a = (body ω s a.label).subst (Sum.elim .var fun call => T ω call.1 (a.child call.2)))
    (guarded : ∀ ω s l call, body ω s l ≠ .var (.inr call))
    (h : Uniform (ext (ext e fun _ => σ) fun p => ι p.1 ⊕ Op ν) fun p => body p.1.1 p.1.2 p.2) (s : σ) :
    Uniform e fun ω => T ω s (F ω) := by
  obtain ⟨D⟩ := hF
  refine ((of_equations (e := e) (κ := fun ω => σ × D.Node ω) (F := fun ω n => T ω n.1 (D.expr ω n.2))
    (fun ω n => (body ω n.1 (D.expr ω n.2).label).subst fun i => .var (i.elim (fun i => .inl i) fun call =>
      .inr (call.1, if call.2 = true then D.child ω n.2 true else D.child ω n.2 false)))
    (fun ω n => ?_) (fun ω n n' => ?_) ((Bounded.const σ).prod D.short) ?_).pull (fun ω => ⟨ω, s, D.root ω⟩)
    ((PTime.const s).pair D.ptime_root).ptree_ext).congr fun ω => by simp only [D.expr_root]
  · rw [eq, Expr.subst_subst]
    congr 1
    funext i
    rcases i with _ | ⟨_, _ | _⟩ <;> simp [D.expr_child]
  · rcases is : body ω n.1 (D.expr ω n.2).label with _ | (_ | _) | _ | _ | _ | _ <;>
      first | exact absurd is (guarded _ _ _ _) | exact nofun
  · have := D.ptime_child true; have := D.ptime_child false
    exact .subst (h.pull (fun p : Σ ω, σ × D.Node ω => ⟨⟨p.1, p.2.1⟩, (D.expr p.1 p.2.2).label⟩)
      ((ptree_ext.node PTime.var.fst).node (D.ptime_label.pull (fun p : Σ ω, σ × D.Node ω => ⟨p.1, p.2.2⟩)
        (ptree_ext.node PTime.var.snd)))) (by ptime)

@[ptime] theorem rename [Finite ν] (ρ : ν → ν') (hF : Uniform e F) : Uniform e fun ω => (F ω).rename ρ :=
  hF.rewrite (σ := Unit) (fun _ _ a => a.rename ρ)
    (fun _ _ l => l.elim (fun i => .var (.inl i)) fun o => (o.rename ρ).node (.var (.inr ((), false))) (.var (.inr ((), true))))
    (fun _ _ a => by cases a <;> rfl) (by rintro _ _ (_ | _ | _ | _ | _ | _) _ <;> exact nofun) (by ptime) ()

/-- A node of a balanced tree is named by its height and its number. -/
theorem tree (o : Op ν) {k : Ω → ℕ} {f : ∀ ω, ℕ → Expr ν (ι ω)} (hk : PTime e k)
    (hf : Uniform (ext e fun _ => Binary ℕ) fun p => f p.1 p.2.val) :
    Uniform e fun ω => .tree (fun a b => o.node a b) (f ω) (k ω) 0 := by
  have subst {ι κ} (a b : Expr ν ι) (g : ι → Expr ν κ) : (o.node a b).subst g = o.node (a.subst g) (b.subst g) := by
    cases o <;> rfl
  have short : Bounded e fun ω => {n : ℕ × Binary ℕ // n.1 ≤ k ω ∧ (n.2.val + 1) * 2 ^ n.1 ≤ 2 ^ k ω} :=
    let ⟨b, hb, le⟩ := (SmallIf.le hk.pbound).prod (SmallIf.lt_two_pow hk.pbound)
    ⟨b, hb, fun ω n => le ω n.1 ⟨n.2.1, (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans n.2.2⟩⟩
  have down {k h i} (ok : h ≤ k ∧ (i + 1) * 2 ^ h ≤ 2 ^ k) (pos : h ≠ 0) {j} (le : j ≤ 2 * i + 1) :
      h - 1 ≤ k ∧ (j + 1) * 2 ^ (h - 1) ≤ 2 ^ k := by
    obtain ⟨h, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos
    exact ⟨by omega, (Nat.mul_le_mul_right _ (Nat.succ_le_succ le)).trans (le_of_eq_of_le (by grind) ok.2)⟩
  have below (j : ℕ) :
      PTime (sub (ext e fun ω => {n : ℕ × Binary ℕ // n.1 ≤ k ω ∧ (n.2.val + 1) * 2 ^ n.1 ≤ 2 ^ k ω}) fun p => ¬p.2.1.1 = 0)
        fun p => (p.1.2.1.1 - 1, Binary.mk (2 * p.1.2.1.2.val + j)) := by ptime
  have bare := of_equations (ι := fun _ => Binary ℕ) (short := short)
    (F := fun _ n => .tree (fun a b => o.node a b) (fun i => .var ⟨i⟩) n.1.1 n.1.2.val)
    (fun _ n => if leaf : n.1.1 = 0 then .var (.inl n.1.2) else o.node
      (.var (.inr ⟨(n.1.1 - 1, ⟨2 * n.1.2.val⟩), down n.2 leaf (Nat.le_succ _)⟩))
      (.var (.inr ⟨(n.1.1 - 1, ⟨2 * n.1.2.val + 1⟩), down n.2 leaf le_rfl⟩)))
    (by rintro ω ⟨⟨_ | h, i⟩, _⟩ <;> simp [Expr.tree, subst])
    (fun _ _ _ => by split; exacts [nofun, by cases o <;> exact nofun])
    (.dite (by ptime) (by ptime) (by
      refine .node (.const o) (.var (.inr ?_)) (.var (.inr ?_))
      exacts [below 0, below 1]))
  refine ((bare.pull (e' := e) (fun ω => ⟨ω, (k ω, ⟨0⟩), by simp⟩) (PTree.self.node (hk.pair (.const (Binary.mk 0))))).subst
    (f := fun ω i => f ω i.val) hf).congr fun ω => ?_
  have (h i : ℕ) : Expr.tree (fun a b => o.node a b) (f ω) h i =
      (Expr.tree (fun a b => o.node a b) (fun i => .var (Binary.mk i)) h i).subst fun i => f ω i.val := by
    induction h generalizing i <;> simp [Expr.tree, *]
  exact this ..

@[ptime] theorem sumRange {n : Ω → ℕ} {f : ∀ ω, ℕ → Expr ν (ι ω)} (hn : BTime e n)
    (hf : Uniform (ext e fun _ => Binary ℕ) fun p => f p.1 p.2.val) : Uniform e fun ω => .sumRange (n ω) (f ω) :=
  tree .add (f := fun ω i => if i < n ω then f ω i else 0) ((BTime.const 2).clog hn) (ite (.ltBinary (.val .var) hn.weaken) hf zero)

@[ptime] theorem prodRange {n : Ω → ℕ} {f : ∀ ω, ℕ → Expr ν (ι ω)} (hn : BTime e n)
    (hf : Uniform (ext e fun _ => Binary ℕ) fun p => f p.1 p.2.val) : Uniform e fun ω => .prodRange (n ω) (f ω) :=
  tree .mul (f := fun ω i => if i < n ω then f ω i else 1) ((BTime.const 2).clog hn) (ite (.ltBinary (.val .var) hn.weaken) hf one)

end Uniform

end SizeDepth
