import Foundations.Extra.Bounded
import Foundations.Math.Sizes

/-! First-order terms acting on binary trees, with steps counted, and the notion of polynomial time relative
to a code of the parameters. -/

noncomputable section

namespace Pke.Unif

universe u v

/-- The values of the calculus are binary trees. -/
inductive Tree : Type
  | nil
  | node (l r : Tree)
deriving DecidableEq

namespace Tree
/-- The number of vertices of a tree. -/
def size : Tree → ℕ
  | nil => 1
  | node l r => l.size + r.size + 1
/-- The left subtree of a tree. -/
def fst : Tree → Tree
  | nil => nil
  | node l _ => l
/-- The right subtree of a tree. -/
def snd : Tree → Tree
  | nil => nil
  | node _ r => r
/-- The tree that carries the members of a list along its right spine. -/
def ofList : List Tree → Tree
  | [] => nil
  | a :: l => node a (ofList l)
/-- The tree that codes a truth value. -/
def ofBool (b : Bool) : Tree := if b then node nil nil else nil
/-- The tree that codes a bit string. -/
def ofBits (l : List Bool) : Tree := ofList (l.map ofBool)

theorem size_pos (x : Tree) : 0 < x.size := by cases x <;> simp [size]
end Tree

/-- Terms are built from projections, pairing, composition, a branch that tests for the empty tree,
and a while loop. -/
inductive Term : Type
  | id | nil | fst | snd
  | pair (f g : Term)
  | comp (f g : Term)
  | ite (c f g : Term)
  | loop (c f : Term)

/-- Evaluation together with the number of steps; the cost of pairing includes copying its argument. -/
inductive Eval : Term → Tree → Tree → ℕ → Prop
  | id {x} : Eval .id x x 1
  | nil {x} : Eval .nil x .nil 1
  | fst {x} : Eval .fst x x.fst 1
  | snd {x} : Eval .snd x x.snd 1
  | pair {f g x y z m n} : Eval f x y m → Eval g x z n → Eval (.pair f g) x (.node y z) (m + n + 1 + x.size)
  | comp {f g x y z m n} : Eval g x y m → Eval f y z n → Eval (.comp f g) x z (m + n + 1)
  | yes {c f g x b z m n} : Eval c x b m → b ≠ .nil → Eval f x z n → Eval (.ite c f g) x z (m + n + 1)
  | no {c f g x z m n} : Eval c x .nil m → Eval g x z n → Eval (.ite c f g) x z (m + n + 1)
  | done {c f x m} : Eval c x .nil m → Eval (.loop c f) x x (m + 1)
  | again {c f x b y z m n k} : Eval c x b m → b ≠ .nil → Eval f x y n → Eval (.loop c f) y z k →
      Eval (.loop c f) x z (m + n + k + 1)

theorem Tree.size_fst_le (x : Tree) : x.fst.size ≤ x.size := by cases x <;> simp [Tree.fst, Tree.size]; omega
theorem Tree.size_snd_le (x : Tree) : x.snd.size ≤ x.size := by cases x <;> simp [Tree.snd, Tree.size]; omega

theorem Tree.exists_size_le {X : Type} [Finite X] (g : X → Tree) : ∃ D, ∀ x, (g x).size ≤ D :=
  let ⟨D, hD⟩ := (Set.finite_range fun x => (g x).size).bddAbove
  ⟨D, fun x => hD ⟨x, rfl⟩⟩

theorem Eval.size_le {t x y m} (h : Eval t x y m) : y.size ≤ x.size + m := by
  induction h with
  | @fst x => have := x.size_fst_le; omega
  | @snd x => have := x.size_snd_le; omega
  | nil => simp [Tree.size]
  | pair => simp only [Tree.size]; omega
  | _ => omega

/-- Evaluation is deterministic: the term and its argument determine the result. -/
theorem Eval.unique {t x y m} (h : Eval t x y m) : ∀ {y' m'}, Eval t x y' m' → y = y' := by
  induction h with
  | id | nil | fst | snd => intro _ _ h; cases h; rfl
  | pair _ _ a b => intro _ _ h; cases h with | pair h h' => rw [a h, b h']
  | comp _ _ a b => intro _ _ h; cases h with | comp h h' => exact b (a h ▸ h')
  | yes _ ne _ a b => intro _ _ h; cases h with
    | yes _ _ h' => exact b h'
    | no h _ => exact absurd (a h) ne
  | no _ _ a b => intro _ _ h; cases h with
    | yes h ne _ => exact absurd (a h).symm ne
    | no _ h' => exact b h'
  | done _ a => intro _ _ h; cases h with
    | done => rfl
    | again h ne => exact absurd (a h).symm ne
  | again _ ne _ _ a b c => intro _ _ h; cases h with
    | done h => exact absurd (a h) ne
    | again _ _ h h' => exact c (b h ▸ h')

variable {α : Type u} {α' : Type v} {e f g : α → Tree} {e' : α' → Tree} {m n : α → ℕ}

/-- The number `n a` is bounded by a polynomial in the size of the code `e a` of the parameters. -/
def PBound (e : α → Tree) (n : α → ℕ) : Prop := ∃ c, ∀ a, n a ≤ ((e a).size + 1) ^ c

theorem Tree.two_le_size_succ (x : Tree) : 2 ≤ x.size + 1 := Nat.succ_le_succ x.size_pos

theorem PBound.const (k : ℕ) : PBound e fun _ => k :=
  ⟨k, fun a => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (e a).two_le_size_succ k)⟩
theorem PBound.size : PBound e fun a => (e a).size := ⟨1, fun _ => by simp⟩
theorem PBound.of_le (h : PBound e n) (le : ∀ a, m a ≤ n a) : PBound e m :=
  let ⟨c, hc⟩ := h
  ⟨c, fun a => (le a).trans (hc a)⟩
theorem PBound.mul (hm : PBound e m) (hn : PBound e n) : PBound e fun a => m a * n a :=
  let ⟨c, hc⟩ := hm
  let ⟨d, hd⟩ := hn
  ⟨c + d, fun a => mul_le_pow_add (hc a) (hd a)⟩
theorem PBound.add (hm : PBound e m) (hn : PBound e n) : PBound e fun a => m a + n a :=
  let ⟨c, hc⟩ := hm
  let ⟨d, hd⟩ := hn
  ⟨c + d + 1, fun a => add_le_pow_succ (e a).two_le_size_succ
    ((hc a).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (c.le_add_right d))) (hd a) (d.le_add_left c)⟩
theorem PBound.pow (hm : PBound e m) (k : ℕ) : PBound e fun a => m a ^ k :=
  let ⟨c, hc⟩ := hm
  ⟨c * k, fun a => pow_le_pow_mul (hc a) k⟩
/-- A polynomial bound pulls back along a map of parameters that keeps the sizes of the codes polynomially
bounded. -/
theorem PBound.pull_of_size (h : PBound e n) (φ : α' → α) (hφ : PBound e' fun a => (e (φ a)).size) :
    PBound e' fun a => n (φ a) :=
  let ⟨c, hc⟩ := h
  ((hφ.add (.const 1)).pow c).of_le fun a => hc (φ a)
theorem PBound.two_pow_of_le (h : PBound e fun a => 2 ^ n a) (le : ∀ a, m a ≤ n a) : PBound e fun a => 2 ^ m a :=
  h.of_le fun a => Nat.pow_le_pow_right two_pos (le a)
theorem PBound.two_pow_of_le_mul (h : PBound e fun a => 2 ^ n a) (c : ℕ) (le : ∀ a, m a ≤ c * n a) :
    PBound e fun a => 2 ^ m a :=
  (h.pow c).of_le fun a => (Nat.pow_le_pow_right two_pos (le a)).trans_eq (pow_mul' ..)
/-- If `m a` is at most a constant times the logarithm of a polynomially bounded number, then `2 ^ m a` is
polynomially bounded. -/
theorem PBound.two_pow_of_le_log (hn : PBound e n) (c : ℕ) (le : ∀ a, m a ≤ c * (n a).log2) :
    PBound e fun a => 2 ^ m a :=
  ((hn.pow c).add (.const c)).of_le fun a =>
    (Nat.pow_le_pow_right two_pos (le a)).trans (Nat.log2_eq_log_two ▸ two_pow_mul_log_le c (n a))

/-- There is a single term that on input `e a` outputs `g a` within polynomially many steps. -/
def PTree (e g : α → Tree) : Prop := ∃ (t : Term) (s : α → ℕ), PBound e s ∧ ∀ a, Eval t (e a) (g a) (s a)

/-- An upper bound on the number of steps suffices. -/
theorem PTree.of_le (t : Term) (hn : PBound e n) (h : ∀ a, ∃ s ≤ n a, Eval t (e a) (g a) s) : PTree e g := by
  choose s le ev using h
  exact ⟨t, s, hn.of_le le, ev⟩

theorem PTree.size (h : PTree e g) : PBound e fun a => (g a).size :=
  let ⟨_, _, hs, ev⟩ := h
  (PBound.size.add hs).of_le fun a => (ev a).size_le
theorem PBound.pull (h : PBound e n) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PBound e' fun a => n (φ a) :=
  h.pull_of_size φ hφ.size
theorem PTree.congr (h : PTree e g) (eq : ∀ a, f a = g a) : PTree e f := (funext eq : f = g) ▸ h
theorem PTree.self : PTree e e := ⟨.id, _, .const 1, fun _ => .id⟩
theorem PTree.fst (h : PTree e g) : PTree e fun a => (g a).fst :=
  let ⟨t, _, hs, ev⟩ := h
  ⟨.comp .fst t, _, (hs.add (.const 1)).add (.const 1), fun a => .comp (ev a) .fst⟩
theorem PTree.snd (h : PTree e g) : PTree e fun a => (g a).snd :=
  let ⟨t, _, hs, ev⟩ := h
  ⟨.comp .snd t, _, (hs.add (.const 1)).add (.const 1), fun a => .comp (ev a) .snd⟩
theorem PTree.node (hf : PTree e f) (hg : PTree e g) : PTree e fun a => .node (f a) (g a) :=
  let ⟨t, _, hs, ev⟩ := hf
  let ⟨t', _, hs', ev'⟩ := hg
  ⟨.pair t t', _, ((hs.add hs').add (.const 1)).add .size, fun a => .pair (ev a) (ev' a)⟩
theorem PTree.const (x : Tree) : PTree e fun _ => x := by
  induction x with
  | nil => exact ⟨.nil, _, .const 1, fun _ => .nil⟩
  | node _ _ hl hr => exact hl.node hr
/-- Composition: a computation for one family is run on codes produced by another computation. -/
theorem PTree.pull (h : PTree e g) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PTree e' fun a => g (φ a) :=
  let ⟨t, _, hs, ev⟩ := h
  let ⟨t', _, hs', ev'⟩ := hφ
  ⟨.comp t t', _, (hs'.add (hs.pull φ hφ)).add (.const 1), fun a => .comp (ev' a) (ev (φ a))⟩
/-- Branching, where each branch needs to be computable only on the parameters at which it is taken. -/
theorem PTree.dite {c : α → Tree} (hc : PTree e c)
    (hf : PTree (fun a : {a // c a ≠ .nil} => e a.1) fun a => g a.1)
    (hg : PTree (fun a : {a // c a = .nil} => e a.1) fun a => g a.1) : PTree e g := by
  obtain ⟨tc, sc, hsc, evc⟩ := hc
  obtain ⟨tf, sf, ⟨k, hk⟩, evf⟩ := hf
  obtain ⟨tg, sg, ⟨l, hl⟩, evg⟩ := hg
  have one : PBound e fun a => (e a).size + 1 := PBound.size.add (.const 1)
  refine .of_le (.ite tc tf tg) (((hsc.add (one.pow k)).add (one.pow l)).add (.const 1)) fun a => ?_
  by_cases h : c a = .nil
  · exact ⟨_, by have := hl ⟨a, h⟩; dsimp only at this; omega, .no (h ▸ evc a) (evg ⟨a, h⟩)⟩
  · exact ⟨_, by have := hk ⟨a, h⟩; dsimp only at this; omega, .yes (evc a) h (evf ⟨a, h⟩)⟩
/-- The while loop, run along a trajectory of `n a` steps whose states have bounded size. -/
theorem PTree.loop {σ : α → ℕ → Tree} {c : α → ℕ → Tree} {b : α → ℕ} (start : PTree e fun a => σ a 0)
    (hn : PBound e n) (hb : PBound e b) (small : ∀ a, ∀ i ≤ n a, (σ a i).size ≤ b a)
    (test : PTree (fun p : {p : α × ℕ // p.2 ≤ n p.1} => σ p.1.1 p.1.2) fun p => c p.1.1 p.1.2)
    (go : ∀ a, ∀ i < n a, c a i ≠ .nil) (stop : ∀ a, c a (n a) = .nil)
    (step : PTree (fun p : {p : α × ℕ // p.2 < n p.1} => σ p.1.1 p.1.2) fun p => σ p.1.1 (p.1.2 + 1)) :
    PTree e fun a => σ a (n a) := by
  obtain ⟨t₀, s₀, hs₀, ev₀⟩ := start
  obtain ⟨tc, sc, ⟨k, hk⟩, evc⟩ := test
  obtain ⟨tf, sf, ⟨l, hl⟩, evf⟩ := step
  have one : PBound e fun a => b a + 1 := hb.add (.const 1)
  have round : PBound e fun a => (b a + 1) ^ k + (b a + 1) ^ l + 1 := ((one.pow k).add (one.pow l)).add (.const 1)
  have rest : ∀ a j i, i + j = n a →
      ∃ s ≤ (j + 1) * ((b a + 1) ^ k + (b a + 1) ^ l + 1), Eval (.loop tc tf) (σ a i) (σ a (n a)) s := by
    intro a j
    have test_le : ∀ i (h : i ≤ n a), sc ⟨(a, i), h⟩ ≤ (b a + 1) ^ k := fun i h =>
      (hk _).trans (Nat.pow_le_pow_left (Nat.succ_le_succ (small a i h)) k)
    induction j with
    | zero =>
      rintro i (rfl : i = n a)
      have ev : Eval tc (σ a (n a)) (c a (n a)) _ := evc ⟨(a, n a), le_rfl⟩
      refine ⟨_, ?_, .done (stop a ▸ ev)⟩
      have := test_le _ le_rfl
      omega
    | succ j ih =>
      intro i hi
      have lt : i < n a := by omega
      obtain ⟨s, hs, ev⟩ := ih (i + 1) (by omega)
      have step_le : sf ⟨(a, i), lt⟩ ≤ (b a + 1) ^ l :=
        (hl _).trans (Nat.pow_le_pow_left (Nat.succ_le_succ (small a i lt.le)) l)
      refine ⟨_, ?_, .again (evc ⟨(a, i), lt.le⟩) (go a i lt) (evf ⟨(a, i), lt⟩) ev⟩
      have := test_le i lt.le
      rw [Nat.succ_mul (j + 1)]
      omega
  refine .of_le (.comp (.loop tc tf) t₀) ((hs₀.add ((hn.add (.const 1)).mul round)).add (.const 1)) fun a => ?_
  obtain ⟨s, hs, ev⟩ := rest a (n a) 0 (by omega)
  exact ⟨_, by omega, .comp (ev₀ a) ev⟩

/-- Branching on a tree, with the empty tree read as false. -/
def Tree.cond : Tree → Tree → Tree → Tree
  | .nil, _, y => y
  | .node .., x, _ => x

theorem PTree.cond {c : α → Tree} (hc : PTree e c) (hf : PTree e f) (hg : PTree e g) :
    PTree e fun a => (c a).cond (f a) (g a) := by
  refine hc.dite ((hf.pull Subtype.val .self).congr fun a => ?_) ((hg.pull Subtype.val .self).congr fun a => ?_)
  · obtain ⟨a, h⟩ := a
    cases hc : c a <;> simp_all [Tree.cond]
  · rw [a.2]; rfl

/-- The while loop, given an invariant `val` and a potential that bounds the size of the states and decreases
in each round. -/
theorem PTree.while {S : Type v} {code live val : S → Tree} {next : S → S} {Φ : S → ℕ} {x : α → S}
    (start : PTree e fun a => code (x a)) (bound : PBound e fun a => Φ (x a)) (small : ∀ s, (code s).size ≤ Φ s)
    (test : PTree code live) (step : PTree (fun s : {s // live s ≠ .nil} => code s.1) fun s => code (next s.1))
    (fall : ∀ s, live s ≠ .nil → Φ (next s) < Φ s ∧ val (next s) = val s)
    (last : PTree (fun s : {s // live s = .nil} => code s.1) fun s => val s.1) : PTree e fun a => val (x a) := by
  have ends : ∀ s, ∃ n, live (next^[n] s) = .nil ∧
      ∀ i ≤ n, (i < n → live (next^[i] s) ≠ .nil) ∧ Φ (next^[i] s) + i ≤ Φ s ∧ val (next^[i] s) = val s := by
    intro s
    induction h : Φ s using Nat.strong_induction_on generalizing s with
    | _ k ih =>
      subst h
      by_cases hs : live s = .nil
      · exact ⟨0, hs, fun i hi => by simp [Nat.le_zero.1 hi]⟩
      · obtain ⟨lt, same⟩ := fall s hs
        obtain ⟨n, stop, go⟩ := ih _ lt (next s) rfl
        refine ⟨n + 1, stop, fun i hi => ?_⟩
        cases i with
        | zero => exact ⟨fun _ => hs, le_rfl, rfl⟩
        | succ i =>
          obtain ⟨h₁, h₂, h₃⟩ := go i (by omega)
          rw [Function.iterate_succ_apply]
          exact ⟨fun h => h₁ (by omega), by omega, h₃.trans same⟩
  choose n stop go using ends
  have run : PTree e fun a => code (next^[n (x a)] (x a)) :=
    PTree.loop (σ := fun a i => code (next^[i] (x a))) (c := fun a i => live (next^[i] (x a))) start
      (bound.of_le fun a => by have := (go (x a) _ le_rfl).2.1; omega) bound
      (fun a i hi => (small _).trans (by have := (go _ i hi).2.1; omega))
      (test.pull _ .self) (fun a i hi => (go _ i hi.le).1 hi) (fun a => stop _)
      ((step.pull (fun p : {p : α × ℕ // p.2 < n (x p.1)} => ⟨_, (go _ _ p.2.le).1 p.2⟩) .self).congr fun p => by
        rw [Function.iterate_succ_apply'])
  exact (last.pull (fun a => ⟨_, stop (x a)⟩) run).congr fun a => ((go _ _ le_rfl).2.2).symm

theorem Tree.size_ofList_append (l l' : List Tree) :
    (ofList (l ++ l')).size + 1 = (ofList l).size + (ofList l').size := by
  induction l with
  | nil => simp [ofList, size, Nat.add_comm]
  | cons a l ih => simp only [List.cons_append, ofList, size]; omega

theorem Tree.length_lt_size_ofList (l : List Tree) : l.length < (ofList l).size := by
  induction l with
  | nil => simp [ofList, size]
  | cons a l ih => simp only [List.length_cons, ofList, size]; omega

/-- The reversal of a first list followed by a second list is computed. -/
theorem PTree.reverseAppend {l l' : α → List Tree} (h : PTree e fun a => .ofList (l a))
    (h' : PTree e fun a => .ofList (l' a)) : PTree e fun a => .ofList ((l a).reverse ++ l' a) := by
  let code (s : List Tree × List Tree) : Tree := .node (.ofList s.1) (.ofList s.2)
  have rest : PTree code fun s => .ofList s.1 := PTree.self.fst
  have acc : PTree code fun s => .ofList s.2 := PTree.self.snd
  refine PTree.while (code := code) (live := fun s => .ofList s.1) (val := fun s => .ofList (s.1.reverse ++ s.2))
    (next := fun s => (s.1.tail, s.1.headD .nil :: s.2)) (Φ := fun s => (code s).size + s.1.length)
    (x := fun a => (l a, l' a)) (h.node h') (((h.node h').size.add h.size).of_le fun a => ?_)
    (fun _ => Nat.le_add_right ..) rest (((rest.snd.node (rest.fst.node acc)).pull Subtype.val .self).congr ?_) ?_
    ((acc.pull Subtype.val .self).congr ?_)
  · exact Nat.add_le_add_left (Tree.length_lt_size_ofList _).le _
  · rintro ⟨⟨_ | _, _⟩, _⟩ <;> rfl
  · rintro ⟨_ | ⟨a, u⟩, v⟩ h
    · exact absurd rfl h
    · exact ⟨by simp [code, Tree.ofList, Tree.size]; omega, by simp⟩
  · rintro ⟨⟨_ | _, _⟩, h⟩
    exacts [rfl, nomatch h]

theorem PTree.reverse {l : α → List Tree} (h : PTree e fun a => .ofList (l a)) :
    PTree e fun a => .ofList (l a).reverse :=
  (h.reverseAppend (l' := fun _ => []) (.const .nil)).congr fun _ => by simp

end Pke.Unif
