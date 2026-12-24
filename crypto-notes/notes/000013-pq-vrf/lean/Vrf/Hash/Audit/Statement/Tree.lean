import Vrf.Hash.ChainTree.Statement
/-! # The narrow tree, and target collision resistance

A tweakable hash takes a public parameter (the salt), a tweak (the address) and an input. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Quantum Vrf.Core
variable {Q Par T In N X Y : Type} {R : Q → Type}

/-! ## SM-TCR (ePrint 2019/1086, Definition 2) -/
/-- `target` is the oracle Th(P, ·, ·) of the first stage, and `reveal` hands over P and starts the second. -/
inductive Move (T In : Type) | target (t : T) (x : In) | reveal
abbrev Move.Reply (Par N : Type) : Move T In → Type | .target .. => Option N | .reveal => Par
abbrev Finder (R : Q → Type) (Par T In N : Type) := Unit → Prog (Q ⊕ Move T In) (Two R (Move.Reply Par N)) (T × In)
/-- The state holds P, the targets and the stage. The tweaks of targets must differ, so a tweak names its target. -/
def challenge [Fintype Par] [Nonempty Par] (Th : Par → T → In → Prog Q R N) :
    Code Unit (Two R (Move.Reply (T := T) (In := In) Par N)) (T × In) Unit R Prop where
  σ := Par × List (T × In) × Bool
  first _ := (fun P => ((), P, [], false)) <$> sample (unif Par)
  host
    | .inl x, s => (·, s) <$> call x
    | .inr (.target t x), s => if s.2.2 then pure (none, s) else (fun y => (some y, s.1, (t, x) :: s.2.1, false)) <$> Th s.1 t x
    | .inr .reveal, s => pure (s.1, s.1, s.2.1, true)
  last a s := (s.2.1.lookup a.1).elim (pure False) fun x => do
    pure ((s.2.1.map Prod.fst).Nodup ∧ a.2 ≠ x ∧ (← Th s.1 a.1 a.2) = (← Th s.1 a.1 x))
def smtcr [Fintype Par] [Nonempty Par] (E : Env Q R) (Th : Par → T → In → Prog Q R N) (B : Finder R Par T In N) : ℝ :=
  E.Pr ((challenge Th).run B ())
/-- The number of targets. -/
def Targets (B : Finder R Par T In N) (p : ℕ) : Prop := Law.Calls (· matches .inr (.target ..)) (B ()) p
/-- **SM-TCR for a random oracle,** read at e and cut by π, where a parameter or a value is guessed with chance μ. The count
of targets does not enter. One call checks the output. -/
def RandomOracle : Prop := ∀ (X Y Par T In N : Type) [Fintype Y] [Nonempty Y] [Fintype Par] [Nonempty Par] [Fintype T] [Fintype In]
  (e : Par × T × In ↪ X) (π : Y → N) (μ : ℝ), Spread (unif Par) μ → Spread ((unif Y).map π) μ →
  let win := smtcr (R := fun _ => Y) (.random fun _ => unif Y) fun P t x => π <$> call (e (P, t, x))
  (∀ B (q : ℕ), Law.Calls Sum.isLeft (B ()) q → win B ≤ (q + 1) * μ) ∧
  ∀ (B : Attacker ..) (q d c : ℕ), B.Caps Sum.isLeft 1 q d c → win B.shadow ≤ work q d (c + 1) * μ

/-! ## The tree under one salt -/
abbrev Addr := Fin (2 ^ 32)
/-- The root has address 1, and node a has the children 2a and 2a + 1. -/
def addr (h l i : ℕ) : Addr := ix (2 ^ (h - l) + i)
variable {M : Type → Type _} [Monad M] (Th : Addr → In → M N) (join : N × N ↪ In) (h : ℕ)
def par (l i : ℕ) (a b : N) : M N := Th (addr h (l + 1) i) (join (a, b))
def leaf (v : Fin (2 ^ h) → In) (c : ℕ) : M N := Th (addr h 0 c) (v (Fin.ofNat _ c))
def root (v : Fin (2 ^ h) → In) : M N := node (par Th join h) (leaf Th h v) h 0
def path (v : Fin (2 ^ h) → In) (c : ℕ) : M (List N) := siblings (par Th join h) (leaf Th h v) h c
/-- The root that an input and a path imply. -/
def implied (c : ℕ) (x : In) (p : List N) : M N := do climb (par Th join h) 0 c (← Th (addr h 0 c) x) p
/-- The path has h nodes and leads to the root r. -/
def accepts [DecidableEq N] (r : N) (c : ℕ) (π : In × List N) : M Bool :=
  if π.2.length = h then do pure (decide ((← implied Th join h c π.1 π.2) = r)) else pure false
end Vrf.Hash.Audit
