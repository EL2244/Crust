import TwoWeak.Statements.Amplification
import TwoWeak.Uniform.Distinguishers

/-!
# A classical distinguisher is a quantum one

It writes each query in a register of its own, applies the oracle, and measures the answer. If the queries are adaptive, it keeps
its memory after each round in a fresh register.
-/

noncomputable section
namespace TwoWeak.IsClassicalTest
open Complexity Cryptography Equiv Programs Uniform
variable {n ℓ : ℕ → ℕ}

/-- A classical distinguisher can be run on any function whose oracle is simulated. -/
theorem accepts {α Name : Type} [Coded Name] {e : α → Tree} {E : α → Env Name} {κ : α → ℕ}
    {f : ∀ a, Block (n (κ a)) → Block (ℓ (κ a))} {p} (test : IsClassicalTest n ℓ p) (hκ : PTime e κ) (hf : Computes e E f) :
    Accepts e E fun a => p (κ a) (f a) := by
  obtain ⟨queries, verdict, asked, decided, eq⟩ := test
  have asked : PTime e fun a => queries (κ a) := asked.ptime.pull κ hκ
  have answer := QSample.value (hf.pull (e' := ext e fun a => Fin (queries (κ a)).length) Sigma.fst ptree_ext)
    (x := fun x => (queries (κ x.1))[x.2.val]) (by ptime)
  have answers := QSample.pi (ν := fun a (i : Fin (queries (κ a)).length) => .pure (f a (queries (κ a))[i.val])) answer (by ptime)
  refine ⟨_, answers.map (fun a y => verdict (κ a) (List.ofFn y)) (by ptime [decided.call]), fun a => ?_⟩
  simp [chance, Law.pi_pure, eq, Law.pr_eq]

theorem uniform_functions {p} (test : IsClassicalTest n ℓ p) (hn : PolyTime n) (hℓ : PolyTime ℓ) :
    IsEfficientTest (functions n ℓ) .uniform p :=
  have oracle := (simulates_function_iff (hn.ptime.pull Sigma.fst ptime_view) (hℓ.ptime.pull Sigma.fst ptime_view)).1
    (simulates_oracles (isUniformAccess_function hn hℓ) 0)
  (test.accepts ptime_view oracle).isEfficientTest

theorem uniform_ciphers {p} (test : IsClassicalTest n n p) (hn : PolyTime n) (sides : Sides) :
    IsEfficientTest (ciphers sides n) .uniform fun κ π => p κ π :=
  have oracle := (simulates_permutation_iff (hn.ptime.pull Sigma.fst ptime_view)).1
    (simulates_oracles (isUniformAccess_permutation sides hn) 0)
  (test.accepts ptime_view oracle.1).isEfficientTest

end TwoWeak.IsClassicalTest

namespace TwoWeak
open Complexity Cryptography Programs Uniform
variable {n ℓ : ℕ → ℕ}

/-- `p` is the verdict of a deterministic classical machine with `w` bits of memory that makes `t` adaptive queries. In each
round it chooses a query from its memory, and updates the memory with the answer. -/
def IsAdaptiveTest (n ℓ : ℕ → ℕ) (p : ∀ κ, (Block (n κ) → Block (ℓ κ)) → ℝ) : Prop :=
  ∃ (w t : ℕ → ℕ) (ask : ∀ κ, Block (w κ) → Block (n κ)) (update : ∀ κ, Block (w κ) × Block (ℓ κ) → Block (w κ))
    (accepts : ∀ κ, Block (w κ) → Bool), PolyTime w ∧ PolyTime t ∧ Efficient ask ∧ Efficient update ∧ Efficient accepts ∧
    ∀ κ f, p κ f = if accepts κ ((fun memory => update κ (memory, f (ask κ memory)))^[t κ] fun _ => false) then 1 else 0

theorem IsAdaptiveTest.accepts {α Name : Type} [Coded Name] {e : α → Tree} {E : α → Env Name} {κ : α → ℕ}
    {f : ∀ a, Block (n (κ a)) → Block (ℓ (κ a))} {p} (test : IsAdaptiveTest n ℓ p) (hκ : PTime e κ) (hf : Computes e E f) :
    Accepts e E fun a => p (κ a) (f a) := by
  obtain ⟨w, t, ask, update, verdict, hw, ht, asked, updated, decided, eq⟩ := test
  have memory : Listed e fun a => Fin (w (κ a)) := .fin (hw.call hκ)
  have inputs := hf.inputs
  have outputs := hf.outputs
  have query : Computes e E fun a => ask (κ a) := .of_ptime (by ptime [asked.call]) memory inputs
  have round : Computes e E fun a σ => update (κ a) (σ, f a (ask (κ a) σ)) :=
    (hf.comp query).map (fun a σ y => update (κ a) (σ, y)) (by ptime [updated.call]) memory
  have rounds : Computes e E fun a σ => (List.range (t (κ a))).foldr (fun _ σ => update (κ a) (σ, f a (ask (κ a) σ))) σ :=
    .foldr (round.pull Sigma.fst ptree_ext) (ht.call hκ).range memory
  have final := QSample.value rounds (x := fun _ _ => false) (by ptime)
  refine ⟨_, final.map (fun a σ => verdict (κ a) σ) (by ptime [decided.call]), fun a => ?_⟩
  simp [chance, eq, Law.pr_eq, List.foldr_const]

end TwoWeak
