import Shared.Cryptography.Ideal.Simulation
import WhiteBox.Leakage.Impostor
import WhiteBox.Statements.Leakage

/-!
# The attack in unlimited time (Proposition 6.2 and Theorem 6.3(a), (c))

If the access pattern is statistically uniform, then `Eve*` also wins simulated executions, and `Rec` turns her into an
attack on the key. Its only slow step is to choose one consistent input for each bit of the key, and this choice does not
involve the program.
-/

set_option synthInstance.maxSize 1000

noncomputable section
namespace WhiteBox.Generator
open Complexity Cryptography

variable {p : Params} (G : Generator p)

/-- Play Alice's part for every bit `x` of the key, with the input `v x`, the program's output `w x` and the leaked entries
`s`. -/
def imitate (P Q : Rounds p) (v w : Position p → Block p) (s : Entries p) : Key p :=
  peel fun x later => aliceBit P Q (v x) (w x) (first x.target.table s) later x.target

/-- The same, with the maps that `W` describes. -/
def imitateWith (v : Position p → Block p) (s : Entries p) (W : Str G.length) : Key p :=
  imitate (G.round W) (G.inverse W) v (fun x => G.program W (v x)) s

/-- A bound on the probability that the attack fails. -/
def slack : ℝ := p.reductionLoss * (G.error + statDist G.access (unif _))

/-- Good inputs can be chosen from the round permutations and the leakage alone. -/
theorem exists_inputs : ∃ inputs : Rounds p → Addresses p → Entries p → Position p → Block p,
    (G.leakage.pr fun ((W, c, s), k) => G.imitateWith (inputs (G.round W) c s) s W ≠ k) ≤ G.slack := by
  -- `Eve*` makes all her choices in advance, and we fix the best ones.
  let choice (q : Rounds p × Target p × Addresses p × Entries p) := consistentInput q.1 q.2.1 q.2.2.1 q.2.2.2
  let choices := Law.pi choice
  let question : G.Transcript → _ := fun (W, r, c, s, _) => (G.round W, targetOf r, c, s)
  obtain ⟨pick, best⟩ := choices.exists_le_ex fun pick => G.simulated.pr fun z =>
    G.aliceOutput (pick (question z.1.2)) z.1.2 ≠ z.2
  have mean : (choices.ex fun pick => G.simulated.pr fun z => G.aliceOutput (pick (question z.1.2)) z.1.2 ≠ z.2) =
      (unif G.Execution).ex fun x => (G.impostor (G.transcript x)).pr (· ≠ G.bobOutput x) :=
    (choices.ex_comm (unif G.Execution) _).trans ((unif G.Execution).ex_congr fun x =>
      Law.pr_pi_apply choice (question (G.transcript x)) fun v => G.aliceOutput v (G.transcript x) ≠ G.bobOutput x)
  have near := G.close_execute.abs_ex_sub_le (φ := fun x => (G.impostor (G.transcript x)).pr (· ≠ G.bobOutput x))
    (fun _ => Law.pr_nonneg ..) fun _ => Law.pr_le_one ..
  refine ⟨fun P c s x => pick (P, x.target, first (x.target.table + 1) (x.aim c), first x.target.table s),
    le_trans (le_of_eq ?_) ((G.attack_fails fun z => G.aliceOutput (pick (question z.2)) z.2).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))⟩
  · simp only [attack, recover, aliceOutput, question, targetOf_coins, imitateWith, imitate]
  · linarith [(abs_le.1 near).1, G.impostor_errs]

/-- The coins `ρ₀` of a compiler also determine the inverse permutations. -/
theorem IsCompiler.inverse {G : Generator p} (compiler : G.IsCompiler) (ρ : G.Coins) :
    G.inverse (G.pub ρ) = G.inverse (G.pub (ρ.1, 0, 0)) := funext₂ fun ℓ y => by
  obtain ⟨x, rfl⟩ := Finite.surjective_of_injective (Function.LeftInverse.injective (G.inverse_round ρ ℓ)) y
  rw [G.inverse_round, compiler.round ρ.1 ρ.2.1 ρ.2.2, G.inverse_round]

/-- For a compiler, the attack needs only `ρ₀` and `λ` values of the program. -/
theorem IsCompiler.exists_attack {G : Generator p} (compiler : G.IsCompiler) :
    ∃ A : Str G.r₀ → Addresses p → Entries p → QueryAlg (Block p) (Block p) (Key p),
      (∀ ρ₀ c s, (A ρ₀ c s).AtMost p.keyLength) ∧
      ((unif (G.Coins × Addresses p)).pr fun (ρ, c) =>
        (A ρ.1 c (entries (G.key ρ).1 c)).run (G.program (G.pub ρ)) ≠ G.key ρ) ≤ G.slack := by
  obtain ⟨inputs, good⟩ := G.exists_inputs
  choose A few run using fun (W : Str G.length) c s =>
    (HasQueries.pi fun x => HasQueries.query (R := Block p) (inputs (G.round W) c s x)).map
      (imitate (G.round W) (G.inverse W) (inputs (G.round W) c s) · s)
  refine ⟨fun ρ₀ => A (G.pub (ρ₀, 0, 0)), fun _ _ _ => (few ..).mono (by rw [card_position, mul_one]),
    le_of_eq_of_le ?_ good⟩
  refine (unif _).pr_congr fun (ρ, c) => ?_
  simp only [run, imitateWith]
  rw [compiler.inverse ρ, ← compiler.round ρ.1 ρ.2.1 ρ.2.2]

/-- An adversary can guess the leaked entries. -/
theorem guess_leakage (A : Str G.length × Addresses p × Entries p → Law (Key p)) :
    success A G.leakage / 2 ^ (p.b * p.L) ≤
      (unif (Addresses p × Entries p)).ex fun z => success (fun W => A (W, z)) G.withoutLeakage := by
  refine le_of_le_of_eq ?_ ((unif G.Coins).ex_comm (unif _) _)
  rw [success, leakage, Law.ex_map, ← Law.ex_div_const, ex_unif_pair]
  refine Law.ex_mono _ fun ρ => le_of_le_of_eq (Law.ex_mono _ fun c => ?_) (ex_unif_pair _).symm
  refine le_of_eq_of_le ?_ ((unif (Entries p)).mass_mul_le_ex (φ := fun s => (A (G.pub ρ, c, s)).pr (· = G.key ρ))
    (fun _ => Law.pr_nonneg ..) (entries (G.key ρ).1 c))
  simp [mass_unif, pow_mul, div_eq_inv_mul]

variable {p : ℕ → Params} {G : ∀ t, Generator (p t)}

theorem negligible_slack (hp : PParams enc p) (correct : IsCorrect G) (uniform : HasUniformAccess G) :
    Negligible fun t => (G t).slack := (correct.add uniform).poly_mul (polyBounded_of_pbound hp.reductionLoss.pbound)

/-- With the inputs and the entries as advice, the attack is a small circuit. -/
theorem time_imitateWith (hG : PGenerator enc G .advice) (v : ∀ t, Position (p t) → Block (p t)) (s : ∀ t, Entries (p t)) :
    Time (ext enc fun t => Str (G t).length) (fun x => (G x.1).imitateWith (v x.1) (s x.1) x.2) .advice := by
  have hv : Time enc v .advice := Time.advice (Bounded.psize (by ptime) v)
  have hs : Time enc s .advice := Time.advice (Bounded.psize (by ptime) s)
  refine Time.congr (f := fun z : Σ t, Str (G t).length =>
    peel fun x later => (G z.1).aliceOutput (v z.1 x) (z.2, x.target.coins, 0, first x.target.table (s z.1), later))
    (time_peel (by ptime) ?_) fun z => by simp only [imitateWith, imitate, aliceOutput, targetOf_coins]
  simp only [Position.target]
  relative

end WhiteBox.Generator
