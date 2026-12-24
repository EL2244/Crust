import EKEX.Processor.OnWires
import EKEX.Sessions.Correctness

/-! # A bound for machines is a bound for processors

A processor of `T` steps is unrolled into a machine with `T` accesses, whose operations all stand at fixed places. The files of this folder are:

- Banks, Banked and Selector: a session is not copied into the memory but kept in a bank, and a circuit finds out where an address lives.
- Control: a clock makes the processor wait for the next place that has a query.
- Decides and Classical: rules for writing a classical machine, and the unrolling of a classical processor.
- Plays, Stages and Quantum: the same for a quantum processor.

The unrolling leaves open how the banks are kept, and there are two ways.

- Access and OnWires: all on wires. This is simple, and is enough for the variant eKEX-402.
- Archive, ArchiveAccess, Pool and PoolCircuits: packed and read-only, at little more than one gate for each bit. eKEX needs this.

After that, two differences between the games remain. A processor may name Alice, but her key is almost always Bob's. And its game may have
more sessions than it has steps, but it never sees the later ones. -/

noncomputable section
namespace EKEX.Unrolling
open Complexity Function Matrix Shared.Quantum
variable {G : EKEX.GateSet} {P : Protocol} (I : Implementation P) {n m k T : ℕ} {ε : ℝ} {eve : Hash → (Fin n → Bool → I.Transcript × Option Key) → ℝ}

theorem len_transcript_le (admissible : I.Admissible) : len I.Transcript ≤ 2 ^ 64 := by
  have := admissible.short
  circuit

theorem sessionAdvantage_le_one (chance : ∀ H x, 0 ≤ eve H x ∧ eve H x ≤ 1) : sessionAdvantage I eve ≤ 1 := by
  have low (real) : 0 ≤ sessionGame I eve real := Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => (chance _ _).1
  have high (real) : sessionGame I eve real ≤ 1 := Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => (chance _ _).2
  exact abs_sub_le_of_nonneg_of_le (low _) (high _) (low _) (high _)

/-- There is nothing to prove without sessions, or beyond `2 ^ l` steps. -/
theorem sessionAdvantage_le_div {I : Implementation P} {l : ℕ} {eve : Hash → (Fin n → Bool → I.Transcript × Option Key) → ℝ}
    (chance : ∀ H x, 0 ≤ eve H x ∧ eve H x ≤ 1) (pos : 1 ≤ T) (level : l ≤ 132)
    (bound : 1 ≤ n → T ≤ 2 ^ l → sessionAdvantage I eve ≤ 0.995 * T / 2 ^ l + 1 / 2 ^ 186) : sessionAdvantage I eve ≤ T / 2 ^ l := by
  obtain rfl | some := n.eq_zero_or_pos
  · rw [sessionAdvantage, show sessionGame I eve true = sessionGame I eve false from
      Law.ex_congr _ fun _ => Law.ex_congr _ fun _ => Law.ex_congr _ fun _ => congrArg _ (funext (·.elim0)), sub_self, abs_zero]
    positivity
  rcases le_total (2 ^ l) T with huge | small
  · exact (sessionAdvantage_le_one I chance).trans ((one_le_div (by positivity)).2 (by exact_mod_cast huge))
  have least : (1 : ℝ) / 2 ^ 132 ≤ T / 2 ^ l :=
    div_le_div₀ T.cast_nonneg (by exact_mod_cast pos) (by positivity) (pow_le_pow_right₀ one_le_two level)
  have := bound some small
  rw [mul_div_assoc] at this
  linarith

/-- Let Eve behave as `plain` does on the first `m` sessions, up to an error of mean `ε`, whenever it makes no difference which party she
names. -/
theorem sessionAdvantage_le_add (runs : P.runs ≤ 696) (few : n ≤ 2 ^ 32) (le : m ≤ n) (chance : ∀ H x, 0 ≤ eve H x ∧ eve H x ≤ 1)
    {plain : EKEX.Strategy (Fin m → I.Transcript) m} {error : (Fin n → I.Transcript) → ℝ}
    (near : ∀ H (x : Fin n → I.Transcript) (keys : Keys n),
      |(eve H fun j _ => (x j, keys j true)) - plain H (x ∘ Fin.castLE le) (keys ∘ Fin.castLE le)| ≤ error x)
    (small : ((unif Hash).ex fun H => (unif (Fin n → Seed × Seed)).ex fun seeds => error fun j => (I.session H (seeds j)).transcript) ≤ ε) :
    sessionAdvantage I eve ≤ I.advantage plain + 1 / 2 ^ 186 + 2 * ε := by
  classical
  have close (real) : |sessionGame I eve real - I.game plain real| ≤ n * (1 / 2 ^ 219) + ε := by
    refine le_trans ?_ (add_le_add (I.pr_some_inconsistent runs n) small)
    rw [← Law.ex_add]
    refine Law.abs_ex_sub_le _ fun H => ?_
    rw [← ex_unif_comp (law_restrict (Fin.castLE_injective le)), Law.pr_eq, ← Law.ex_add]
    refine Law.abs_ex_sub_le _ fun seeds => ?_
    rw [← ex_unif_comp (law_restrict (Fin.castLE_injective le))]
    refine Law.abs_ex_sub_le_const _ fun random => (abs_sub_le ..).trans (add_le_add ?_ (near H (fun j => (I.session H (seeds j)).transcript)
      fun j test => (I.session H (seeds j)).bobKey.map fun key => if test && !real then random j else key))
    by_cases agree : ∃ j, (I.session H (seeds j)).aliceKey ≠ (I.session H (seeds j)).bobKey
    · rw [ite_eq_left agree]
      exact abs_sub_le_of_nonneg_of_le (chance _ _).1 (chance _ _).2 (chance _ _).1 (chance _ _).2
    · simp only [not_exists, not_not] at agree
      cases real <;> simp [agree]
  have few : (n : ℝ) ≤ 2 ^ 32 := by exact_mod_cast few
  have gap := abs_le.1 (le_refl (I.advantage plain))
  exact abs_le.2 ⟨by linarith [(abs_le.1 (close true)).1, (abs_le.1 (close false)).2],
    by linarith [(abs_le.1 (close true)).2, (abs_le.1 (close false)).1]⟩

theorem sessionAdvantage_le (runs : P.runs ≤ 696) (few : n ≤ 2 ^ 32) (le : m ≤ n) (chance : ∀ H x, 0 ≤ eve H x ∧ eve H x ≤ 1)
    {plain : EKEX.Strategy (Fin m → I.Transcript) m}
    (same : ∀ H (x : Fin n → I.Transcript) (keys : Keys n),
      (eve H fun j _ => (x j, keys j true)) = plain H (x ∘ Fin.castLE le) (keys ∘ Fin.castLE le)) :
    sessionAdvantage I eve ≤ I.advantage plain + 1 / 2 ^ 186 := by
  simpa only [mul_zero, add_zero] using sessionAdvantage_le_add (ε := 0) (plain := plain) (error := fun _ => 0) I runs few le chance
    (fun H x keys => by rw [same, sub_self, abs_zero]) (by simp only [Law.ex_const, le_rfl])

/-- The best coins can be wired in. -/
theorem advantage_mean_le {α : Type} (μ : Law α) {plain : α → EKEX.Strategy (Fin m → I.Transcript) m}
    (each : ∀ a ∈ μ.support, I.advantage (plain a) ≤ ε) :
    (I.advantage fun H x keys => μ.ex (plain · H x keys)) ≤ ε := by
  have mean (real) : I.game (fun H x keys => μ.ex (plain · H x keys)) real = μ.ex fun a => I.game (plain a) real := by
    simp only [Implementation.game, Law.ex_comm (unif _) μ]
  rw [Implementation.advantage, mean, mean, ← Law.ex_sub]
  exact (μ.abs_ex_le _).trans (Law.ex_le_const_support _ each)

theorem delivers {In : Type} [Bits In] (E : Processor k In) (x : Fin n → In) :
    Delivers T (fun j : Fin (min T n) => E.format (x (j.castLE (min_le_right _ _)))) (E.deliveries fun j _ => x j) :=
  fun _ early _ => dite_congr (by simp [early]) (fun _ => rfl) fun _ => rfl

theorem quantum_chance {In : Type} [Bits In] (E : QuantumProcessor G k In) (addressing : Addressing) (H : Hash) (x : Fin n → Bool → In) :
    0 ≤ E.strategy addressing T n H x ∧ E.strategy addressing T n H x ≤ 1 :=
  (run_mem E addressing H _ T 0 _).imp_right (·.trans_eq (isState_ket _).normSq_eq)

theorem classical_chance {In : Type} [Bits In] (E : ClassicalProcessor k In) (H : Hash) (x : Fin n → Bool → In) :
    0 ≤ E.strategy T n H x ∧ E.strategy T n H x ≤ 1 := by
  suffices ∀ asked state, 0 ≤ E.run H (E.deliveries x) T asked state ∧ E.run H (E.deliveries x) T asked state ≤ 1 from this _ _
  induction T using Nat.strong_induction_on with | _ T ih => ?_
  intro asked state
  rcases T with _ | t <;> rw [ClassicalProcessor.run]
  · split_ifs <;> simp
  · have later (z) := ih (E.timeLeft t z) (Nat.lt_succ_of_le Processor.timeLeft_le)
    exact ⟨Law.ex_nonneg _ _ fun _ => (later _ _ _).1, Law.ex_le_const _ fun _ => (later _ _ _).2⟩

end EKEX.Unrolling
