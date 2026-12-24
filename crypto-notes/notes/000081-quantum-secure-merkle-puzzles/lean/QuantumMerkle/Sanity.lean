import QuantumMerkle.Statements
import QuantumMerkle.DecisionTrees
import QuantumMerkle.Quantum.Guessing
import Shared.Probability.Basic
import Shared.Probability.Birthday
import Shared.Probability.Part
import Shared.Quantum.Algorithms.Classical
import Shared.Quantum.Algorithms.Grover
import Shared.Complexity.WordRAM.Basic
import Shared.Complexity.WordRAM.Fast.Step

/-! # Tests of the definitions

Nothing depends on these. They show that the eavesdropper can use her oracle, also in superposition, that security alone is easy
without agreement, and that a party's programs learn about the oracle only through the queries that they pay for. -/

noncomputable section
namespace QuantumMerkle
open Cryptography Shared.Quantum
variable {a b : ℕ}

/-! ## An insecure protocol is insecure -/

/-- Bob sends a random point in the clear, and the key is its hash. -/
def inTheClear (a b : ℕ) : Protocol (Str a) b Unit Unit (Str a) := fun H =>
  { gen := .pure ((), ()), encaps := fun _ => law fun x => (x, H x), decaps := fun _ x => some (H x) }

/-- One query gives Eve the largest advantage that is possible with keys of `b` bits. -/
theorem inTheClear_insecure {ε : ℝ} (secure : (inTheClear a b).Secure 1 ε) : 1 - 1 / 2 ^ b ≤ ε := by
  choose Eve queries accepts using fun (m : Unit × Str a) (challenge : Str b) =>
    (HasQueryAlgorithm.read (fun H : Str a → Str b => H) m.2).map fun y => decide (challenge = y)
  have acceptance (m challenge H) : (Eve m challenge).acceptance (standardOracle H) = if challenge = H m.2 then 1 else 0 := by
    simp [QueryAlgorithm.acceptance, accepts, Law.pr_pure]
  refine le_trans (le_of_eq_of_le ?_ (le_abs_self _)) (secure Eve queries)
  simp only [inTheClear, KEM.session, law, Law.ex_bind, Law.ex_map, Law.ex_pure, acceptance, ← Law.pr_eq, pr_unif_eq]
  simp

/-! ## Grover's algorithm is among the eavesdroppers -/

section
variable (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]

/-- Merkle's puzzle. Bob picks a point, sends one hash of it and keeps another as the key. Alice looks the first hash up. -/
def merklePuzzle (b : ℕ) : Protocol (X ⊕ X) b Unit Unit (Str b) := fun H =>
  { gen := .pure ((), ()), encaps := fun _ => law fun x => (H (.inl x), H (.inr x)),
    decaps := fun _ tag => some (H (.inr (Function.invFun (fun x => H (.inl x)) tag))) }

/-- A puzzle on `m²` points is broken with `2 m + 1` queries. -/
theorem merklePuzzle_insecure {m : ℕ} (few : Fintype.card X ≤ m ^ 2) {ε : ℝ}
    (secure : (merklePuzzle X b).Secure (2 * m + 1) ε) : 1 / 4 - (Fintype.card X ^ 2 + 1) / 2 ^ b ≤ ε := by
  have card : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have unitary (H : X ⊕ X → Str b) := isUnitary_standardOracle H
  obtain ⟨A, queriesA, finds⟩ := grover_search_unknown X (m := m) <| Nat.pos_of_ne_zero fun zero => by
    have := Fintype.card_pos (α := X)
    simp_all
  choose B queriesB marks using fun tag : Str b => A.exists_substitute
    (QueryImplements.phaseOracle_of_value (fun H : X ⊕ X → Str b => H) Sum.inl fun _ y => decide (y = tag))
  choose Eve queries outputs using fun messages : Unit × Str b =>
    ((B messages.2).hasQueryAlgorithm unitary).bind unitary fun x => HasQueryAlgorithm.read (fun H => H) (.inr x)
  have loses := secure.ex_prob_key_le Eve fun messages => (queries messages).trans (by rw [queriesB]; omega)
  have wins (H : X ⊕ X → Str b) (injective : Function.Injective fun x => H (.inl x)) (x : X) :
      1 / 4 ≤ (Eve ((), H (.inl x))).prob (standardOracle H) (· = H (.inr x)) := by
    have marked (x' : X) : decide (H (.inl x') = H (.inl x)) = true ↔ x' = x := decide_eq_true_iff.trans injective.eq_iff
    refine (finds (fun x' => decide (H (.inl x') = H (.inl x))) ?_).trans ?_
    · simp only [marked, pr_unif_eq]
      rw [mul_one_div, one_le_div card]
      exact_mod_cast few
    · rw [← marks, outputs, ← (B _).pr_law (unitary H)]
      exact Law.pr_mono _ (E' := fun x' => H (.inr x') = H (.inr x)) fun x' found => by rw [(marked x').1 found]
  have collide : ((unif (X ⊕ X → Str b)).pr fun H => ¬Function.Injective fun x => H (.inl x)) ≤
      Fintype.card X ^ 2 / 2 ^ b := by
    rw [pr_unif_comp (law_restrict Sum.inl_injective) fun G : X → Str b => ¬G.Injective]
    simpa using pr_not_injective (ι := X) (α := Str b)
  have missed := (unif (X ⊕ X → Str b)).ex_le_add_pr (c := 0) le_rfl
    (φ := fun H => 1 / 4 - (unif X).ex fun x => (Eve ((), H (.inl x))).prob (standardOracle H) (· = H (.inr x)))
    (fun H => by linarith [(unif X).ex_nonneg _ fun x => (Eve ((), H (.inl x))).prob_nonneg (standardOracle H) (· = H (.inr x))])
    fun H injective => sub_nonpos.2 ((unif X).const_le_ex (wins H (not_not.1 injective)))
  rw [Law.ex_sub, Law.ex_const] at missed
  simp only [merklePuzzle, KEM.session, law, Law.ex_bind, Law.ex_map, Law.ex_pure] at loses
  rw [add_div]
  linarith

end

/-! ## Security is easy without agreement -/

/-- Bob outputs a fresh string, and Alice outputs zeros. -/
def noAgreement (a b : ℕ) : Protocol (Str a) b Unit Unit Unit := fun _ =>
  { gen := .pure ((), ()), encaps := fun _ => law fun key => ((), key), decaps := fun _ _ => some 0 }

theorem noAgreement_secure (T : ℕ) : (noAgreement a b).Secure T 0 := fun Eve _ => by
  simp [Protocol.advantage, noAgreement, KEM.session, Law.ex_sub]

theorem noAgreement_error : (noAgreement a b).error = 1 - 1 / 2 ^ b := by
  have : ((unif (Str b)).pr fun key => ¬key = 0) = 1 - 1 / 2 ^ b := by rw [Law.pr_not, pr_unif_eq]; simp
  simpa [Protocol.error, noAgreement, KEM.error, eq_comm] using this

/-! ## Programs do not cheat -/

variable {H : Str a → Str b} {stages : List Complexity.WordRAM.Machine} {x y y' : List ℕ} {q t q' t' : ℕ}

/-- The input is no longer than the time, so a long string of coins cannot buy long words. -/
theorem Computes.length_input_le (run : Computes H stages x y q t) : x.length ≤ t := by cases run <;> omega

/-- The time covers the input, the output, and every bit of the queries and their answers. -/
theorem Computes.pays_for_bits (run : Computes H stages x y q t) :
    ∃ asked ≤ q, Computes H stages x y asked t ∧ x.length + asked * (a + b) + y.length ≤ t := by
  have printed {M : Complexity.WordRAM.Machine} {x y steps} (outputs : M.Outputs x y steps) : y.length ≤ steps :=
    outputs.2 ▸ M.program.length_output_le ..
  have length {c : ℕ} (l : List (Str c)) : (l.flatMap bits).length = l.length * c := by simp [List.length_flatMap, bits]
  induction run with
  | last outputs time => exact ⟨0, Nat.zero_le _, .last outputs time, by have := printed outputs; omega⟩
  | batch queries outputs _ count time ih =>
    obtain ⟨asked, few, rest, paid⟩ := ih
    refine ⟨queries.length + asked, by omega, .batch queries outputs rest le_rfl time, ?_⟩
    have := printed outputs
    rw [length] at this
    rw [List.length_append, length, List.length_map] at paid
    rw [add_mul, mul_add queries.length]
    omega

/-- A run with `q` queries depends on at most `q` values of the oracle. -/
theorem Computes.depends_on_few (run : Computes H stages x y q t) :
    ∃ asked : List (Str a), asked.length ≤ q ∧ ∀ H', (∀ p ∈ asked, H' p = H p) → Computes H' stages x y q t := by
  induction run with
  | last outputs time => exact ⟨[], Nat.zero_le _, fun _ _ => .last outputs time⟩
  | batch queries outputs _ count time ih =>
    obtain ⟨asked, few, rest⟩ := ih
    refine ⟨queries ++ asked, by rw [List.length_append]; omega, fun H' agree => .batch queries outputs ?_ count time⟩
    rw [List.map_congr_left fun p mem => agree p (List.mem_append_left _ mem)]
    exact rest H' fun p mem => agree p (List.mem_append_right _ mem)

/-- The output is determined by the programs, the input and the oracle. -/
theorem Computes.output_unique (pos : 0 < a) (run : Computes H stages x y q t) (run' : Computes H stages x y' q' t') :
    y = y' :=
  have ⟨_, _, computes⟩ := exists_hasQueries (b := b) pos stages x (q + q')
  (computes H _ _ _ run (by omega)).symm.trans (computes H _ _ _ run' (by omega))

private theorem Draws.unique {α : Type} [Nonempty α] {write : α → List ℕ} {μ μ' : Law α} {r : ℕ} (pos : 0 < a)
    (injective : write.Injective) (draws : Draws H stages r x (μ.map write) q t)
    (draws' : Draws H stages r x (μ'.map write) q' t') : μ = μ' := by
  obtain ⟨y, same, run⟩ := draws
  obtain ⟨y', same', run'⟩ := draws'
  obtain rfl : y = y' := funext fun coins => (run coins).output_unique pos (run' coins)
  simpa only [Law.map_map, Function.leftInverse_invFun injective _, Law.map_id] using
    congrArg (Law.map · (Function.invFun write)) (same.symm.trans same')

/-- The programs and their parameters determine the protocol, so it carries no advice. -/
theorem Programs.Run.unique {π : Programs} {parameters : List ℕ} {b' : ℕ} {L L' : Lengths} {P : BitProtocol b L}
    {P' : BitProtocol b' L'} (run : π.Run parameters P q t) (run' : π.Run parameters P' q' t') :
    b = b' ∧ L = L' ∧ P ≍ P' := by
  obtain ⟨coinsA, coinsB, _, _, _, _, -, -, pos, lengths, steps⟩ := run
  obtain ⟨coinsA', coinsB', _, _, _, _, -, -, -, lengths', steps'⟩ := run'
  obtain ⟨⟩ := L
  obtain ⟨⟩ := L'
  have same := Complexity.WordRAM.Program.Outputs.unique lengths lengths'
  simp only [List.cons.injEq, and_true] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := same
  refine ⟨rfl, rfl, heq_of_eq (funext fun H => ?_)⟩
  have gen := (steps H).1.unique pos bits_append_bits_injective (steps' H).1
  have encaps := funext fun first => ((steps H).2.1 first).unique pos bits_append_bits_injective ((steps' H).2.1 first)
  have decaps : (P H).decaps = (P' H).decaps := funext₂ fun memory second => by
    obtain ⟨key, eq, computes⟩ := (steps H).2.2 memory second
    obtain ⟨key', eq', computes'⟩ := (steps' H).2.2 memory second
    rw [eq, eq', bits_injective (computes.output_unique pos computes')]
  cases h : P H
  cases h' : P' H
  simp_all

end QuantumMerkle
