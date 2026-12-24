import QuantumSponge.Statements
import QuantumSponge.Attack.CollisionSearch
import QuantumSponge.Attack.Messages
import QuantumSponge.Attack.Ideal
import QuantumSponge.Attack.Parameters

/-! # The bound is tight (Proposition 10.6)

The distinguisher searches for an inner collision, turns it into two stems that lead to the same state, and tests whether their
hashes agree under 2^j common suffixes. It accepts with probability at least 1/8 in the real world and at most 1/16 in the ideal
one. The paper cites a collision search that rests on Ambainis's algorithm; the one here needs only Grover's. -/

noncomputable section
namespace QuantumSponge
open Finset Shared.Quantum Attack
open Cryptography (HasQueries)

namespace Attack
variable {r c : ℕ}

theorem hasQueries_absorb {b : ℕ} (p : List (Word r)) :
    ∀ s : Word b, HasQueries (fun O : Bool × Word b → Word b => absorb (fun x => O (false, x)) s p) p.length := by
  induction p with
  | nil => exact fun s => .const s
  | cons m p ih => exact fun s => ((HasQueries.query (false, addBlock s m)).bind ih).mono (Nat.add_comm _ _).le

/-- For every permutation, the search finds two stems that lead to the same state. -/
theorem exists_stem_search (iv : Word (r + c)) {m ℓ : ℕ} (few : 2 ^ c ≤ m ^ 3) (many : 4 * m ^ 3 ≤ (2 ^ r) ^ ℓ) :
    ∃ A : QueryAlgorithm ((Bool × Word (r + c)) × Word (r + c)) (Stem r ℓ × Stem r ℓ), A.queries ≤ 9 * m * ℓ ∧
      ∀ φ : Equiv.Perm (Word (r + c)),
        1 / 8 ≤ A.prob (standardOracle (bothWays φ)) fun o => o.1 ≠ o.2 ∧ absorb φ iv o.1.path = absorb φ iv o.2.path := by
  have pos : 0 < m := Nat.pos_of_ne_zero fun zero => by simp [zero] at few
  let state (O : Bool × Word (r + c) → Word (r + c)) (p : Fin ℓ → Word r) := absorb (fun x => O (false, x)) iv (List.ofFn p)
  have cheap (p) : HasQueries (state · p) ℓ := (hasQueries_absorb (List.ofFn p) iv).mono List.length_ofFn.le
  obtain ⟨law, search, finds⟩ := exists_collision_search (fun φ : Equiv.Perm (Word (r + c)) => bothWays φ)
    (h := fun O p => innerPart (state O p)) pos (fun p => (cheap p).map innerPart) (by simpa using few) (by simpa using many)
  obtain ⟨A, queries, same⟩ := then_classically search fun o =>
    ((cheap o.1).map fun s => (o.1, outerPart s)).pair ((cheap o.2).map fun s => (o.2, outerPart s))
  refine ⟨A, by linarith [Nat.le_mul_of_pos_left ℓ pos], fun φ => (finds φ).trans ?_⟩
  rw [same, Law.pr_map]
  refine Law.pr_mono _ fun o ⟨ne, inner⟩ => ⟨fun e => ne (congrArg Prod.fst e), ?_⟩
  simp only [Stem.path, absorb, List.foldl_append]
  exact congrArg φ (addBlock_outerPart inner)

/-- The search `A`, followed by a comparison of the fingerprints of the two stems that it returns. -/
theorem exists_distinguisher {Φ F Msg V I : Type} [Fintype F] [DecidableEq F] [DecidableEq Msg] [Fintype I] (C : Mode Φ Msg)
    (msg : V × I → Msg) {L : ℕ} (long : ∀ x, 0 < C.length (msg x)) (cheap : ∀ x, C.evaluations (msg x, 1) ≤ L)
    (A : QueryAlgorithm F (V × V)) :
    ∃ D : HashDistinguisher F Msg, D.cost 1 C.cost ≤ A.queries + 2 * Fintype.card I * L ∧ A.queries ≤ D.cost 1 (fun _ => 0) ∧
      ∀ (K : Type) (S : Party K F) k H, D.acceptance S k (hashQuery C.length H) =
        probWith A S k fun o => o.1 ≠ o.2 ∧ fingerprint msg H o.1 = fingerprint msg H o.2 := by
  classical
  have compare (o : V × V) : ∃ D : HashDistinguisher F Msg, D.cost 1 C.cost ≤ 2 * Fintype.card I * L ∧
      ∀ H, Decides D (hashQuery C.length H) (decide (o.1 ≠ o.2 ∧ fingerprint msg H o.1 = fingerprint msg H o.2)) := by
    have read (v : V) := HasQueries.pi fun i : I => HasQueries.query (R := Bit) (v, i)
    obtain ⟨T, short, computes⟩ := (((read o.1).pair (read o.2)).map fun y => decide (o.1 ≠ o.2 ∧ y.1 = y.2)).mono
      (n := 2 * Fintype.card I) (by omega)
    exact (exists_test F C msg long cheap T _ short).imp fun D h => ⟨h.1, fun H =>
      (congrArg (Decides D _) (computes fun x => H (msg x, 0))).mp (h.2 H)⟩
  choose test cost decides using compare
  refine ⟨searchThen A test, ?_, ?_, fun K S k H => ?_⟩
  · rw [cost_searchThen]; exact Nat.add_le_add_left (Finset.sup_le fun _ _ => cost _) _
  · rw [cost_searchThen]; exact Nat.le_add_right _ _
  · simp only [acceptance_searchThen A (decides · H), decide_eq_true_eq]

end Attack

theorem tightness : Tightness := by
  intro r c iv suffix d n hr hd hn short C
  obtain ⟨m, ℓ, j, few, many, long, total⟩ := exists_parameters r c n hr hn
  obtain ⟨A, queries, finds⟩ := exists_stem_search iv few many
  obtain ⟨D, cost, calls, accepts⟩ := exists_distinguisher C (tagged (ℓ := ℓ) (j := j)) (fun _ => zero_lt_one.trans_le hd)
    (evaluations_tagged_le hr short) A
  rw [show Fintype.card (Word j) = 2 ^ j by simp] at cost
  refine ⟨D, (Nat.cast_le.2 (by omega)).trans total, fun S hS => ?_⟩
  have real : 1 / 8 ≤ pReal C (.oracle bothWays) D := Law.const_le_ex _ fun φ => by
    refine (finds φ).trans (le_of_le_of_eq ?_ ((accepts _ _ φ _).trans (probWith_memoryless A _ φ _)).symm)
    exact outcomeProb_mono _ fun _ h => ⟨h.1, funext fun tag => hash_tagged hr h.2 tag 0⟩
  have ideal : pIdeal S D ≤ 1 / 16 := by
    refine (pIdeal_le (tagged_injective hr) S A (fun t ht => hS t (ht.trans_le calls)) fun H => accepts _ _ H H).trans ?_
    have large : 128 * (2 * n * A.queries + 1) ^ 3 ≤ Fintype.card (Word j → Bit) := le_trans (by gcongr) (long.trans (by simp))
    have large : (128 : ℝ) * ((2 * n * A.queries : ℕ) + 1) ^ 3 ≤ Fintype.card (Word j → Bit) := by exact_mod_cast large
    rw [div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    linarith
  linarith

end QuantumSponge
