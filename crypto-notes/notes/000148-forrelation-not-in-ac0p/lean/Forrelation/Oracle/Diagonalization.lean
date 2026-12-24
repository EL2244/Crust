import Mathlib
import Forrelation.LowerBounds
import Forrelation.Oracle.Machines
import Forrelation.Oracle.Tables
import Shared.LinearAlgebra.GrowthTactic

/-!
# Diagonalization

On an input of length `k`, with the rest of the oracle fixed, a shallow machine is an AC⁰[p] circuit of size `2 ^ poly(k)`
in the bits of `Oₖ`. For large `k` this is too small for Forrelation, so some `Oₖ` that keeps the promise makes the machine
err. The error depends on a finite part of the oracle, which the paper freezes before it turns to the next machine. That
construction in stages is the proof of Baire's category theorem, so we quote the theorem instead.
-/

noncomputable section
namespace Forrelation
open Complexity Filter Function Shared

variable {p s h : ℕ} {E : Lang → Prop} {M : Machine}

/-! ## One machine -/

open Classical in
/-- With the other tables fixed, every question of the circuit is a variable of `Oₖ` or a constant. -/
theorem HasOracleCircuit.inSizeDepth (circuit : HasOracleCircuit p E s h) (T : ∀ k, Input k) (k : ℕ) :
    InSizeDepth (.andOrMod p) (fun z : Input k => decide (E (oracleOf (update T k z)))) (2 ^ s) h := by
  obtain ⟨J, _, question, f, -, -, small, correct⟩ := circuit
  have wire (w : List Bool) :
      ∃ source : Variable k ⊕ Bool, ∀ z, decide (w ∈ oracleOf (update T k z)) = source.elim z id := by
    by_cases inside : ∃ v : Variable k, address v = w
    · obtain ⟨v, rfl⟩ := inside
      exact ⟨.inl v, fun z => by simp [address_mem_oracleOf]⟩
    · refine ⟨.inr (decide (w ∈ oracleOf T)), fun z => decide_eq_decide.2 (mem_oracleOf_congr fun k' v same => ?_)⟩
      rw [update_of_ne (by rintro rfl; exact inside ⟨v, same⟩)]
  choose source wired using wire
  exact (small.subst fun j => source (question j)).congr fun z => by simp only [correct, wired, Bool.decide_eq_true]

/-- The circuit reads only finitely many tables. -/
theorem HasOracleCircuit.congr_tables (circuit : HasOracleCircuit p E s h) {T T' : ∀ k, Input k}
    (same : ∀ k < s, T k = T' k) : E (oracleOf T) ↔ E (oracleOf T') := by
  obtain ⟨J, _, question, f, -, short, -, correct⟩ := circuit
  have answer (j : J) : question j ∈ oracleOf T ↔ question j ∈ oracleOf T' :=
    mem_oracleOf_congr fun k v asked => by rw [same k (by simpa [← asked] using short j)]
  rw [correct, correct, funext fun j => decide_eq_decide.2 (answer j)]

/-- At every large length, and whatever the other tables are, some table that keeps the promise makes a shallow machine
err. -/
theorem Shallow.errs (prime : p.Prime) (shallow : Shallow p M) : ∀ᶠ k in atTop, ∀ T : ∀ k, Input k, ∃ z, Promised z ∧
    ¬(List.replicate k true ∈ M (oracleOf (update T k z)) ↔ z ∈ (forrelation k).yes) := by
  obtain ⟨h, s, poly, circuit⟩ := shallow
  obtain ⟨ε, positive, hard⟩ := exponential_size p h prime
  have small : ∀ᶠ k : ℕ in atTop, (s k : ℝ) < (2 ^ k : ℝ) ^ ε := by growth
  filter_upwards [hard, small] with k hard small T
  by_contra! right
  have large := hard _ _ ((circuit (List.replicate k true)).inSizeDepth T k)
    ⟨fun z yes => by simpa [right z (.inl yes)], fun z no => by
      simpa [right z (.inr no)] using fun yes => (forrelation k).disjoint z yes no⟩
  rw [List.length_replicate, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 (s k)] at large
  exact not_lt.2 large (Real.rpow_lt_rpow_of_exponent_lt one_lt_two small)

/-! ## Countably many machines -/

/-- A requirement on a sequence holds generically if every finite beginning has a finite extension that guarantees it. -/
theorem eventually_residual_of_extensions {X : ℕ → Type} [∀ k, TopologicalSpace (X k)] [∀ k, DiscreteTopology (X k)]
    {R : (∀ k, X k) → Prop} (force : ∀ T n, ∃ T' ∈ PiNat.cylinder T n, ∃ n', ∀ U ∈ PiNat.cylinder T' n', R U) :
    ∀ᶠ T in residual _, R T := by
  refine mem_of_superset (residual_of_dense_open isOpen_interior ((PiNat.isTopologicalBasis_cylinders X).dense_iff.2 ?_))
    interior_subset
  rintro _ ⟨T, n, rfl⟩ -
  obtain ⟨T', keeps, n', forces⟩ := force T n
  exact ⟨T', keeps, mem_interior.2 ⟨_, forces, PiNat.isOpen_cylinder X T' n', PiNat.self_mem_cylinder T' n'⟩⟩

/-- A shallow machine is wrong for a generic sequence of tables that keep the promise. -/
theorem Shallow.generically_wrong (prime : p.Prime) (shallow : Shallow p M) :
    ∀ᶠ T in residual (∀ k, {z : Input k // Promised z}),
      M (oracleOf fun k => T k) ≠ forrelatedLengths (oracleOf fun k => T k) := by
  refine eventually_residual_of_extensions fun T n => ?_
  obtain ⟨k, errs, late⟩ := ((shallow.errs prime).and (eventually_ge_atTop n)).exists
  obtain ⟨z, promised, wrong⟩ := errs fun k => T k
  obtain ⟨h, s, -, circuit⟩ := shallow
  refine ⟨update T k ⟨z, promised⟩, fun j lt => update_of_ne (by omega) .., s k + k + 1, fun U same right => wrong ?_⟩
  have agree : ∀ j < s (List.replicate k true).length, update (fun k => (T k).1) k z j = (U j).1 := fun j lt => by
    rw [same j (by rw [List.length_replicate] at lt; omega)]
    rcases eq_or_ne j k with rfl | ne <;> simp [*]
  rw [(circuit _).congr_tables agree, right, forrelatedLengths, Set.mem_ofPred_eq, List.length_replicate, table_oracleOf,
    same k (by omega), update_self]

/-- By Baire's theorem, some oracle keeps the promise at every length, and defeats each of countably many shallow machines. -/
theorem exists_oracle_defeating {I : Type} [Countable I] {M : I → Machine}
    (shallow : ∀ i, ∃ p : ℕ, p.Prime ∧ Shallow p (M i)) :
    ∃ O, (∀ k, Promised (table O k)) ∧ ∀ i, M i O ≠ forrelatedLengths O := by
  have : Nonempty (∀ k, {z : Input k // Promised z}) := ⟨fun k => ⟨_, .inl (exists_yes k).choose_spec⟩⟩
  choose p prime shallow using shallow
  obtain ⟨T, defeats⟩ :=
    (dense_of_mem_residual (eventually_countable_forall.2 fun i => (shallow i).generically_wrong (prime i))).nonempty
  exact ⟨_, fun k => by rw [table_oracleOf]; exact (T k).2, defeats⟩

end Forrelation
