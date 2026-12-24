import CircuitBounds.Checks.Encodings
import CircuitBounds.Checks.Meaning
import CircuitBounds.Checks.Ranges
import Shared.Complexity.Boolean.Counting
import Shared.ProofSystems.Frege.Shoenfield
import Shared.ProofSystems.Frege.SimulatesResolution
/-!
# Tests of the definitions

`Checks/Meaning.lean` shows that the formula is satisfiable exactly if `f` has a small circuit. Here we check that the lower
bounds are about something: for some `f` the formula is unsatisfiable, and then bounded-depth Frege does refute it. So do the
other systems, by `UpperBound.lean`. That they refute only unsatisfiable formulas is proved in the shared library.
`Checks/Ranges.lean` finds such `f` within the ranges of both theorems, and `Checks/Encodings.lean` says which other formulas
they cover.
-/
noncomputable section
namespace CircuitBounds
open ProofSystems
variable {n s : ℕ} {f : Input n → Bool}

/-- **If Circuit_s(f) is unsatisfiable, every complete system with the constant 0 refutes it** at a fixed depth, by trying every
circuit. Shoenfield's system is one (`Frege.shoenfield_complete`). -/
theorem frege_refutations_exist {F : Frege.System} {basis} (complete : F.Complete basis) (zero : .const false ∈ basis) :
    ∃ c, ∀ {n s} {f : Input n → Bool}, ¬(circuitFormula s f).Satisfiable → ∃ lines, F.Refutation (circuitFormula s f) lines ∧
      (∀ A ∈ lines, A.Over basis ∧ A.depth ≤ c) ∧ Frege.proofSize lines ≤ c * (n + s + 2) ^ (100 * s) := by
  refine (complete.simulates_resolution zero).imp fun c simulates n s f hard => ?_
  have pos : 0 < s := Nat.pos_of_ne_zero fun zero =>
    hard ⟨fun _ => true, fun C mem => (mem_forAll.1 mem).elim fun g _ => (zero ▸ g).elim0⟩
  obtain ⟨source, refutation, length, width⟩ := (CaseAnalysis.refute_formula hard).toNarrowResolution
  obtain ⟨lines, refutation, size, within⟩ := simulates refutation width
  refine ⟨lines, refutation, within, size.trans ?_⟩
  have two : 2 ≤ (n + s + 2) ^ s := le_trans (by omega) (Nat.le_self_pow pos.ne' _)
  rw [pow_mul' _ 12] at length ⊢
  rw [pow_mul' _ 100, mul_assoc]
  generalize (n + s + 2) ^ s = M at *
  calc _ ≤ c * ((M * (M ^ 12) ^ 2) ^ 3 * (M ^ 12) ^ 2) := by
        gcongr
        nlinarith [Nat.pow_pos (n := 2) (Nat.pow_pos (n := 12) (two_pos.trans_le two))]
    _ = c * M ^ 99 := by ring
    _ ≤ _ := by gcongr <;> omega

/-- **Depth may also be counted as the number of alternations of ∧ and ∨,** which can be much smaller (Section 8.3). -/
theorem no_short_proofs_with_few_alternations (F : Frege.System) (d k : ℕ) (s : ℕ → ℕ) (fast : Shared.Superpolynomial s) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (f : Input n → Bool) lines, F.Refutation (circuitFormula (s n) f) lines →
      (∀ A ∈ lines, A.alternations ≤ d) → (2 ^ n) ^ k ≤ Frege.proofSize lines := by
  obtain ⟨c, simulates⟩ := Barrier.complete_simulates
    (Frege.shoenfield_complete (basis := [.not, .or, .const false]) (by simp) (by simp)) (by simp) F
  filter_upwards [no_short_proofs_of_superpolynomial_bounds _ (c + d) (2 * k + 1) s fast, Filter.eventually_ge_atTop c]
    with n hard large f lines refutation shallow
  obtain ⟨new, refutation, within, size⟩ := simulates refutation shallow
  have long : (2 ^ n) ^ (2 * k + 1) ≤ Frege.distinctSubformulas new := by
    exact_mod_cast hard f new refutation fun A mem => (within A mem).2
  have square := long.trans ((Frege.distinctSubformulas_le_proofSize new).trans
    (size.trans (Nat.mul_le_mul_right _ (large.trans n.lt_two_pow_self.le))))
  rw [pow_succ', pow_mul'] at square
  exact (Nat.pow_le_pow_iff_left two_ne_zero).1 (Nat.le_of_mul_le_mul_left square (by positivity))

/-- **If there are fewer circuits than functions, Circuit_s(f) is unsatisfiable for some `f`.** -/
theorem exists_unsatisfiable (pos : 0 < s) (few : (4 * (n + 2 + s)) ^ (2 * s + 1) < 2 ^ 2 ^ n) :
    ∃ f : Input n → Bool, ¬(circuitFormula s f).Satisfiable := by
  refine (Complexity.exists_not_inSize (ι := Fin n) (s := s) (by simpa using few)).imp fun f hard satisfiable => hard ?_
  obtain ⟨C, gates, rest⟩ := (circuitFormula_satisfiable_iff pos).1 satisfiable
  exact ⟨C, fun j => let ⟨_, e⟩ := gates j; e ▸ le_rfl, rest⟩

/-- A complete system with the constant 0 proves all the tautologies in `PolynomiallyBounded`. So only size is at issue. -/
theorem frege_proofs_exist {F : Frege.System} {basis} (complete : F.Complete basis) (zero : .const false ∈ basis)
    (A : Frege.Formula ℕ) (connectives : A.Over [.not, .or, .const false]) (tautology : A.Tautology) :
    ∃ lines, F.Proof A lines := by
  obtain ⟨lines, derivation, mem, -⟩ := complete.derives [] A
    (List.forall_mem_singleton.2 (connectives.mono (by simp [complete.not_mem, complete.or_mem, zero]))) fun x _ => tautology x
  exact ⟨lines, by simpa using derivation, mem⟩

end CircuitBounds
