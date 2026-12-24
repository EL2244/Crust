import ShallowCiphers.Formulas.Properties
import Shared.Complexity.Circuit.Majority
import Shared.Probability.Duality.Weights

/-! # One test against all distributions (Lemma 9.9)

Suppose that every distribution on some set of tables is told from a uniform table by some test. By the minimax theorem,
one short list of tests then gives each member of the set fewer votes than an average table gets. Counting the votes is a
property that rejects the whole set. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Finset

variable {μ N Z : ℕ} {P : Table μ → Prop}

/-- For one more gate, a distinguisher can be made to prefer the second distribution. -/
theorem exists_test {X : Type} [Bits X] {D U : Law X} {ε : ℝ} (h : ¬D ≈[Z, ε] U) :
    ∃ A : X → F2, HasCirc A (Z + 1) ∧ ε ≤ U.pr (A · = 1) - D.pr (A · = 1) := by
  simp only [Indist, not_forall, not_le, lt_abs] at h
  obtain ⟨A, size, first | second⟩ := h
  · refine ⟨fun x => A x + 1, size.op (· + ·) ((IsProj.const 1).hasCirc (s := 0)), ?_⟩
    simp only [F2.add_one_eq_one_iff, Law.pr_not]
    linarith
  · exact ⟨A, size.mono Z.le_succ, by linarith⟩

/-- The number of tests in a list that accept f. -/
def votes (tests : Fin N → Table μ → F2) (f : Table μ) : ℕ := #{t | tests t f = 1}

/-- Count the votes in b bits, and look up the verdict. -/
theorem hasCirc_verdict {tests : Fin N → Table μ → F2} {b : ℕ} (size : ∀ t, HasCirc (tests t) Z) (few : N < 2 ^ b)
    (verdict : ℕ → F2) : HasCirc (fun f => verdict (votes tests f)) (2 ^ b * (b + 2) + N * (Z + b * (b + 2))) := by
  refine (((HasCirc.table fun count : Str b => verdict (num count)).comp
    (hasCirc_bin_card univ (fun t _ => size t) b)).mono (by simp)).congr fun f => ?_
  rw [num_bin ((card_finset_fin_le _).trans_lt few), votes]

/-- One player picks a table f from the set. The other picks a test, and wins its density minus its vote on f. -/
theorem exists_tests (member : ∃ f, P f) (large : 2 ^ μ ≤ Z) (told : ¬CanLookRandom μ P Z (1 / Z)) :
    ∃ tests : Fin (8 * Z ^ 3) → Table μ → F2, (∀ t, HasCirc (tests t) (Z + 1)) ∧
      ∀ f, P f → votes tests f ≤ (unif (Table μ)).ex (votes tests ·) - 4 * Z ^ 2 := by
  classical
  have := nonempty_subtype.2 member
  have pos : (0 : ℝ) < Z := Nat.cast_pos.2 ((Nat.two_pow_pos μ).trans_le large)
  have reply (D : Law {f // P f}) :
      ∃ A : Table μ → F2, HasCirc A (Z + 1) ∧ 1 / Z ≤ D.ex fun f => density A - if A f = 1 then 1 else 0 := by
    simpa only [Law.ex_sub, Law.ex_const, ← Law.pr_eq, density, Law.pr_map] using
      exists_test fun random => told ⟨D.map Subtype.val, by simp +contextual, random⟩
  have few : Real.log (Fintype.card {f // P f}) ≤ Z := by
    have tables : Fintype.card {f // P f} ≤ 2 ^ Z :=
      (Fintype.card_subtype_le P).trans (by simpa using Nat.pow_le_pow_right two_pos large)
    calc _ ≤ Real.log (2 ^ Z) := Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) (by exact_mod_cast tables)
      _ ≤ Z := by rw [Real.log_pow]; nlinarith [Real.log_two_lt_d9]
  obtain ⟨tests, size, wins⟩ := minimax_sparse (a := -1) (b := 1) (ε := 1 / (2 * Z)) (N := 8 * Z ^ 3) (HasCirc · (Z + 1))
    (fun (f : {f // P f}) (A : Table μ → F2) => density A - if A f = 1 then 1 else 0) (by norm_num)
    (fun f A _ => by
      have : 0 ≤ density A ∧ density A ≤ 1 := ⟨Law.pr_nonneg .., Law.pr_le_one ..⟩
      constructor <;> split_ifs <;> linarith)
    reply (by positivity) (le_of_le_of_eq (b := 4 * (Z : ℝ)) (by linarith) (by push_cast; field))
  refine ⟨tests, size, fun f member => ?_⟩
  have gap : ((8 * Z ^ 3 : ℕ) : ℝ) * (1 / Z - 1 / (2 * Z)) = 4 * Z ^ 2 := by push_cast; field
  have won := wins ⟨f, member⟩
  rw [gap, sum_sub_distrib, sum_boole] at won
  simp only [votes, Law.ex_card_filter]
  exact le_sub_comm.1 won

/-- **Lemma 9.9.** Accept the tables that get nearly the average number of votes, or more. There are many of them, or the
average would be lower. -/
theorem exists_property_of_not_canLookRandom {L : ℕ} (member : ∃ f, P f) (large : 8 ≤ L) (le : μ ≤ L)
    (told : ¬CanLookRandom μ P (2 ^ L) (1 / 2 ^ L)) :
    ∃ A, HasCirc A (2 ^ (5 * L)) ∧ 1 / 2 ^ (L + 1) ≤ density A ∧ ∀ f, P f → A f = 0 := by
  obtain ⟨tests, size, few⟩ := exists_tests member (Nat.pow_le_pow_right two_pos le) (by exact_mod_cast told)
  set bar := (unif (Table μ)).ex (votes tests ·) - 4 * ((2 ^ L : ℕ) : ℝ) ^ 2 with bar_eq
  refine ⟨fun f => if bar < votes tests f then 1 else 0, ?_, ?_, fun f member => ite_eq_right (few f member).not_gt⟩
  · have short : 8 * (3 * L + 6) ≤ 2 ^ L := Nat.le_induction (by decide) (fun L _ _ => by omega) L large
    have bits : 2 ^ (3 * L + 4) = 16 * (2 ^ L) ^ 3 := by ring
    refine (hasCirc_verdict (b := 3 * L + 4) size (by rw [bits]; gcongr; omega) fun n => if bar < n then 1 else 0).mono ?_
    calc _ = (2 ^ L) ^ 3 * (8 * (2 ^ L + 1 + (3 * L + 6) ^ 2)) := by ring
      _ ≤ (2 ^ L) ^ 3 * (2 ^ L) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith only [short])
      _ = _ := by ring
  · obtain ⟨f, member⟩ := member
    have nonneg : 0 ≤ bar := (Nat.cast_nonneg _).trans (few f member)
    have average := (unif (Table μ)).ex_sub_le_mul_pr_gt (φ := (votes tests ·))
      (fun f => Nat.cast_le.2 (card_finset_fin_le _)) bar
    simp only [density, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    rw [div_le_iff₀ (by positivity), pow_succ (2 : ℝ)]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4 * (2 ^ L) ^ 2)
    push_cast at average bar_eq
    linarith [mul_nonneg nonneg ((unif (Table μ)).pr_nonneg fun f => bar < votes tests f)]

end ShallowCiphers
