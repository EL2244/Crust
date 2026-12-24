import SatTimeSpace.Models.NoProcess
import SatTimeSpace.Models.Simulable
import SatTimeSpace.Models.Bounds
/-!
# From the refuted hypothesis to machines and problems

A program for a problem, run on an encoding of two formulas whose bits are computed on demand, is a
small-space process for xSAT₀. So the lower bound holds for every model that can be simulated
(`Models/Simulable.lean`) and every problem that has such an encoding
(`Encodings/LocalEncoding.lean`).

The folder `Models` shows that the RAM, the random-access Turing machine and the word RAM can be
simulated, and that a local reduction may be put in front of any such model. The RAM with logarithmic
cost is compared with the RAM directly.
-/
namespace SatTimeSpace
open Filter

variable {M : Model} {ι : Type} {A : ι → Problem}

/-- A quasi-linear length costs arbitrarily little in the exponent. -/
theorem LocalEncoding.eventually_len_rpow_le (E : LocalEncoding A) (i : ι) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : ∀ᶠ la : ℕ in atTop, (E.len (E.code i, ⟨la⟩) : ℝ) ^ a ≤ 2 ^ (b * la) := by
  obtain ⟨K, quasiLinear⟩ := E.len_le i
  filter_upwards [eventually_pow_le_two_rpow K (sub_pos.2 ((one_lt_div ha).2 hab))] with la small
  have positive : (0 : ℝ) < (2 ^ la : ℕ) := by positivity
  rw [Real.rpow_sub_one positive.ne', le_div_iff₀' positive, ← Nat.cast_mul] at small
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.cast_le.2 (quasiLinear la)).trans small)
    ha.le).trans_eq ?_
  push_cast
  rw [← Real.rpow_natCast_mul zero_le_two, ← Real.rpow_mul zero_le_two]
  congr 1
  field_simp

/-- Run a program on the encoding of two formulas, computing each bit when it is read. -/
theorem Model.Simulable.on_encoding (simulable : M.Simulable) (E : LocalEncoding A) :
    ∃ (δ : Type) (_ : Enc δ) (_ : Data δ) (code : M.Program → ι → δ),
      SmallSpace fun (p : δ × Unary × Unary) X b T =>
        ∃ P i la F s S, s ≤ S ∧ p = (code P i, ⟨S⟩, ⟨la⟩) ∧ X = Function.uncurry F ∧
          PairInstance la F b ∧ M.Answers P (E.text i la F) b T s := by
  obtain ⟨δ, _, _, code, simulation⟩ := simulable
  have := E.len_pt
  have := E.ask_pt
  have := E.read_pt
  have program := simulation.comp
    (fun p : (δ × Tree) × Unary × Unary => (p.1.1, p.2.1, E.len (p.1.2, p.2.2))) (by pt)
  have bits := SmallSpace.query
    (ask := fun p : ((δ × Tree) × Unary × Unary) × ℕ => E.ask (p.1.1.2, p.1.2.2) p.2)
    (read := fun p => E.read (p.1.1.2, p.1.2.2) p.2) (by pt) (by pt)
  refine ⟨_, _, inferInstance, fun P i => (code P, E.code i), (program.subroutine bits).mono ?_⟩
  rintro _ _ b T ⟨P, i, la, F, s, S, room, rfl, rfl, pair, answers⟩
  exact ⟨_, ⟨P, _, s, S, room, by rw [E.length_text i pair], rfl, answers⟩, E.read_text i pair⟩

/-- **If there is no algorithm for some exponent above `c`, then the lower bound holds for `c`**,
in any model that can be simulated, for any family of problems with a local encoding of xSAT₀. -/
theorem not_solvesIn {c : ℝ} (refuted : ∃ q : ℚ, 0 < q ∧ c < q ∧ NoAlgorithm q)
    (simulable : M.Simulable) (E : LocalEncoding A) : ∃ ε > 0, ∀ i, ¬ M.SolvesIn (A i) c ε := by
  obtain ⟨q, hq, below, no⟩ := refuted
  obtain ⟨δ, _, _, code, process⟩ := simulable.on_encoding E
  -- The process fails in time 2^(q λ) and space 2^(λ/k). Any ε < 1/k will do.
  obtain ⟨k, hk, fails⟩ := no.no_process hq.le process
  obtain ⟨ε, hε, small⟩ := exists_between (show (0 : ℝ) < (k : ℝ)⁻¹ by positivity)
  obtain ⟨c', larger, below'⟩ := exists_between (max_lt below (Rat.cast_pos.2 hq))
  rw [max_lt_iff] at larger
  refine ⟨ε, hε, fun i solves => ?_⟩
  obtain ⟨P, n₀, solves⟩ := solves.mono larger.1.le le_rfl
  refine fails (code P i) ?_
  filter_upwards [E.eventually_len_rpow_le i larger.2 below', E.eventually_len_rpow_le i hε small,
    eventually_ge_atTop n₀] with la time space long S room F b pair
  obtain ⟨T, s, hT, hs, answers⟩ :=
    solves _ b (E.correct i pair) (E.length_text i pair ▸ long.trans (E.le_len i la))
  rw [E.length_text i pair] at hT hs
  refine ⟨T, hT.trans time, P, i, la, F, s, S, ?_, rfl, rfl, pair, answers⟩
  have power := pow_le_pow_left₀ (Nat.cast_nonneg s) (hs.trans space) k
  rw [← Real.rpow_mul_natCast zero_le_two, show (k : ℝ)⁻¹ * la * k = la by field_simp,
    Real.rpow_natCast] at power
  exact (Nat.pow_le_pow_iff_left hk.ne').1 (le_trans (by exact_mod_cast power) room)

end SatTimeSpace
