import NoAdvice.Definitions
import NoAdvice.Inverter.MoreNoise
import NoAdvice.Translation.Libraries
import Shared.Cryptography.Noise.LPN

/-! # Attacks and dice

An `Attack` of the proofs is an algorithm in the sense of the statements, and the dice of the proofs give the library's
biased bits. -/

noncomputable section
namespace NoAdvice.Paper
open Complexity Cryptography

section
variable {X : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Pke.Unif.Coded (X n)] [∀ n, SameCodes (X n)]
  (A : Attack fun u => X (2 ^ u)) (T : ℕ → ℕ)

/-- One algorithm runs the attack and reads its answer as a key. -/
theorem exists_finder : ∃ B : ∀ n, X n → Law (Str n), RunsIn T B ∧
    ∀ u x, B (2 ^ u) x = law fun coins => readBits _ (A.run (u, T (2 ^ u)) (coins, x)) := by
  obtain ⟨B, time, eq⟩ := A.exists_at_all_lengths T
  exact ⟨_, ⟨fun n x => readBits n (B n x), efficient_iff.2 (ptime_readBits Pke.Unif.ptree_ext time), fun _ _ => rfl⟩,
    fun u x => by simp only [eq]⟩

/-- One algorithm runs the attack and outputs 1 if it accepts. -/
theorem exists_distinguisher : ∃ D : ∀ n, X n → Law F2, RunsIn T D ∧
    ∀ u x, (D (2 ^ u) x).pr (· = 1) = (unif _).pr fun coins => A.run (u, T (2 ^ u)) (coins, x) = [true] := by
  obtain ⟨B, time, eq⟩ := A.exists_at_all_lengths T
  exact ⟨_, ⟨fun n x => if B n x = [true] then 1 else 0,
    efficient_iff.2 (.ite (.eq time (.const _)) (.const _) (.const _)), fun _ _ => rfl⟩,
    fun u x => by simp [pr_law, eq]⟩
end

theorem law_eq_bernoulliBit {D : Type} [Finite D] [Nonempty D] (ν : D → F2) : law ν = bernoulliBit (noiseRate ν) :=
  (Law.map_eq_bernoulliBit _ ν).trans (congrArg _ (pr_unif_same _).symm)

/-- One die serves for finitely many rational rates. -/
theorem exists_die {ι : Type} [Finite ι] {p : ι → ℚ} (range : ∀ i, p i ∈ Set.Icc 0 1) :
    ∃ (D : Type) (_ : Finite D) (_ : Nonempty D) (ν : ι → D → F2), ∀ i, noiseRate (ν i) = p i := by
  have _ (i) : NeZero (p i).den := ⟨(p i).den_ne_zero⟩
  refine ⟨∀ i, Fin (p i).den, inferInstance, inferInstance, fun i t => if (t i).1 < (p i).num.toNat then 1 else 0,
    fun i => ?_⟩
  have fraction : ((p i).num.toNat / (p i).den : ℝ) = p i := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 (range i).1), Rat.cast_def]
  have proper : (p i).num.toNat ≤ (p i).den := (Nat.cast_le (α := ℝ)).1
    ((div_le_one (by positivity)).1 (fraction.trans_le (mod_cast (range i).2)))
  rw [← fraction, ← pr_die proper, ← Pke.law_apply (K := fun i => Fin (p i).den) i]
  rfl

/-- A die with N + 1 sides rounds a real rate down, by at most 1/(N + 1). -/
theorem exists_rounding {η : ℝ} (range : η ∈ Set.Icc 0 1) (N : ℕ) :
    ∃ ν : Fin (N + 1) → F2, noiseRate ν ≤ η ∧ Close (1 / (N + 1 : ℕ)) (bernoulliBit η) (law ν) := by
  have sides : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have rate := pr_die (Nat.floor_le_of_le (mul_le_of_le_one_left sides.le range.2))
  have below := (div_le_iff₀ sides).2 (Nat.floor_le (mul_nonneg range.1 sides.le))
  have above := (le_div_iff₀ sides).2 (Nat.lt_floor_add_one (η * (N + 1 : ℕ))).le
  refine ⟨_, rate.trans_le below, ?_⟩
  rw [law_eq_bernoulliBit, noiseRate, rate]
  rw [add_div] at above
  exact (Noise.close_bernoulliBit _ _).mono ((abs_of_nonneg (sub_nonneg.2 below)).trans_le (by linarith))

end NoAdvice.Paper
