import WorstCaseLpn.HardMatrix.Converse
import Shared.Cryptography.Definitions.NoisyEquations
import Shared.Cryptography.Spaces
import Shared.LinearAlgebra.GrowthTactic

/-! # Matrices with `k` ones in each row

The introduction writes the matrix over `F2`, and Definition 5.1 lists the positions of its ones. A circuit that reads lists can
be run on such matrices too, so hardness in the first form implies hardness in the second. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Filter Finset Matrix

variable {P : SparseLPN} {N m k S : ℕ} {ε : ℝ}

theorem exists_tuple {a : Str N} (weight : hammingNorm a = k) : ∃ t : Fin k → Fin N, a = ∑ j, Pi.single (t j) 1 := by
  have number : Fin k ≃ ({v | a v ≠ 0} : Finset (Fin N)) := (equivFinOfCardEq weight).symm
  refine ⟨fun j => number j, ?_⟩
  rw [number.sum_comp fun v => (Pi.single v.1 1 : Str N), sum_coe_sort _ fun v => (Pi.single v 1 : Str N)]
  funext v
  rcases F2.eq_zero_or_one (a v) with bit | bit <;> simp [Pi.single_apply, bit]

/-- A circuit finds the positions of the ones in a row by trying all tuples. -/
theorem exists_listing [NeZero N] (m k : ℕ) : ∃ list : Matrix (Fin m) (Fin N) F2 → Tuples N m k,
    LocalCirc list ((3 * k + 1) * N ^ (k + 1)) ∧ ∀ A : Matrix (Fin m) (Fin N) F2, (∀ i, hammingNorm (A i) = k) →
      ∀ μ x, rightSides μ (list A) x = (bernoulliBits _ μ).map (A *ᵥ x + ·) := by
  obtain ⟨list, small, finds⟩ := exists_hasCirc_passing (s := 0)
    (fun t : Fin k → Fin N => hasCirc_eq_const (∑ j, Pi.single (t j) 1 : Str N)) fun t => (IsProj.const t).hasCirc
  have digits : len (Fin N) ≤ N := len_fin.trans_le (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
  replace small : HasCirc list ((3 * k + 1) * N ^ (k + 1)) := small.mono <|
    calc _ = N ^ k * (N + 3 * (k * len (Fin N))) := by simp
      _ ≤ N ^ k * (N + 3 * (k * N)) := by gcongr
      _ = _ := by ring
  refine ⟨fun A i => list (A i), LocalCirc.pi (α := Fin m → Str N) fun i => (small.comp_proj (IsProj.apply i)).localCirc,
    fun A sparse μ x => Law.map_congr _ fun e => funext fun i => congrArg (· + e i) ?_⟩
  obtain ⟨t, hit, listed⟩ := finds (A i) ((exists_tuple (sparse i)).imp fun _ same => ite_eq_left same)
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] at hit
  change ∑ j, x (list (A i) j) = A i ⬝ᵥ x
  rw [listed, hit]
  simp [sum_dotProduct]

/-- For large `N`, this multiplies the size of an attacker by at most `N ^ (k + 2)`. -/
theorem listing_cost_le (large : 4 * (3 * k + 1) ≤ N) (pos : 0 < S) :
    S + (2 * S + 1) * ((3 * k + 1) * N ^ (k + 1)) ≤ N ^ (k + 2) * S :=
  have absorb {t : ℕ} (ht : 0 < t) : S + (2 * S + 1) * t ≤ 4 * t * S := by nlinarith
  calc _ ≤ _ := absorb (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
    _ ≤ _ := by rw [← mul_assoc, pow_succ' N (k + 1)]; gcongr

/-- A hard distribution of such matrices makes the assumption true. -/
theorem hard_of_matrices {𝒜 : Law (Matrix (Fin m) (Fin N) F2)} (large : 4 * (3 * P.k + 1) ≤ N) (pos : 0 < S)
    (rows : ⌊(N : ℝ) ^ P.σ⌋₊ ≤ m) (half : P.rate N ≤ 1 / 2) (small : ε < 1 / 2)
    (sparse : ∀ A ∈ 𝒜.support, ∀ i, hammingNorm (A i) = P.k)
    (hard : NoisyEquations.DecisionHard ⟨𝒜, unif _, bernoulliBits _ (P.rate N)⟩ (N ^ (P.k + 2) * S) ε) : P.Hard N S := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨list, circuit, same⟩ := exists_listing (N := N) m P.k
  have listed :=
    Indist.map_local hard ((circuit.comp_proj IsProj.id.fst).prodMk IsProj.id.snd.localCirc) (listing_cost_le large pos)
  refine hard_of_distribution (𝒜 := 𝒜.map list) rows le_rfl half small ((congrArg (Indist S ε · _) ?_).mpr listed)
  simp only [samples, NoisyEquations.sample, NoisyEquations.planted, Law.map_bind, Law.bind_map]
  exact 𝒜.bind_congr_support fun A possible => by simp only [same A (sparse A possible), Law.map_map]

/-- So does worst-case hardness on such matrices. -/
theorem hard_of_worst_matrix {S' : ℕ} (large : 4 * (3 * P.k + 1) ≤ N) (pos : 0 < S) (hard : P.HardOnMatrices N S')
    (room : N ^ (P.k + 2) * S ≤ S') : P.Hard N S := by
  rintro ⟨D, ⟨r, few, g, small, computes⟩, solves⟩
  have : NeZero N := ⟨by omega⟩
  have cost := (listing_cost_le large pos).trans room
  obtain ⟨list, circuit, same⟩ := exists_listing (N := N) ⌊(N : ℝ) ^ P.σ⌋₊ P.k
  have listed := small.comp_local <|
    ((circuit.comp_proj IsProj.id.fst.fst).prodMk IsProj.id.fst.snd.localCirc).prodMk IsProj.id.snd.localCirc
  exact hard ⟨fun q => D (list q.1, q.2), ⟨r, by omega, _, listed.mono cost, fun _ => computes _⟩,
    fun A sparse => ⟨(solves (list A)).1, fun x => (same A sparse _ x ▸ (solves (list A)).2 x :)⟩⟩

/-- Polynomial hardness survives this loss. -/
theorem polynomial_of_worst_matrix (hard : ∀ q : ℕ, ∀ᶠ N in atTop, P.HardOnMatrices N (N ^ q)) (q : ℕ) :
    ∀ᶠ N in atTop, P.Hard N (N ^ q) := by
  filter_upwards [hard (P.k + 2 + q), eventually_ge_atTop (4 * (3 * P.k + 1))] with N hard large
  exact hard_of_worst_matrix large (Nat.pow_pos (by omega)) hard (pow_add ..).ge

/-- So does subexponential hardness, with half the exponent. -/
theorem subexponential_of_worst_matrix {δ : ℝ} (pos : 0 < δ) (hard : ∀ᶠ N in atTop, P.HardOnMatrices N ⌊(2 : ℝ) ^ (N : ℝ) ^ δ⌋₊) :
    ∀ᶠ N in atTop, P.Hard N ⌊(2 : ℝ) ^ (N : ℝ) ^ (δ / 2)⌋₊ := by
  have room : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (P.k + 2) * 2 ^ (N : ℝ) ^ (δ / 2) ≤ 2 ^ (N : ℝ) ^ δ := by growth
  filter_upwards [hard, room, eventually_ge_atTop (4 * (3 * P.k + 1))] with N hard room large
  refine hard_of_worst_matrix large (Nat.floor_pos.2 (Real.one_le_rpow one_le_two (by positivity))) hard (Nat.le_floor ?_)
  grw [← room, Nat.cast_mul, Nat.cast_pow, Nat.floor_le (by positivity)]

end WorstCaseLpn
