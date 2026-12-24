import WorstCaseLpn.Generator.Basic
import WorstCaseLpn.HardMatrix.Basic
import NoisyXor.Generator.Favorites
import Shared.Cryptography.ExtraGates.NextBit
import Shared.Cryptography.Spaces

/-! # Two lemmas for the generator (Sections 10.1 and 10.2)

The project of note 000029 on random matrices proves the first for a public index with any distribution, and the shared library does
so for the second. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography
open NoisyXor (LooksUniformGiven noisyValues tableSize exists_noiseless_generator)

/-- **Lemma 6.1 of that note, and the hybrid argument after it.** Evaluate every row of a hard matrix under `h` secrets, and add a
mask. Some way of rounding the `h` values to one bit makes these bits look uniform, although they contain no noise. For each
row, the reduction pays for a table of all `n ^ k` possible rows. -/
theorem rounding_replaces_noise {k n m h S : ℕ} {β ε : ℝ} {𝒜 : Law (Fin m → Fin k → Fin n)} (q : ℕ) (β0 : 0 ≤ β) (β1 : β ≤ 1)
    (secrets : 4 + 8 * q ≤ β ^ 2 * h) (hard : HardWith 𝒜 (noise (Fin m) β) (S + m * (n ^ k * 2 * (k * len (Fin n) + 3))) ε) :
    ∃ round : Str h → F2, Generator.Secure 𝒜
      (fun A (seed : Str h × (Fin h → Str n)) i => round fun t => seed.1 t + parities A (seed.2 t) i) S (h * ε + m / 2 ^ q) := by
  have noisy : LooksUniformGiven noGates _ ε 𝒜
      (noisyValues ((1 - β) / 2) fun (row : Fin k → Fin n) (x : Str n) => ∑ j, x (row j)) :=
    .congr (out := fun A => (unif (Str n)).bind fun x => (noise (Fin m) β).map (parities A x + ·)) (indistWith_noGates.2 hard)
      fun A => Law.bind_congr _ fun x => Law.pi_map (fun _ => bernoulliBit _) fun i => (parities A x i + ·)
  obtain ⟨round, rounded⟩ := exists_noiseless_generator (h := h) (q := q) (s := S) (by linarith) (by linarith) (by linarith)
    (noisy.mono (by simp [tableSize]) le_rfl)
  exact ⟨round, indistWith_noGates.1 (rounded.mono le_rfl (by rw [Fintype.card_fin, mul_one_div]))⟩

/-- **Lemma 10.1(a), the XOR lemma.** Let `Y` look uniform given `ω`, up to the advantage 1/4. Then the sum of `ν` independent copies
does so up to `2 ^ -E`, given all their indices. The paper has `a = b = τ`. -/
theorem sums_amplify {W : Type} [Bits W] {m ν a b E K K' : ℕ} {μ : Law (W × Str m)} (short : m ≤ 2 ^ a) (few : ν ≤ 2 ^ b)
    (many : E + a ≤ ν) (level : K' + 6 * (E + a + b) + 8 ≤ K) (weak : PseudorandomGiven μ (2 ^ K) (1 / 4)) :
    PseudorandomGiven ((μ.iid (Fin ν)).map fun p => (fun c => (p c).1, ∑ c, (p c).2)) (2 ^ K') (1 / 2 ^ E) := by
  have size : 2 ^ (K' + 6 * (a + b + E) + 7) < 2 ^ K := Nat.pow_lt_pow_right one_lt_two (by omega)
  have one_copy : NextBitsUncorrelated noGates (2 ^ (K' + 6 * (a + b + E) + 7)) (2 * (1 / 4)) μ Prod.fst Prod.snd :=
    IndistWith.nextBits (indistWith_noGates.2 (Indist.mono weak size le_rfl))
  have sum := one_copy.sum_indistWith (by norm_num) ((Fintype.card_fin m).trans_le short) few <| by
    rw [show (2 * (1 / 4) : ℝ) = 1 / 2 by norm_num, one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  rw [Law.iid, Law.iid, Law.pi_map _ fun _ => Prod.fst] at sum
  exact indistWith_noGates.1 sum

/-- So the sum of copies of a generator, each with its own index and seed, is a better generator. -/
theorem Generator.Secure.sum {W Seed : Type} [Bits W] [Finite Seed] [Nonempty Seed] {m τ ν E : ℕ} {index : Law W}
    {G : W → Seed → Str m} (short : m ≤ 2 ^ τ) (many : E + τ ≤ ν) (weak : Generator.Secure index G (2 ^ (E + 20 * (ν + 1))) (1 / 4)) :
    Generator.Secure (index.iid (Fin ν)) (fun ω (x : Fin ν → Seed) => ∑ c, G (ω c) (x c)) (2 ^ E) (1 / 2 ^ E) := by
  have first : (index.bind fun ω => law fun x => (ω, G ω x)).map Prod.fst = index := by simp
  have pair : PseudorandomGiven (index.bind fun ω => law fun x => (ω, G ω x)) (2 ^ (E + 20 * (ν + 1))) (1 / 4) := by
    rw [PseudorandomGiven, first]
    exact weak
  have strong := sums_amplify (K' := E) short (Nat.lt_two_pow_self (n := ν)).le many (by omega) pair
  have copies : ((index.bind fun ω => law fun x => (ω, G ω x)).iid (Fin ν)).map (fun p => (fun c => (p c).1, ∑ c, (p c).2)) =
      (index.iid (Fin ν)).bind fun ω => law fun x : Fin ν → Seed => (ω, ∑ c, G (ω c) (x c)) := by
    simp only [Law.iid, Law.pi_bind, ← law_pi_eq_pi, Law.bind_map, law_map]
  rw [PseudorandomGiven, copies] at strong
  simpa [Generator.Secure] using strong

end WorstCaseLpn
