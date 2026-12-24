import Shared.LinearAlgebra.GrowthTactic
import VariableDensity.Scheme.Time.Formats
import VariableDensity.Scheme.Time.Secrets
import VariableDensity.Statements

/-!
# The scheme runs in expected time `N ^ (3 + o(1))` (Lemma 3.4)

Key generation and encryption first draw their `N` secrets, by rejection. The rest takes a fixed time, which is dominated
by the `N` matrices. The shared library's tactic `fast` reads off a program and its time from a formula.
-/

noncomputable section
namespace VariableDensity
open Complexity Complexity.WordRAM Cryptography Filter

namespace RAM
variable {N : ℕ}

/-! ## The three algorithms, on arrays -/

/-- One repetition of key generation, given its secret. -/
def keyFor (v : Str N) : Law (Matrix (Fin N) (Fin N) F2 × Str N) :=
  (unif (Fin N → Str N)).bind fun H => (Law.pi fun _ : Fin N => bernoulliBit (η₀ N)).map fun e =>
    (.of H, fun i => ∑ j, H i j * v j + e i)

/-- One repetition of encryption, given its secret. -/
def ciphertextFor (H : Matrix (Fin N) (Fin N) F2) (z : Str N) (m : F2) (v' : Str N) : Law (Str N × F2) :=
  (Law.pi fun _ : Fin N => bernoulliBit (η₀ N)).bind fun e' => (bernoulliBit (η₀ N)).map fun e'' =>
    (fun i => ∑ j, H j i * v' j + e' i, m + ∑ j, z j * v' j + e'')

theorem gen_eq : (scheme N).gen =
    ((fixedWeight N (h₀ N)).iid (Fin N)).bind fun v => (Law.pi fun r => keyFor (v r)).map (·, v) := by
  have once : genOnce N = (fixedWeight N (h₀ N)).bind fun v => (keyFor v).map (·, v) := Law.bind_comm ..
  simp only [scheme, once, Law.iid, Law.pi_bind, Law.pi_map, Law.bind_map, Law.map_map]

theorem enc_eq (pk : PublicKey N) (m : F2) : (scheme N).enc pk m =
    ((fixedWeight N (h₀ N)).iid (Fin N)).bind fun v' => Law.pi fun r => ciphertextFor (pk r).1 (pk r).2 m (v' r) :=
  Law.pi_bind (fun _ => fixedWeight N (h₀ N)) fun r => ciphertextFor (pk r).1 (pk r).2 m

theorem samples_gen : SamplesByRejection cubic fun N => (scheme N).gen := by
  simp only [gen_eq, keyFor]
  refine samples_secrets.bind ?_
  unfold cubic
  fast

theorem samples_enc :
    SamplesByRejection (fun a : Σ N, PublicKey N × F2 => cubic a.1) fun a => (scheme a.1).enc a.2.1 a.2.2 := by
  simp only [enc_eq, ciphertextFor]
  refine .bind (samples_secrets.call Sigma.fst Fast.self.sigmaFst fun _ => le_rfl) ?_
  unfold cubic
  fast

theorem fast_decrypt : Fast (fun a : Σ N, SecretKey N × Ciphertext N => cubic a.1) fun a => decrypt a.2.1 a.2.2 := by
  unfold decrypt dotProduct cubic
  fast

/-! ## The three machines -/

/-- A time of order `N³ (log N) ^ c`. -/
def time (c N : ℕ) : ℕ := budget (2 * cubic N + 2) (N + (2 * cubic N + 2) + 2) c

theorem time_le (c : ℕ) {δ : ℝ} (pos : 0 < δ) : ∀ᶠ N : ℕ in atTop, (time c N : ℝ) ≤ (N : ℝ) ^ (3 + δ) := by
  unfold time budget cubic
  growth

/-- A cubic algorithm with inputs and outputs of cubic length has a machine. -/
theorem exists_cubic_machine {X Y : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Written (X N)] [∀ N, Stored (Y N)]
    [∀ N, Written (Y N)] {m n : ℕ → ℕ} (input : HasFormat X m) (output : HasFormat Y n) (μ : ∀ N, X N → Law (Y N))
    (h : SamplesByRejection (fun a : Σ N, X N => cubic a.1) fun a => μ a.1 a.2)
    (short : ∀ N, m N + n N ≤ 2 * cubic N + 1 := by intro N; simp only [cubic, mul_add, mul_one]; omega) :
    ∃ M : Machine, ∀ᶠ c in atTop, ∀ N x, Draws M (N :: write x) ((μ N x).map write) (time c N) := by
  obtain ⟨M, c, draws⟩ := input.exists_machine (T := fun N => 2 * cubic N + 2) (k := 3) (μ := μ) output
    (h.call id .self fun a => show cubic a.1 ≤ _ by omega) (fun N => by have := short N; omega)
    (fun N => by have := short N; omega) fun N => by unfold cubic; ring_nf; omega
  exact ⟨M, eventually_atTop.2 ⟨c, fun _ le N x => (draws N x).mono (budget_mono _ le_rfl le)⟩⟩

end RAM

open RAM HasFormat in
/-- **Lemma 3.4, the running time.** -/
theorem scheme_is_fast : SchemeIsFast := by
  have publicKey := (matrix.pair string).array
  have secretKey := string.array
  have ciphertext := (string.pair .bit).array
  obtain ⟨gen, generates⟩ := exists_cubic_machine nothing (publicKey.pair secretKey) (fun N _ => (scheme N).gen)
    (samples_gen.call Sigma.fst Fast.self.sigmaFst fun _ => le_rfl)
  obtain ⟨enc, encrypts⟩ := exists_cubic_machine (publicKey.pair .bit) ciphertext (fun N x => (scheme N).enc x.1 x.2)
    samples_enc
  obtain ⟨dec, decrypts⟩ := exists_cubic_machine (secretKey.pair ciphertext) .bit (fun _ x => .pure (decrypt x.1 x.2))
    (.of_samples fast_decrypt)
  obtain ⟨c, generates, encrypts, decrypts⟩ := (generates.and (encrypts.and decrypts)).exists
  exact ⟨gen, enc, dec, fun N => time c N, fun _ => time_le c,
    fun N => ⟨generates N 0, fun pk m => encrypts N (pk, m), fun v c => decrypts N (v, c)⟩⟩

end VariableDensity
