import Vrf.Transparency.Statement.AesSystem
import Vrf.Transparency.Statement.Tight
import Vrf.Transparency.Statement.Bytes.Claims
/-! # The bounds in numbers

The figures read the right sides of Statement/AsconSystem.lean and Statement/Bytes/Claims.lean. Shards have at most `2^20` rows. -/
noncomputable section
namespace Vrf.Transparency
open Vrf.Vole

/-- More than 7/128 of the challenges open with 106 seeds, and more than 21/128 with 109. So from `2^20` counters on, the simulator
gives up with a chance below `2^-160` for Ascon and `2^-240` for AES, and so does a prover at each digest. -/
def GivingUp : Prop := ∀ c t q, 2 ^ 20 ≤ c → let F := padded 8 9 106 c t; let F' := padded 14 10 109 c t
  F.faker.stuck ≤ 1 / 2 ^ 160 ∧ stall F.z (valid F.G F.z (Fits F.G F.tree F.cap)) q ≤ (q + 1) / 2 ^ 160 ∧
  F'.faker.stuck ≤ 1 / 2 ^ 240 ∧ stall F'.z (valid F'.G F'.z (Fits F'.G F'.tree F'.cap)) q ≤ (q + 1) / 2 ^ 240
/-- The terms for hiding in Theorem 2, with 12 generations, lookups of 3 labels, `2^40` proofs, `2^20` counters and `t = 2`. -/
def HidingFigure : Prop := ∀ ν q : ℕ, ν ≤ 20 → let b := hiding2 (2 ^ 20) 2 ν 3 12 q (2 ^ 40)
  260 * q / 2 ^ 128 + 1 / 2 ^ 59 ≤ b ∧ b ≤ 260 * q / 2 ^ 128 + 1.07 / 2 ^ 59 + 520 * (q + 2 ^ 62) ^ 2 / 2 ^ 256
/-- The same terms on bytes, where the number of shapes is no factor. -/
def BytesFigure : Prop := ∀ cap q : ℕ, 137 ≤ cap → let b := Bytes.hiding2 cap (2 ^ 20) 2 3 12 q (2 ^ 40)
  52 * q / 2 ^ 128 + 1 / 2 ^ 62 ≤ b ∧ b ≤ 52 * q / 2 ^ 128 + 0.57 / 2 ^ 61 + 26 * (q + 2 ^ 61) ^ 2 / 2 ^ 256
/-- Theorem 3 at `ε_s ≤ 2^-128`, where a direct proof shows one label. With at most four keys it gives `N/2^123`, where `N` counts
each proof as `2^17` calls. With the keys extracted early it gives about `M/2^107`. -/
def Theorem3Figure : Prop := ∀ (c t ν q n q' p : ℕ) (εs : ℝ), ν ≤ 20 → 0 ≤ εs → εs ≤ 1 / 2 ^ 128 →
  (∀ N : ℕ, max q q' + 2 ^ 17 * p + n ≤ N → N ≤ 2 ^ 123 → bound3Few c t ν 1 q n 4 q' p εs ≤ N / 2 ^ 123) ∧
  (∀ M : ℕ, q + q' + p + n ≤ M → M ≤ 2 ^ 106 → bound3Known c t ν 1 q n q' p εs ≤ 1.2 * M / 2 ^ 107) ∧
  q' / 2 ^ 107 ≤ bound3Known c t ν 1 q n q' p εs

/-! The totals are arithmetic on the value of `ε_c` for an ideal `P`, which bounds the game of the assumption alone. A distinguisher makes
`p` calls to `P` and takes `m` pairs. One that tests guesses adds 8 calls for each query to the hashes of the proofs: `t = 2` guesses
(`Counts`), each with two keys for two public keys. -/
def idealValue (p m : ℕ) : ℝ := 2.01 * p / 2 ^ 128 + m ^ 2 / 2 ^ 318
/-- It is the value in Statement/Tight.lean. -/
def IdealValue : Prop := ∀ (B K : Type) [AddCommGroup B] [AddCommGroup K] [Fintype B] [Fintype K] (inn out : K →+ B) p m ε,
  Ideal.Below inn out p m 0 ε → Ideal.Sized 128 inn out ∨ Ideal.Sized 136 inn out → p ≤ 2 ^ 128 → m ≤ 2 ^ 126 → ε ≤ idealValue p m
/-- Theorem 2 totals about `Q/2^118 + 2^-57`, for `Q` calls to `P` and to the hashes of the proofs together. -/
def Theorem2Figure : Prop := ∀ long (ν p q m : ℕ), ν ≤ 20 → m ≤ 2 ^ 118 →
  let v (test : Bool) := idealValue (p + if test then 8 * (q + 2 ^ 40 * (2 * 2 ^ 20 + 50 * ν + 91968)) else 0) m
  let b := bound2 long (2 ^ 20) 2 ν 3 12 q (2 ^ 40)
  (∀ ε, (∀ b two test j, ε b two test j ≤ v test) → p + q ≤ 2 ^ 117 → b ε ≤ 1.01 * (p + q) / 2 ^ 118 + 1.06 / 2 ^ 57) ∧
  q / 2 ^ 118 + 1 / 2 ^ 57 ≤ b fun _ _ test _ => v test
/-- Theorem 4, with 12 generations and lookups of 3 labels, where `N` bounds each count of calls. Under many keys it totals
`N/2^119`. With one step for each of 6.2·10^9 hidden entries, at the value for four pairs, it totals `N/2^94`. -/
def Theorem4Figure : Prop := ∀ long (c ν q n a q' p m N : ℕ) ε, ν ≤ 20 → 2 ^ 20 ≤ c → n ≤ 2 ^ 40 →
  let hashes := q + n * (2 * c + 78 * ν + 92972)
  let b := bound4 long c 2 ν 3 12 q n a q' ε
  let η : ℝ := 1.001 * p / 2 ^ 128 + 4 ^ 2 / 2 ^ 318
  (∀ b test j, ε b test j ≤ idealValue (p + if test then 8 * hashes else 0) m) →
  hashes + 2 * n * (78 * ν + 92972) ≤ N → q' + 12 * a ≤ N → p ≤ N → m ≤ N → 1 ≤ N → N ≤ 2 ^ 118 →
  (∀ s : Bool → ℝ, (∀ b, s b ≤ idealValue p m) → b (∑ i, s i) ≤ N / 2 ^ 119) ∧
  (∀ s : Bool → ℕ → ℝ, (∀ b i, s b i ≤ η) → b (∑ i, ∑ j ∈ Finset.range (62 * 10 ^ 8), s i j) ≤ N / 2 ^ 94) ∧
  p / 2 ^ 95 ≤ ∑ _ : Bool, ∑ _ ∈ Finset.range (62 * 10 ^ 8), η
end Vrf.Transparency
