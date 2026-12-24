import Theorems.Sp800186.Auxiliary

/-! 3.2.1, C.2.1.1 and C.3.2: `c` comes from the seed, and `b² c ≡ -27`. -/
namespace Standards.Sp800186

private theorem primeC_eq {p l c : ℕ} [NeZero l] {H : HASH l} {s} (v w : ℕ) (hw : w ≤ l)
    (h : v = p.log2 / l ∧ w = p.log2 + 1 - l * v - 1) (e : bitStringToInteger (expandSeed H s v w hw) = c) :
    primeC p H s = c := by
  obtain ⟨rfl, rfl⟩ := h; exact e

theorem P192.primeC_seed : primeC P192.p SHA1 P192.Seed = P192.c :=
  primeC_eq 1 31 (by decide) (by decide +kernel) (by rw [bitStringToInteger_expandSeed]; decide +kernel)
theorem P224.primeC_seed : primeC P224.p SHA1 P224.Seed = P224.c :=
  primeC_eq 1 63 (by decide) (by decide +kernel) (by rw [bitStringToInteger_expandSeed]; decide +kernel)
theorem P256.primeC_seed : primeC P256.p SHA1 P256.Seed = P256.c :=
  primeC_eq 1 95 (by decide) (by decide +kernel) (by rw [bitStringToInteger_expandSeed]; decide +kernel)
theorem P384.primeC_seed : primeC P384.p SHA1 P384.Seed = P384.c :=
  primeC_eq 2 63 (by decide) (by decide +kernel) (by rw [bitStringToInteger_expandSeed]; decide +kernel)
theorem P521.primeC_seed : primeC P521.p SHA1 P521.Seed = P521.c :=
  primeC_eq 3 40 (by decide) (by decide +kernel) (by rw [bitStringToInteger_expandSeed]; decide +kernel)

theorem verifyPrime_seed : verifyPrime SHA1 P192.b P192.Seed ∧ verifyPrime SHA1 P224.b P224.Seed ∧
    verifyPrime SHA1 P256.b P256.Seed ∧ verifyPrime SHA1 P384.b P384.Seed ∧ verifyPrime SHA1 P521.b P521.Seed := by
  unfold verifyPrime
  rw [P192.primeC_seed, P224.primeC_seed, P256.primeC_seed, P384.primeC_seed, P521.primeC_seed]
  decide +kernel

end Standards.Sp800186
