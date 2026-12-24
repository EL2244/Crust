import QuantumMerkle.Parameters

/-! # Fitting the protocol to a budget of `n` queries -/

noncomputable section
namespace QuantumMerkle
variable {n t ℓ : ℕ}

/-- The bound `3 t k² m` on the queries of a party. -/
def queryCount (ℓ t : ℕ) : ℕ := 3 * t * leaves ℓ ^ 2 * 2 ^ ℓ

/-- The largest `ℓ` for which `t` copies fit the budget `n`, or `0` if there is none. -/
def labelBits (n t : ℕ) : ℕ := Nat.findGreatest (fun ℓ => queryCount ℓ t ≤ n) n.log2

theorem labelBits_le_log2 : labelBits n t ≤ n.log2 := Nat.findGreatest_le _

theorem queryCount_labelBits_le (large : 12 ≤ labelBits n t) : queryCount (labelBits n t) t ≤ n :=
  Nat.findGreatest_of_ne_zero (P := fun ℓ => queryCount ℓ t ≤ n) rfl (Nat.ne_zero_of_lt large)

end QuantumMerkle
