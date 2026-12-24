import RigidMatrices.Round.Replacement

/-!
# One round halves a system

The algebra in `Claims` reduces any number of equations to a few claims, by a program of sums, approximate products and
lifts. This folder runs that program on decomposed families, and counts the equations that the new system needs for it.

1. `Blocks`, `RankReset`, `Registers`: thin factors are packed `k` at a time, and a sum of products of thin factors is
   turned into one such product by polylog(`k`) equations.
2. `Plan`, `SparsityReset`, `ResetProver`, `ResetCost`: sparse parts with `N ^ (1/8)` entries in a row are brought back
   to `N ^ (1/16)`, at about the same price, with the program of `SparseProgram`. This is what sets the exponent 1.03.
3. `Enforceable`, `Sums`, `Implementable`, `Operations`, `Lifting`: so every instruction is cheap.
4. `Tests`, `Batches`: only the claims cost `O(k)`, and so a batch of any size costs `O(k)`.
5. `Wiring`, `Roles`, `Simulation`, `Constants`, `Replacement`: the old system is cut into large batches.

`Sizes`, `Terms` and `Cost` have the rules for counting equations, and `InNP` and `Attains` those for the prover.
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices

open Filter Round

variable {K : Type} [Field K] [Fintype K] (claims : FewClaims K)

theorem Round.exists_validTables {ν : ℕ} (dvd : 33 ∣ ν) :
    ∃ (n : ℕ) (T : Tables K claims.φ (2 ^ ν) n), 0 < n ∧ ValidTables claims T := by
  have tables := claims.exists_valid (2 ^ (ν / 33)) (Nat.two_pow_pos _)
  rw [← pow_mul, Nat.div_mul_cancel dvd, Nat.log2_two_pow] at tables
  obtain ⟨n, T, pos, few, valid, sparse⟩ := tables
  exact ⟨n, T, pos, few, valid, sparse⟩

theorem Round.validTables_inNP {Γ : Type} [Context Γ] {n : Γ → ℕ} {T : ∀ γ, Tables K claims.φ (2 ^ logOrder γ) (n γ)}
    (hn : PolyAccessible n) (few : Logarithmic n) (hT : PolyAccessible T) : InNP fun γ => ValidTables claims (T γ) := by
  checkable [claims.valid_inNP hn few hT]

include claims in
/-- **A field over which equations reduce to a few claims admits halving reductions.** -/
theorem FewClaims.halvingReduction : Nonempty (HalvingReduction K) := by
  -- The claims of a batch cost `C k` equations however large the batch is, so we take batches much larger than `C`.
  obtain ⟨C, batched⟩ := exists_replacement claims
  obtain ⟨e, κ₀, ⟨R⟩⟩ := batched (8 * (claims.φ.length + 3) * C + 2) (Nat.succ_pos _)
  -- A program for sparse families has `D` steps for each batch. A step costs `(log k) ^ e`, so we take `k` larger.
  obtain ⟨D, plans⟩ := exists_plans K claims.φ
  obtain ⟨κ, large, packed⟩ := exists_packing_exponent κ₀ (8 * (claims.φ.length + 3) * (2 * D + 3)) e
  -- Then the new system has half the size, provided that the prover decomposes matrices with rank `N / k²`.
  obtain ⟨c, above, room⟩ := exists_room (max (4 ^ κ) claims.c) (Nat.succ_pos _) le_rfl packed
  obtain ⟨rank, places⟩ := max_le_iff.1 above.le
  exact ⟨{
    φ := claims.φ, κ, c
    Valid := fun _ _ => ValidTables claims
    Reduces := fun _ _ _ _ _ _ _ => R.Reduces room
    pos := ⟨Nat.zero_lt_of_lt large, Nat.zero_lt_of_lt above⟩
    exists_valid := fun ν dvd =>
      let ⟨n, T, pos, valid⟩ := exists_validTables claims dvd
      ⟨n, T, pos, valid.few.trans (Nat.mul_le_mul_right _ places), valid⟩
    valid_inNP := validTables_inNP claims
    checks := R.checks_reduces room
    sound := fun valid reduces => reduces.sound large.le valid
    complete := fun B =>
      let ⟨ν₀, ready⟩ := eventually_atTop.1 (Replacement.eventually_ready room plans B)
      ⟨ν₀, fun decomposes _ _ _ _ _ _ _ _ _ s hn hj hW hV hW' hV' hT hs =>
        (R.orAborts_reduces room decomposes large.le rank hn hj hW hV hW' hV' hT hs).mono
          fun γ found order _ valid sizes small =>
            let ⟨suitable, ready⟩ := ready _ order (s γ) valid sizes small
            found suitable valid.exists_lists ready valid⟩ }⟩

end RigidMatrices
