import FregeModP.OtherModuli
import FregeModP.UpperBounds
/-! # The systems for different primes are incomparable (Section 12.1) -/
noncomputable section
namespace FregeModP
open Filter Shared

/-- The formula `Count q N` has short refutations with MOD_q gates, and only long ones with MOD_p gates. -/
theorem not_simulates {p q : ℕ} (prime : p.Prime) (hq : 2 ≤ q) (coprime : ¬p ∣ q) (F : System p) {G : System q}
    (complete : G.Complete) : ¬F.Simulates G := by
  intro simulates
  obtain ⟨d, c, short⟩ := count_upper_bound q hq G complete
  obtain ⟨d', c', simulation⟩ := simulates d
  obtain ⟨γ, hγ, long⟩ := count_lower_bound p prime F d' q hq coprime
  let size (N : ℕ) := (N ^ c + c + N * (N ^ q + 2 * (N ^ q * N ^ q))) ^ c' + c'
  have outgrows (f : ℕ → ℕ) (hf : PolyBounded f) (e : ℝ) (he : 0 < e) :
      ∀ᶠ N : ℕ in atTop, (f N : ℝ) < 2 ^ (γ * (N : ℝ) ^ e) := by growth
  obtain ⟨N₀, large⟩ := eventually_atTop.1 <|
    long.and (outgrows size (by fun_prop) (ε p / (d' + 1)) (div_pos (ε_pos p) (by positivity)))
  obtain ⟨N, hN, indivisible⟩ : ∃ N ≥ N₀, ¬q ∣ N :=
    ⟨q * N₀ + 1, by nlinarith only [hq], by rw [Nat.dvd_add_right (dvd_mul_right ..), Nat.dvd_one]; omega⟩
  obtain ⟨lines, refutation, small⟩ := simulation _ _ _ (short N indivisible)
  grw [size_count] at small
  exact ((large N hN).1 indivisible lines refutation).not_gt ((Nat.cast_le.2 small).trans_lt (large N hN).2)

/-- **Neither of the two systems simulates the other.** -/
theorem incomparable : Incomparable := fun _ _ hp hq ne F G completeF completeG =>
  ⟨not_simulates hp hq.two_le (mt (Nat.prime_dvd_prime_iff_eq hp hq).1 ne) F completeG,
    not_simulates hq hp.two_le (mt (Nat.prime_dvd_prime_iff_eq hq hp).1 ne.symm) G completeF⟩

end FregeModP
