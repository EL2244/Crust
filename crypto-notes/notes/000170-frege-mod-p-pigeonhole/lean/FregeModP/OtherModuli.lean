import FregeModP.LowerBounds
import FregeModP.OtherModuli.Partitions
import FregeModP.OtherModuli.Tseitin
/-!
# Counting modulo another number (Section 12)

A bijection whose surplus is nonzero modulo `q` would falsify the basic facts about counting modulo `q`. If `p` does
not divide `q`, the surplus a p^s can be given any residue, and so these facts are hard to prove as well.
-/
noncomputable section
namespace FregeModP
open ProofSystems Filter Real
variable {p q : ℕ}

/-- Since `p` is invertible modulo `q`, the surplus can have any residue. -/
theorem exists_surplus (prime : p.Prime) (hq : 0 < q) (coprime : ¬p ∣ q) (s : ℕ) (b : ZMod q) :
    ∃ a ∈ Set.Icc 1 q, (a * p ^ s : ZMod q) = b := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨u, inverse⟩ := (((ZMod.isUnit_iff_coprime p q).2 (prime.coprime_iff_not_dvd.2 coprime)).pow s).exists_left_inv
  have small := (-(b * u)).val_lt
  exact ⟨q - (-(b * u)).val, ⟨by omega, by omega⟩, by simp [Nat.cast_sub small.le, mul_assoc, inverse]⟩

/-- Corollary 11.2 for a board with at most N/r rows and a surplus of a given residue `b`. -/
theorem bound_of_residue (prime : p.Prime) (F : System p) (d : ℕ) (hq : 0 < q) (coprime : ¬p ∣ q) {r k : ℕ} (hr : 0 < r)
    (hk : 0 < k) : ∃ γ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ b : ZMod q, ∃ m n : ℕ, n ≤ m ∧ m * r ≤ N ∧ (m - n : ZMod q) = b ∧
      ∀ {V : Type} {Φ : CNF V} {x : Matching m n → V → Bool},
        LocallyTrue k x Φ → F.NeedsSize Φ d (2 ^ (γ * (N : ℝ) ^ (ε p / (d + 1)))) := by
  obtain ⟨γ, hγ, bound⟩ := asymptotic_bound p prime F d q hq (2 * k) (by omega)
  have he : 0 < ε p / (d + 1) := div_pos (ε_pos p) (by positivity)
  refine ⟨γ / (4 * r) ^ (ε p / (d + 1)), by positivity, ?_⟩
  -- Take n = N/(2r) holes.
  have holes : Tendsto (· / (2 * r)) atTop atTop := by growth
  filter_upwards [holes.eventually bound, holes.eventually (isGreatest_doublings p hq),
    holes.eventually (eventually_ge_atTop 1)] with N bound ⟨_, fits, _⟩ positive b
  have below := Nat.div_mul_le_self N (2 * r)
  have above := Nat.lt_mul_div_succ N (show 0 < 2 * r by omega)
  generalize N / (2 * r) = n at *
  generalize doublings p q n = s at *
  obtain ⟨a, ha, residue⟩ := exists_surplus prime hq coprime s b
  have surplus : a * p ^ s ≤ n := calc
    _ ≤ 7 * q * (p + 2) ^ s := Nat.mul_le_mul (by have := ha.2; omega) (Nat.pow_le_pow_left (by omega) s)
    _ ≤ n := (Nat.le_self_pow (by omega) _).trans fits
  refine ⟨n + a * p ^ s, n, by omega, by nlinarith only [surplus, below], by simpa using residue, fun h => ?_⟩
  exact (bound a ha _ _ h.interprets).mono <| two_rpow_le_of_le_mul hγ.le he.le (by positivity) le_rfl N.cast_nonneg
    (by norm_cast; nlinarith only [above, positive])

/-- **Theorem 12.1.** -/
theorem count_lower_bound : CountLowerBound := by
  intro p prime F d q hq coprime
  obtain ⟨γ, hγ, bound⟩ := bound_of_residue (r := q) prime F d (by omega) coprime (by omega) one_pos
  refine ⟨γ, hγ, bound.mono fun N bound _ => ?_⟩
  obtain ⟨m, n, more, room, residue, hard⟩ := bound N
  -- The board owns m + n (q - 1) points, and the number of the others is divisible by q.
  obtain ⟨rest, total⟩ : ∃ rest, m + n * (q - 1) + rest = N := Nat.le.dest <| by
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith only [more, room]
  obtain ⟨k, rfl⟩ : q ∣ rest := (ZMod.natCast_eq_zero_iff ..).1 <| by
    rw [← total] at residue
    push_cast [Nat.cast_sub (show 1 ≤ q by omega), ZMod.natCast_self] at residue
    linear_combination -residue
  obtain ⟨x, locallyTrue⟩ := locallyTrue_count (q := q) (k := k) (by omega) (mul_comm q k ▸ total)
  exact hard locallyTrue

/-- **Theorem 12.2.** -/
theorem tseitin_lower_bound : TseitinLowerBound := by
  intro p prime F d q hq coprime
  obtain ⟨γ, hγ, bound⟩ := bound_of_residue prime F d (by omega) coprime one_pos two_pos
  refine ⟨γ, hγ, bound.mono ?_⟩
  rintro N bound V E _ _ G connected minor w Φ ⟨code, charge, clauses, -, union, incident, meaning⟩
  obtain ⟨m, n, more, room, residue, hard⟩ := bound (∑ z, charge z)
  obtain ⟨y, flows⟩ := exists_meetsLocally connected minor (by omega) (by omega) residue
  refine hard (flows.locallyTrue Prod.fst (fun a f => code f a.2) fun C hC => ?_)
  obtain ⟨z, hC⟩ := (union C).1 hC
  exact ⟨z, incident z C hC, fun y flow => (meaning z _).2 ⟨y, fun _ _ _ => rfl, flow⟩ C hC⟩

/-- **Theorem 12.2 for the usual Tseitin formula**, in which the variable of an edge is its flow modulo 2. -/
theorem parity_tseitin_lower_bound : ParityTseitinLowerBound := by
  intro p prime odd F d
  obtain ⟨γ, hγ, bound⟩ := bound_of_residue prime F d two_pos
    (fun h => odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).1 h)) one_pos two_pos
  refine ⟨γ, hγ, bound.mono fun N bound V E _ _ _ G connected minor charge _ => ?_⟩
  obtain ⟨m, n, more, room, residue, hard⟩ := bound (∑ z, charge z)
  obtain ⟨y, flows⟩ := exists_meetsLocally connected minor (by omega) (by omega) residue
  exact hard (flows.locallyTrue id (fun _ f => f = 1) fun C => parity_clauses)

end FregeModP
