import BlockCiphers.ShortWitnesses.KeysWithoutSampler.LocksFromPads

/-! Two strings are encrypted, using only keys, under the value of a polynomial at a partly hidden point
(`labelStatement`). The proof builds this two-outcome ciphertext (`lock`) with the construction for a public point
as its lowest level, and bounds its size. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

/-- Size bounds for the lowest level, given a bound z on the key length, the size for a public point and
the number of terms. -/
private theorem leaf_sizes {z lam g j : ℕ} (L : ℕ) (two : 2 ≤ z) (key : lam ≤ z) (hg : g ≤ z) (hj : j ≤ z) :
    (lam + 1) * (lam + 1) ≤ z ^ 11 * (L + 1) ∧ g + ((lam + 1) * lam + g * (j * L) * lam) ≤ z ^ 11 * (L + 1) ∧
      (g + 1) * ((lam + 1) * g * j * L + 1) * ((lam + 1) * lam + 1) ≤ z ^ 11 * (L + 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> monomial_bound two

theorem labelStatement : LabelStatement := by
  obtain ⟨c, pub⟩ := exists_pub
  refine ⟨22 * c + 105, fun {lam s M t h ε} sec pos K σ ρ _ _ A φ g S hg hS hM => ?_⟩
  obtain ⟨lam_lt, -, four⟩ := sec.le_mul_two_pow pos
  have b := sec.bound pos
  have nonneg := sec.nonneg
  specialize pub sec pos K φ σ h le_rfl
  generalize lam * 2 ^ h = n at *
  obtain ⟨L, hL⟩ : ∃ L, len (σ ⊕ ρ → K) = L := ⟨_, rfl⟩
  have pow {k l : ℕ} (hkl : k ≤ l) : n ^ k ≤ n ^ l := Nat.pow_le_pow_right (by omega) hkl
  -- z is a bound on the key length, the number of terms and the size g₀ for a public point
  set g₀ := n ^ (c * (h + 1))
  obtain ⟨z, hz⟩ : ∃ z, z = n ^ ((c + 3) * (h + 1)) := ⟨_, rfl⟩
  have hg₀ : g₀ ≤ z := hz ▸ pow (by gcongr; omega)
  have terms : (n ^ 3) ^ h ≤ z := by rw [hz, ← pow_mul]; exact pow (by gcongr <;> omega)
  have hn : n ≤ z := hz ▸ Nat.le_self_pow (Nat.mul_ne_zero (by omega) (by omega)) n
  have key : lam ≤ z := by omega
  have two : 2 ≤ z := by omega
  have sum : len A + L + 2 + n ≤ (len A + L + 2) * n := Nat.add_le_mul (by omega) (by omega)
  have total : 12 + 27 * h + 11 * ((c + 3) * (h + 1)) ≤ (22 * c + 105) * h := by
    have : c ≤ c * h := Nat.le_mul_of_pos_right _ pos
    linarith
  have size : (len A + L + lam) ^ 12 * ((n ^ 3) ^ (9 * h) * (z ^ 11 * (L + 1))) * t ≤ S := calc
    _ ≤ ((len A + L + 2) * n) ^ 12 * ((n ^ 3) ^ (9 * h) * (z ^ 11 * (len A + L + 2))) * t := by
      gcongr <;> omega
    _ = (len A + L + 2) ^ 13 * n ^ (12 + 27 * h + 11 * ((c + 3) * (h + 1))) * t := by rw [hz]; ring
    _ ≤ _ := by
      rw [hS, hg, hL]
      exact Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (pow total))
  have fits : z ^ 11 * (L + 1) ≤ M := by
    refine le_trans ?_ (size.trans hM)
    have := sec.two_le
    have := sec.one_le
    calc _ = 1 ^ 12 * (1 ^ (9 * h) * (z ^ 11 * (L + 1))) * 1 := by simp
      _ ≤ _ := by gcongr <;> first | omega | exact one_le_two.trans b.two_le
  refine Hid.Leaves.labels (S₀ := z ^ 11 * (L + 1)) (g₀ := g₀) (fun J _ hJ => ?_) sec pos b sec.one_div_le
    (leaf_sizes L two key hg₀ two).1 (Nat.one_le_pow _ _ (by omega))
    (le_trans (Nat.le_add_right ..) (leaf_sizes L two key hg₀ two).2.1)
    (by rw [hg, ← pow_mul, ← pow_add]; exact pow (by linarith [Nat.zero_le (c * (h + 1))])) (by rwa [hL]) hM
  obtain ⟨-, payload, cost⟩ := leaf_sizes L two key hg₀ (hJ.trans terms)
  obtain ⟨P, hP, secure⟩ := pub (.of (Hid.Word lam × (PointBits K σ ρ J g₀ → Key lam))) g₀ rfl (by
    simpa only [len_prod, len_fun (α := Key lam), len_fun (α := F2), Fintype.card_prod, Fintype.card_fin,
      Fintype.card_option, card_idx, len_F2, hL, mul_one] using payload.trans fits)
  obtain ⟨ι⟩ : Nonempty (P.Q ↪ Fin g₀) := Function.Embedding.nonempty_of_card_le (by simpa using hP.card_Q)
  have small := P.leaf_small ι hP sec.one_le rfl
  simp only [len_fun, Fintype.card_fin, Fintype.card_option, len_F2, hL, mul_one] at small
  exact ⟨P.leaf ι, small.mono ((Nat.le_mul_of_pos_right _ (by omega)).trans cost) le_rfl (Nat.mul_le_mul_right t cost),
    Coord.hasSides_mixed _, secure.leaf P ι⟩

end Pke.Kdm
