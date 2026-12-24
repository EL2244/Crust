import BlockCiphers.ShortWitnesses.KeysWithoutSampler.PublicLocksWithHeaders
import BlockCiphers.ShortWitnesses.KeysWithoutSampler.SecureHiddenPointLocks
import BlockCiphers.ShortWitnesses.Summation.HiddenPointBaseCase

/-! Proves `labelH`: pads that are pseudorandom for some distribution of keys give locks over every binary field,
with explicit bounds on their size and number of queries. Locks for a public point serve as the lowest level of the
locks for a partly hidden point. -/

open scoped Classical

section
noncomputable section

namespace Pke.Kdm.Pub

variable {lam h g : ℕ} {K : BinField h} {σ ρ J : Type} [Finite σ] [Finite ρ] [Fintype J] {A : Str}
  (P : Pub lam K σ (.of (A × (PointBits K σ ρ J g → Key lam)))) (ι : P.Q ↪ Fin g)

theorem leaf_small {S t : ℕ} (hP : P.Small g t) (ht : 1 ≤ t)
    (hS : S = (g + 1) * ((lam + 1) * g * Fintype.card J * len (σ ⊕ ρ → K) + 1)) :
    (P.leaf ι).Small S g (S * (len A + 1) * t) := by
  subst hS
  have card : Fintype.card (PointBits K σ ρ J g) = g * Fintype.card J * len (σ ⊕ ρ → K) := by
    simp only [Fintype.card_prod, Fintype.card_fin, card_idx, mul_assoc]
  have keys : len (PointBits K σ ρ J g → Key lam) = g * Fintype.card J * len (σ ⊕ ρ → K) * lam := by
    rw [len_fun, card, len_fun (ι := Fin lam), Fintype.card_fin, len_F2, mul_one]
  refine ⟨?_, ?_, hP.card_Q, ?_⟩
  · refine (len_prod.trans_le (Nat.add_le_add hP.len_T keys.le)).trans ?_
    ring_nf
    omega
  · refine ((Fintype.card_sum ..).trans_le (Nat.add_le_add hP.card_X card.le)).trans ?_
    ring_nf
    omega
  · have unmask : HasCirc (fun q : (P.leaf ι).T × (A × (PointBits K σ ρ J g → Key lam)) × (P.X.X → Key lam) =>
        ((q.2.1.1, q.2.2), q.1.2 + q.2.1.2)) (0 + (0 + 0 + len (PointBits K σ ρ J g → Key lam))) :=
      .prodMk (IsProj.hasCirc (by fun_prop)) (.add (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop)))
    have out : IsProj fun r : (A × (P.X.X → Key lam)) × (PointBits K σ ρ J g → Key lam) =>
        (r.1.1, Sum.elim r.1.2 r.2) := by fun_prop
    have inner : HasCirc (fun p : (P.leaf ι).T × ((P.leaf ι).X.X → F2) × (P.Q → K) =>
        P.op (p.1.1, fun a => p.2.1 (.inl a), p.2.2)) _ := hP.op_circ.comp_proj (by fun_prop)
    refine ((out.comp_circ unmask).comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk inner)).mono ?_
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [len_prod, keys]
    ring_nf
    omega

end Pke.Kdm.Pub
end
end

noncomputable section
namespace Pke.Kdm

/-- Size bounds for the lowest level, given a bound z on the key length, the size for a public point and
the number of terms. -/
theorem leaf_sizesH {z lam g j : ℕ} (L : ℕ) (two : 2 ≤ z) (key : lam ≤ z) (hg : g ≤ z) (hj : j ≤ z) :
    (lam + 1) * (lam + 1) ≤ z ^ 11 * (L + 1) ∧ g + ((lam + 1) * lam + g * (j * L) * lam) ≤ z ^ 11 * (L + 1) ∧
      (g + 1) * ((lam + 1) * g * j * L + 1) * ((lam + 1) * lam + 1) ≤ z ^ 11 * (L + 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> monomial_bound two

theorem labelH : LabelStatementH := by
  obtain ⟨c, pub⟩ := exists_pubH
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
  refine Hid.Leaves.labelsH (S₀ := z ^ 11 * (L + 1)) (g₀ := g₀) (fun J _ hJ => ?_) sec pos b sec.one_div_le
    (leaf_sizesH L two key hg₀ two).1 (Nat.one_le_pow _ _ (by omega))
    (le_trans (Nat.le_add_right ..) (leaf_sizesH L two key hg₀ two).2.1)
    (by rw [hg, ← pow_mul, ← pow_add]; exact pow (by linarith [Nat.zero_le (c * (h + 1))])) (by rwa [hL]) hM
  obtain ⟨-, payload, cost⟩ := leaf_sizesH L two key hg₀ (hJ.trans terms)
  obtain ⟨P, hP, secure⟩ := pub (.of (Hid.Word lam × (PointBits K σ ρ J g₀ → Key lam))) g₀ rfl (by
    simpa only [len_prod, len_fun (α := Key lam), len_fun (α := F2), Fintype.card_prod, Fintype.card_fin,
      Fintype.card_option, card_idx, len_F2, hL, mul_one] using payload.trans fits)
  obtain ⟨ι⟩ : Nonempty (P.Q ↪ Fin g₀) := Function.Embedding.nonempty_of_card_le (by simpa using hP.card_Q)
  have small := P.leaf_small ι hP sec.one_le rfl
  simp only [len_fun, Fintype.card_fin, Fintype.card_option, len_F2, hL, mul_one] at small
  exact ⟨P.leaf ι, small.mono ((Nat.le_mul_of_pos_right _ (by omega)).trans cost) le_rfl (Nat.mul_le_mul_right t cost),
    Coord.hasSides_mixed _, secure.leaf P ι⟩

end Pke.Kdm
