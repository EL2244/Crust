import ThreeXors.AnyPredicate.DistinctPositions.DistinguisherFromKeyRecovery
import ThreeXors.AnyPredicate.DistinctPositions.ReductionAtOneLength
import ThreeXors.AnyPredicate.DistinctPositions.TranslatingAssumptions
import ThreeXors.AnyPredicate.ToParities.ListDecoderFromDistinguisher
import ThreeXors.AnyPredicate.ToParities.ParitiesFromSamples
import ThreeXors.AnyPredicate.ToParities.PolynomialAndSubexponentialCases
import ThreeXors.AnyPredicate.ToParities.ReductionAtOneLength

/-! # From distinct positions to noisy parities

Whatever follows from the pseudorandomness of any noisy parity also follows from each of three assumptions on tuples of
distinct positions, at polynomial stretch (`reduces_to_noisy_parities`). The first is that a predicate is one-way. The
others are that a randomized predicate with non-constant mean hides the key, or that its outputs look uniform.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace DistinctPositions
open Pke KeySearch Finset Classical NoisyPredicate
open AnyPredicate (Hyperedge)

/-- A parity of at least one bit, with noise of rate below 1/2, has non-constant mean. -/
theorem noisy_parity_reads {K : ℕ} {N : Type} [Finite N] [Nonempty N] {ν : N → F2} (K0 : 0 < K)
    (l : ((unif N).pr fun n => ν n = 1) < 1 / 2) : Reads (par K ν) := by
  obtain ⟨r, rfl⟩ : ∃ r, K = r + 1 := ⟨K - 1, by omega⟩
  have n := Law.pr_not (unif N) fun n => ν n = 1
  have n1 (v : F2) : (1 + v = 1) = ¬v = 1 := by rcases F2.eq_zero_or_one v with rfl | rfl <;> decide
  have p : ∑ i, (0 : V (r + 1)) i = 0 := sum_eq_zero fun _ _ => rfl
  have q : ∑ i, (Fin.cons 1 0 : V (r + 1)) i = 1 := by
    rw [Fin.sum_univ_succ]
    exact (congrArg (fun s : F2 => 1 + s)
      (sum_eq_zero (s := univ) (f := fun _ : Fin r => (0 : F2)) fun _ _ => rfl)).trans (add_zero _)
  refine ⟨0, Fin.cons 1 0, fun e => ?_⟩
  unfold mean par at e
  simp only [p, q, zero_add, n1] at e
  linarith

/-- An assumption T under which the key is hard to find with distinct positions gives whatever noisy parities give. By
`parity_hides_key_of_distinct` some noisy parity with independent positions hides its key, and so by
`hidden_key_gives_sums` a longer one is pseudorandom. -/
theorem from_of_hardToFindDistinct {A X : Prop}
    (S : ∀ k d a b, 0 < d → 2 * a < b → ThreeXors.InBothCases A X (NoisyParity.ParitiesPseudorandom k d a b))
    {k b d e c N₀ : ℕ} {P : V k → Fin (b + 1) → F2} (rd : Reads P) (hd : 0 < d) {T : ℕ → ℕ → Prop}
    (h : ∀ w ≥ N₀, ∀ i, ∀ [Nonempty (DistinctTuple (w + k) k)], T (2 ^ (w + k)) (2 ^ (i + c * w)) →
      KeyHardToFindDistinct P (w + k) (2 ^ (w + w / d)) (2 ^ i) (1 - 1 / 2 ^ ((w + k) * e))) : From A X T := by
  -- Some noisy parity with independent positions hides its key.
  obtain ⟨K, N, _, _, ν, C₁, w₀, K0, lt, f1⟩ := parity_hides_key_of_distinct P rd hd e
  -- Treat it as a randomized predicate, which gives a longer noisy parity that is pseudorandom.
  obtain ⟨r, em, T', N', _, _, _, _, g, ν', pj, lt'⟩ := fourSt K N _ (noisy_parity_reads K0 lt)
  obtain ⟨C₂, f2⟩ := hidden_key_gives_sums listSt (list_decoder_gives_key projSt pickSt)
  obtain ⟨w₁, f2⟩ := f2 K r (2 * d) N T' N' _ em g ν' (by omega) (noisy_parity_reads K0 lt) pj
  obtain ⟨a', b', ab, fl⟩ := sums_are_parities (r + 1) (60 * (2 * d)) N' ν' lt'
  have t := S (60 * (2 * d) * (r + 1)) (4 * (2 * d)) a' (b' + 1) (by omega) (by omega)
  -- Chain the reductions at each large length, with a polynomial loss in size.
  have go (L : ℕ → ℕ → Prop) (M : ℕ)
      (up : ∀ w ≥ M, ∀ j, L w j → ∃ i, j ≤ i ∧ T (2 ^ (w + k)) (2 ^ (i + (C₂ + C₁ + c) * w))) :
      NoisyParity.ParitiesPseudorandom (60 * (2 * d) * (r + 1)) (4 * (2 * d)) a' (b' + 1) L := by
    refine ⟨N₀ + w₀ + w₁ + M, fun w hw j hj => ?_⟩
    obtain ⟨i, ji, up⟩ := up w (by omega) j hj
    haveI : Nonempty (DistinctTuple (w + k) k) := nonempty_distinctTuple (Nat.le_add_left _ _)
    rw [Nat.add_mul, Nat.add_mul, ← Nat.add_assoc, ← Nat.add_assoc] at up
    exact fools_of_samplesPseudorandom (Pseudorandom.mono
      (fl w _ _ _ (f2 w (by omega) i (f1 w (by omega) _ (h w (by omega) _ up))))
      (Nat.pow_le_pow_right two_pos ji) le_rfl)
  generalize C₂ + C₁ + c = C at go
  refine ⟨fun H => t.1 fun j => ?_, fun H => t.1 fun j => ?_, fun s s0 ⟨M, H⟩ => t.2 (2 * s) (by omega) ?_⟩
  -- The polynomial case, from hardness at all large lengths.
  · obtain ⟨M, H⟩ := H (j + C)
    refine go _ M fun w hw i hi => ⟨j * w + k * (j + C), le_trans hi (Nat.le_add_right _ _), ?_⟩
    have e : j * w + k * (j + C) + C * w = (w + k) * (j + C) := by ring
    rw [e, pow_mul]
    exact H _ (le_two_pow_of_le (by omega))
  -- The polynomial case, from hardness at powers of two.
  · obtain ⟨M, H⟩ := H (j + C)
    refine go _ M fun w hw i hi => ⟨i, le_rfl, H _ (by omega) _ ?_⟩
    show _ ≤ (j + C) * (w + k)
    rw [Nat.mul_add, Nat.add_mul]
    exact le_trans (Nat.add_le_add_right hi _) (Nat.le_add_right _ _)
  -- The subexponential case.
  · obtain ⟨M', up⟩ := AnyPredicate.subexponential_absorbs_polynomial C s s0
    exact go _ (M + M') fun w hw i hi => ⟨i, le_rfl, H _ (by omega) _
      (le_trans (up w (by omega) i hi) (Nat.pow_le_pow_right two_pos (Nat.div_le_div_right (Nat.le_add_right _ _))))⟩

/-- Each of the three assumptions makes the key hard to find, so `from_of_hardToFindDistinct` applies. -/
theorem reduces_to_noisy_parities : ParitiesSuffice := fun A X S m ⟨d, N, hd, lg⟩ => by
  -- Polynomial stretch gives enough samples.
  have big (k w : ℕ) (hw : N ≤ w) : 2 ^ (w + w / d) ≤ m (2 ^ (w + k)) := by
    refine (Nat.pow_le_pow_iff_left hd.ne').1 (le_trans ?_ (lg _ (le_two_pow_of_le (by omega))))
    have := Nat.div_mul_le_self w d
    rw [← pow_mul, ← pow_mul, Nat.add_mul, Nat.mul_add, Nat.add_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
  refine ⟨fun k e Q => ?_, fun k b P v => ?_⟩
  -- One-wayness. If the predicate is constant, then the assumption is false.
  · by_cases v : ∃ z z', Q z ≠ Q z'
    · have q : (fun (z : V k) (t : Fin (0 + 1)) => (show F2 from Q z) + nz 0 0 t) = fun z _ => Q z :=
        funext fun z => funext fun t => (congrArg _ (ite_eq_right (Nat.not_lt_zero _))).trans (add_zero _)
      refine from_of_hardToFindDistinct S (c := 0) (e := e) (N₀ := N)
        ((congrArg Reads q).mp (reads_add_noise (a := 0) (b := 0) (by decide) Q v)) hd fun w hw i _ H => ?_
      rw [zero_mul, add_zero] at H
      exact (hardToFindDistinct_of_oneWay (big k w hw) Q H).2
    · have no (w s : ℕ) (H : OneWay Q m e (2 ^ (w + k)) s) : False :=
        haveI : Nonempty (DistinctTuple (w + k) k) := nonempty_distinctTuple (Nat.le_add_left _ _)
        v (hardToFindDistinct_of_oneWay (M := 0) (Nat.zero_le _) Q H).1
      exact ⟨fun H => let ⟨M, H⟩ := H 0; (no M _ (H _ (le_two_pow_of_le (Nat.le_add_right _ _)))).elim,
        fun H => let ⟨M, H⟩ := H 0; (no M _ (H _ (Nat.le_add_right _ _) 0 (Nat.zero_le _))).elim,
        fun _ _ ⟨M, H⟩ => (no M _ (H _ (Nat.le_add_right _ _) 0 (Nat.zero_le _))).elim⟩
  -- A predicate whose distribution varies has a coin with at least one value.
  rcases b with _ | b
  · obtain ⟨z, z', n⟩ := v
    exact absurd (congrArg (ThreeXors.prob (List.finRange 0)) (funext fun c : Fin 0 => c.elim0)) n
  refine ⟨fun e => from_of_hardToFindDistinct S (c := 0) (e := e) (N₀ := N) (reads_of_varies v) hd
    fun w hw i _ H => ?_, ?_⟩
  -- The search assumption.
  · rw [zero_mul, add_zero] at H
    exact hardToFindDistinct_of_keyHidden (big k w hw) P H
  -- The decision assumption. It makes circuits miss the key with probability 1/8, which is at least 1/n.
  · obtain ⟨c, ht⟩ := pseudorandomness_hides_key_distinct
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 ^ (4 * k + 14) * Nat.card (Fin (b + 1)) ^ 4 := ⟨_, rfl⟩
    refine from_of_hardToFindDistinct S (c := 3 * c + 1) (e := 1) (N₀ := N + (Z + k) * d + 4 * k + 7)
      (reads_of_varies v) hd fun w hw i _ H B hB => ?_
    have z1 : Z + k ≤ w / d := (Nat.le_div_iff_mul_le hd).2 (by omega)
    have z3 : w / d ≤ w := Nat.div_le_self _ _
    have sz : 2 ^ i + 2 ^ (c * (2 * w) + c) ≤ 2 ^ (i + (3 * c + 1) * w) := by
      have b1 : c ≤ c * w := Nat.le_mul_of_pos_right _ (by omega)
      have e1 : (3 * c + 1) * w = 3 * (c * w) + w := by ring
      have e2 : c * (2 * w) = 2 * (c * w) := by ring
      rw [e1, e2]
      exact add_le_larger_two_pow le_rfl le_rfl
    refine (ht (w + k) k _ _ (2 * w) _ P (reads_of_varies v) (by omega) (by omega)
      (Nat.pow_le_pow_right two_pos (by omega))
      (by rw [← hZ]; exact raise_exponent _ (mul_le_two_pow_add (le_two_pow_of_le le_rfl) le_rfl))
      (fun D hD => pseudorandomDistinct_of_looksUniform (big k w (by omega)) P H D (hD.mono sz)) B hB).trans ?_
    have := two_pow_ratio_le_two_pow_ratio (a := 0) (b := (w + k) * 1) (c := 0) (d := 3) (by omega)
    rw [pow_zero] at this
    linarith

end DistinctPositions
