import ThreeXors.AnyPredicate.ToParities.KeyFromListDecoder

/-! # The reduction at one key length

At each large key length, if the key of a randomized predicate is hard to find, then sums of 60 d of the noisy parities
to which it projects are pseudorandom (`hidden_key_gives_sums`). A distinguisher would give a list decoder and hence the
key. The parameters are chosen in `exists_list_decoder_parameters`.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)

/-- Chooses the parameters of the list decoder and of the selection so that 2^(u + z) samples are enough, given a
distinguisher with advantage 1/4 for 2^(u + y) sums of c parities. Here w stands for ⌊u/(20 d)⌋, and b is the number of
values of the predicate's coin. -/
theorem exists_list_decoder_parameters {u k c w v y z b : ℕ} (ub : 100 ≤ u) (c3 : 3 * u + 3 ≤ (w + 1) * c)
    (c4 : (w + 1) * 2 * c ≤ 20 * u) (y1 : y ≤ 5 * w + 4) (y2 : 20 * w ≤ z) (y3 : z ≤ u) (vw : v * k + v ≤ w)
    (x1 : 4 * 2 ^ c ≤ 2 ^ w) (x2 : 2 ^ 14 * 15 * (4 * 8 ^ k) ≤ 2 ^ w) (x3 : 16 * b ^ 4 * 32 ^ k * 5 ≤ 2 ^ w)
    (x6 : 16 * c ≤ 2 ^ w) (x7 : 2 ^ 24 * u ≤ 2 ^ w) :
    ∃ ρ B R' M' M₁ n : ℕ, 0 < ρ ∧ 4 * 2 ^ (u + y) * 4 < ρ ^ c ∧
      128 * (2 ^ c * ρ ^ 2) * (2 ^ (u + y)) ^ 2 * 4 ^ 2 ≤ 4 ^ (4 * u) ∧
      1024 * (2 ^ c * ρ ^ 2) * (2 ^ v + 3) * 4 ^ 2 ≤ B ∧
      2 ^ 31 * (2 ^ (u + y)) ^ 4 * (2 ^ c * ρ ^ 2) ^ 4 * 2 ^ c * c * (4 * u) * 4 ^ 3 ≤ R' ∧
      B * (2 ^ (u + y) * c + c * ρ ^ 2 + 2 ^ 23 * 2 ^ u * (u + 2) * (2 ^ c * ρ ^ 2) ^ 4) ≤ M' ∧
      M' ≤ 2 ^ (20 * u) ∧ (ρ ^ 2) ^ c ≤ 2 ^ (20 * u) ∧ R' ≤ 2 ^ (20 * u) ∧ B * R' ≤ 2 ^ (22 * u) ∧
      M' * (2 ^ ((v + 3) * k) * (2 * u + (2 ^ v + 3))) ≤ M₁ ∧ M₁ + n ≤ 2 ^ (u + z) ∧
      16 * b ^ 4 * 2 ^ (u + (v + 3 + 1 + 1) * k) * (26 * u + (2 ^ v + 3)) ≤ n := by
  -- Take ρ = 2^(w + 1). Apart from the key length, each factor in the number of samples is a small power of 2^w.
  have wu : 2 ^ w ≤ 2 ^ u := Nat.pow_le_pow_right two_pos (by omega)
  have cc : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  have La3 : 2 ^ c * (2 ^ (w + 1)) ^ 2 ≤ (2 ^ w) ^ 3 :=
    calc _ = 4 * 2 ^ c * (2 ^ w) ^ 2 := by ring
      _ ≤ 2 ^ w * (2 ^ w) ^ 2 := Nat.mul_le_mul_right _ x1
      _ = _ := by ring
  have La : 2 ^ c * (2 ^ (w + 1)) ^ 2 ≤ 2 ^ u :=
    La3.trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
  have a : 2 ^ (u + y) ≤ 2 ^ u * (2 ^ w) ^ 5 * 16 :=
    (Nat.pow_le_pow_right two_pos (show u + y ≤ u + w * 5 + 4 by omega)).trans (le_of_eq (by ring))
  have v0 := Nat.two_pow_pos v
  have w0 := Nat.two_pow_pos w
  have vX : 2 ^ v ≤ 2 ^ w := Nat.pow_le_pow_right two_pos (le_trans (Nat.le_add_left _ _) vw)
  have vk : 2 ^ (v * k) ≤ 2 ^ w := Nat.pow_le_pow_right two_pos (le_trans (Nat.le_add_right _ _) vw)
  have z4 : 2 ^ v + 3 ≤ 4 * 2 ^ v := by omega
  have hz : (2 ^ v + 3) * 2 ^ ((v + 3) * k) ≤ 4 * 8 ^ k * 2 ^ w := by
    have e : 2 ^ ((v + 3) * k) = 2 ^ (v * k) * 8 ^ k := by
      rw [Nat.add_mul, pow_add, pow_mul 2 3 k, show 2 ^ 3 = 8 from rfl]
    have f := Nat.pow_le_pow_right two_pos vw
    rw [pow_add] at f
    rw [e]
    exact (Nat.mul_le_mul_right _ z4).trans (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (4 * 8 ^ k) f))
  have u26 : 26 * u ≤ 2 ^ w := le_trans (Nat.mul_le_mul_right _ (by decide)) x7
  have b1 : 2 * u + (2 ^ v + 3) ≤ 5 * 2 ^ w := by omega
  have b2 : 26 * u + (2 ^ v + 3) ≤ 5 * 2 ^ w := by omega
  have ht : 2 ^ 23 * (u + 2) ≤ 2 ^ w :=
    le_trans (Nat.mul_le_mul_left _ (show u + 2 ≤ 2 * u by omega)) (le_trans (le_of_eq (by ring)) x7)
  -- So the list decoder needs at most 2^(u + 19 w) samples.
  have hr := list_decoder_samples_le (U := 2 ^ u) w0 (Nat.two_pow_pos u) La3 a x6
    (Nat.mul_le_mul_right _ cc) ht hz b1 x2
  rw [← pow_mul 2 w 19, ← pow_add 2 u (w * 19)] at hr
  -- For the other conditions, powers of 2^u are good enough.
  have w1 : 1 ≤ w := Nat.pos_of_ne_zero fun e => by rw [e] at u26; omega
  have mm : 2 ^ (u + y) ≤ 2 ^ (2 * u) := Nat.pow_le_pow_right two_pos (by omega)
  have eu : 4 ≤ 2 ^ u := Nat.pow_le_pow_right two_pos (show 2 ≤ u by omega)
  have s7 : 128 ≤ 2 ^ u := Nat.pow_le_pow_right two_pos (show 7 ≤ u by omega)
  have s31 : 2 ^ 31 ≤ 2 ^ u := Nat.pow_le_pow_right two_pos (by omega)
  have u4 : 4 * u ≤ 2 ^ u := le_trans (by omega) (u26.trans wu)
  have cu2 : 2 ^ c ≤ 2 ^ u := le_trans (Nat.le_mul_of_pos_left _ (by decide)) (x1.trans wu)
  have B2 : 2 ^ 14 * (2 ^ c * (2 ^ (w + 1)) ^ 2) * (2 ^ v + 3) ≤ 2 ^ (2 * u) :=
    raise_exponent _ (mul_le_two_pow_add (mul_le_two_pow_add (le_refl (2 ^ 14)) La)
      (show 2 ^ v + 3 ≤ 2 ^ (2 + w) from absorb_factor 2 (c := 4) (by omega)))
  -- Take B as small as possible, R' = 2^(20 u), and 2^(u + 19 w) samples each for the list and for the selection.
  refine ⟨2 ^ (w + 1), 2 ^ 14 * (2 ^ c * (2 ^ (w + 1)) ^ 2) * (2 ^ v + 3), 2 ^ (20 * u), _, 2 ^ (u + w * 19),
    2 ^ (u + w * 19), Nat.two_pow_pos _, ?_, ?_, ?_, ?_,
    le_rfl, ?_, ?_, le_rfl, raise_exponent _ (mul_le_two_pow_add B2 le_rfl), hr, ?_, ?_⟩
  · rw [← pow_mul]
    have h1 : 4 * 2 ^ (u + y) * 4 ≤ 2 ^ (2 + 2 * u + 2) :=
      mul_le_two_pow_add (mul_le_two_pow_add (le_refl (2 ^ 2)) mm) (le_refl (2 ^ 2))
    exact lt_of_le_of_lt h1
      (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right two_pos c3))
  · calc _ ≤ 2 ^ u * 2 ^ u * (2 ^ (2 * u)) ^ 2 * (2 ^ u) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul s7 La) (Nat.pow_le_pow_left mm 2)) (Nat.pow_le_pow_left eu 2)
      _ = 2 ^ (2 * (4 * u)) := by ring
      _ = _ := pow_mul 2 2 (4 * u)
  · generalize 2 ^ c * (2 ^ (w + 1)) ^ 2 = q
    generalize 2 ^ v + 3 = p
    exact le_of_eq (by ring)
  · calc _ ≤ 2 ^ u * (2 ^ (2 * u)) ^ 4 * (2 ^ u) ^ 4 * 2 ^ u * 2 ^ u * 2 ^ u * (2 ^ u) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul s31 (Nat.pow_le_pow_left mm 4))
            (Nat.pow_le_pow_left La 4)) cu2) (cc.trans cu2)) u4) (Nat.pow_le_pow_left eu 3)
      _ = 2 ^ (19 * u) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)))
      (hr.trans (Nat.pow_le_pow_right two_pos (by omega)))
  · rw [← pow_mul, ← pow_mul, ← mul_assoc]; exact Nat.pow_le_pow_right two_pos c4
  · exact le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_right two_pos (show u + w * 19 + 1 ≤ u + z by omega))
  · have e : 2 ^ (u + (v + 3 + 1 + 1) * k) = 2 ^ u * (2 ^ (v * k) * 32 ^ k) := by
      rw [show v + 3 + 1 + 1 = v + 5 from rfl, Nat.add_mul, pow_add, pow_add, pow_mul 2 5 k, show 2 ^ 5 = 32 from rfl]
    rw [e]
    calc _ ≤ 16 * b ^ 4 * (2 ^ u * (2 ^ w * 32 ^ k)) * (5 * 2 ^ w) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ vk))) b2
      _ = 16 * b ^ 4 * 32 ^ k * 5 * (2 ^ u * 2 ^ w * 2 ^ w) := by generalize 32 ^ k = q; ring
      _ ≤ 2 ^ w * (2 ^ u * 2 ^ w * 2 ^ w) := Nat.mul_le_mul_right _ x3
      _ = 2 ^ (u + w * 3) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)

/-- A distinguisher gives a list decoder, and that gives the key, with the parameters of
`exists_list_decoder_parameters`. -/
theorem hidden_key_gives_sums (hl : DistinguisherGivesList) (hb : ListDecoderGivesKey) : HiddenKeyGivesSums := by
  obtain ⟨C, hl⟩ := hl
  obtain ⟨c, hb⟩ := hb
  refine ⟨21 * C + 1 + c, fun k r d T T' N _ _ _ _ _ _ P e g ν hd rd pj => ?_⟩
  -- Take u so large that 2^w, for w = ⌊u/(20 d)⌋, exceeds all the constants.
  obtain ⟨Z, z1, z2, z3, z6, z7⟩ : ∃ Z, 4 * 2 ^ (60 * d) ≤ Z ∧ 2 ^ 14 * 15 * (4 * 8 ^ k) ≤ Z ∧
      16 * Nat.card T ^ 4 * 32 ^ k * 5 ≤ Z ∧ 16 * (60 * d) ≤ Z ∧ 2 ^ 24 ≤ Z :=
    (show ∀ a b c d e : ℕ, ∃ Z, a ≤ Z ∧ b ≤ Z ∧ c ≤ Z ∧ d ≤ Z ∧ e ≤ Z from fun a b c d e =>
      ⟨a + b + c + d + e, by omega, by omega, by omega, by omega, by omega⟩) _ _ _ _ _
  refine ⟨20 * d * (600 + Z * (2 * (20 * d)) ^ 6) + (200 * d + k + 100), fun u hu i I => ?_⟩
  have rm := FewSamples.sixth_power_le_two_pow (u := u) (d := 20 * d) (C := Z) (Nat.mul_pos (by decide) hd)
    (le_trans (Nat.le_add_right _ _) hu)
  have ub : 200 * d + k + 100 ≤ u := le_trans (Nat.le_add_left _ _) hu
  clear hu
  have rk : r + 1 ≤ k := by
    have := Fintype.card_le_of_injective e e.injective
    rwa [Fintype.card_fin, Fintype.card_fin] at this
  have u0 : 0 < u := lt_of_lt_of_le (Nat.succ_pos _) ub
  have ZX : Z ≤ 2 ^ (u / (20 * d)) := le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos u0)) rm
  have x7 : 2 ^ 24 * u ≤ 2 ^ (u / (20 * d)) := le_trans (Nat.mul_le_mul z7 (Nat.le_self_pow (by decide) _)) rm
  -- Compare w with the other exponents.
  have w1 : u < 20 * d * (u / (20 * d) + 1) := Nat.lt_mul_div_succ u (Nat.mul_pos (by decide) hd)
  have w2 : u / (20 * d) * (20 * d) ≤ u := Nat.div_mul_le_self _ _
  have y1 : u / (4 * d) < 5 * (u / (20 * d) + 1) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide) hd)).2 (lt_of_lt_of_eq w1 (by ring))
  have y2 : 20 * (u / (20 * d)) ≤ u / d := (Nat.le_div_iff_mul_le hd).2 (le_of_eq_of_le (by ring) w2)
  have y3 : u / d ≤ u := Nat.div_le_self _ _
  have vw : u / (20 * d * (k + 1)) * k + u / (20 * d * (k + 1)) ≤ u / (20 * d) := by
    rw [← Nat.div_div_eq_div_mul, ← Nat.mul_succ]; exact Nat.div_mul_le_self _ _
  have ar : ∀ w y z v vk : ℕ,
      u < 20 * d * (w + 1) → w * (20 * d) ≤ u → y < 5 * (w + 1) → 20 * w ≤ z → z ≤ u → vk + v ≤ w →
      100 ≤ u ∧ k ≤ u ∧ 3 * u + 3 ≤ (w + 1) * (60 * d) ∧ (w + 1) * 2 * (60 * d) ≤ 20 * u ∧ y ≤ 5 * w + 4 ∧ v + 3 ≤ u ∧
        u + z ≤ 2 * u ∧ u ≤ 20 * u ∧ r + 1 ≤ 20 * u ∧ 60 * d ≤ 20 * u ∧ 0 < 4 * u := by
    intro w y z v vk a b c f f' f''
    have e1 : (w + 1) * (60 * d) = 3 * (20 * d * (w + 1)) := by ring
    have e2 : (w + 1) * 2 * (60 * d) = 6 * (w * (20 * d)) + 120 * d := by ring
    rw [e1, e2]
    clear e1 e2 z1 z2 z3 z6 z7 rm ZX x7 w1 w2 y1 y2 y3 vw I
    generalize 20 * d * (w + 1) = p at *
    generalize w * (20 * d) = q at *
    omega
  -- Choose the parameters.
  obtain ⟨a1, a2, a5, a6, a7, a8, a9, g1, g2, g3, g4⟩ := ar _ _ _ _ _ w1 w2 y1 y2 y3 vw
  obtain ⟨ρ, B, R', M', M₁, n, ρ0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ :=
    exists_list_decoder_parameters a1 a5 a6 a7 y2 y3 vw (z1.trans ZX) (z2.trans ZX) (z3.trans ZX) (z6.trans ZX) x7
  -- If the sums were not pseudorandom, there would be a list decoder F.
  by_contra far
  have m0 := Nat.two_pow_pos (u + u / (4 * d))
  have c0 : 0 < 60 * d := Nat.mul_pos (by decide) hd
  generalize 2 ^ (u + u / (4 * d)) = m at *
  generalize u / (20 * d * (k + 1)) = v at *
  have f4 : (0 : ℝ) < 4 := by norm_num
  obtain ⟨D, i1, i2, F, hF, ok⟩ := hl u r (60 * d) m _ ρ (4 * u) B R' M' (2 ^ v + 3) (2 ^ i)
    (20 * u) N ν (1 / 4) c0 m0 g4 (by norm_num) ρ0 (Nat.succ_pos _)
    (by rw [one_div_mul_eq_div, lt_div_iff₀ f4]; exact_mod_cast n1)
    (by rw [one_div_pow, one_div_mul_eq_div, le_div_iff₀ (pow_pos f4 _)]; exact_mod_cast n2) le_rfl
    (by rw [one_div_pow, mul_one_div, le_div_iff₀ (pow_pos f4 _)]; exact_mod_cast n3)
    (by rw [one_div_pow, mul_one_div, le_div_iff₀ (pow_pos f4 _)]; exact_mod_cast n4) n5 g1 g2 g3 n6 n7 n8 far
  -- It has polynomial size.
  have sz : (2 ^ i + 1) * 2 ^ (C * (20 * u) + C) ≤ 2 ^ (i + (21 * C + 1) * u) := by
    have a : 2 ^ i + 1 ≤ 2 ^ (i + 1) := le_trans (Nat.add_le_add_left (Nat.two_pow_pos i) _) (le_of_eq (by ring))
    refine (mul_le_two_pow_add a le_rfl).trans (Nat.pow_le_pow_right two_pos ?_)
    have b : C ≤ C * u := Nat.le_mul_of_pos_right _ u0
    have e1 : (21 * C + 1) * u = 21 * (C * u) + u := by ring
    have e2 : C * (20 * u) = 20 * (C * u) := by ring
    rw [e1, e2]
    exact (show ∀ p : ℕ, C ≤ p → 0 < u → i + 1 + (20 * p + C) ≤ i + (21 * p + u) from fun p _ _ => by omega) _ b u0
  -- So the key could be found.
  refine hb u k r v _ M₁ M' n (i + (21 * C + 1) * u) T T' N (Fin B × Fin R') P e g ν rd pj a8 a2
    (Nat.pow_le_pow_right two_pos a9) (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact n9) n10 n11
    n12 ⟨D, i1, i2, F, fun c => (hF c).mono sz, ok⟩ ?_
  rw [add_assoc, ← Nat.add_mul]
  exact I

end NoisyPredicate
