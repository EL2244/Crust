import ThreeXors.AnyPredicate.NoisyParities.FewerSamples
import ThreeXors.AnyPredicate.NoisyParities.FromWordsToBits
import ThreeXors.ThreeObjects.MatrixAndFunction.ComposingLocalGenerators

/-! # Composing a noisy generator with itself

Repeated composition gives a pseudorandom table in which each entry is a sum of products of lookups, except with small
probability (`chainSt`). Each level lengthens the address by a factor of about 1 + 1/d, until it has the required
length, and shortens the words by a constant factor.

This belongs to step 3 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open Pke.LocalGenerators (lenAt lenAt_le le_lenAt lenAt_double)

/-- The bounds on the lookups, the errors and the advantage may be weakened. -/
theorem hasWordTable_mono {n lo K K' h h' s c : ℕ} {δ δ' ε ε' : ℝ} (H : HasWordTable n lo K h h' s c δ ε) (hK : K ≤ K')
    (hd : δ ≤ δ') (he : ε ≤ ε') : HasWordTable n lo K' h h' s c δ' ε' := by
  obtain ⟨W, i1, i2, i3, Sl, i5, S, i6, i7, ptr, T, Φ, few, secure, circT, circPtr, rare⟩ := H
  exact ⟨W, i1, i2, i3, Sl, i5, S, i6, i7, ptr, T, Φ, few.trans hK, secure.mono le_rfl he, circT, circPtr,
    fun w x => (rare w x).trans hd⟩

/-- The seed itself is a table of words, with one lookup and no errors. -/
theorem hasWordTable_seed (lo h s c : ℕ) : HasWordTable lo lo 1 h h s c 0 0 := by
  refine ⟨Unit, inferInstance, inferInstance, inferInstance, Unit, inferInstance, Unit, inferInstance, inferInstance,
    fun _ x _ => x, fun _ y _ => y, fun _ v => v (),
    by simp, .of_law_eq ?_, fun y σ => (IsProj.const _).hasCirc, (IsProj.const _).hasCirc, fun w x => ?_⟩
  · exact law_bijective (⟨fun ω => (ω.1, ω.2.1), fun q => (q.1, q.2, ()), fun _ => rfl, fun _ => rfl⟩ :
      Unit × (V lo → V h) × Unit ≃ Unit × (V lo → V h)).bijective
  · rw [Law.pr_eq]
    exact Law.ex_le_const _ fun ω => by rw [ite_eq_right fun e => e rfl]

/-- The table after r of R levels, with j levels to go. Each level divides the length of the words by C and multiplies
the bounds on lookups and errors by k + 1. The sampler errs with probability 2^-ze. -/
theorem hasWordTable_iterate (st : WordTableExtends) {k d c n lo a b C ze τ γ K R : ℕ} {P : V k → F2} {ε : ℝ}
    (C1 : 0 < C) (lev : ∀ h', ze ≤ h' → HasWordSampler a b (C * h') h' ze) (hb : lo ≤ n) (hn : n ≤ τ) (hk : k ≤ τ)
    (hH : C ^ R * ze ≤ τ) (hK : (k + 1) ^ R ≤ 2 ^ τ) (hγ : 8 * τ + 8 ≤ γ) (hc : c * n ≤ γ) (e0 : 0 ≤ ε)
    (src : NoisyGeneratorsBetween P a b d c lo n K ε) :
    ∀ r j s, r + j = R → s + r * 2 ^ (γ + 2 * R) ≤ 2 ^ K →
      HasWordTable (lenAt d n lo r) lo ((k + 1) ^ r) (C ^ R * ze) (C ^ j * ze) s (2 ^ (γ + 2 * r))
        (((k + 1) ^ r : ℕ) * (1 / 2 ^ ze)) ((r * (C ^ R * ze) : ℕ) * ε)
  | 0, j, s, hj, _ => by
    rw [zero_add] at hj
    subst hj
    exact hasWordTable_mono (hasWordTable_seed lo _ s _) (by simp) (by positivity) (by positivity)
  | r + 1, j, s, hr, hs => by
    rw [add_mul, one_mul] at hs
    have ih := hasWordTable_iterate st C1 lev hb hn hk hH hK hγ hc e0 src r (j + 1) (s + 2 ^ (γ + 2 * R)) (by omega)
      (by omega)
    -- Take the generator for the present length of the address, and keep only the outputs that the next length needs.
    have lw := le_lenAt (d := d) hb r
    have hi := lenAt_le (d := d) hb r
    have hi' := lenAt_le (d := d) hb (r + 1)
    have s0 := cutSt.2 _ _ _ _ _ _ (lenAt d n lo (r + 1)) _ _ _ (min_le_left _ _) (src _ lw hi)
    have cu : c * lenAt d n lo r ≤ c * n := Nat.mul_le_mul_left _ hi
    have s1 := s0.mono (s' := s + 2 ^ (γ + 2 * R)) (c' := 2 ^ (γ + 2 * r)) (by omega)
      (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
    -- Add one level, with the sampler that shortens the words by the factor C.
    have kp : (k + 1) ^ r ≤ (k + 1) ^ R := Nat.pow_le_pow_right k.succ_pos (by omega)
    have h1 : C ^ (j + 1) * ze ≤ C ^ R * ze := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right C1 (by omega))
    have h2 : C ^ j * ze ≤ C ^ R * ze := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right C1 (by omega))
    have lv := lev (C ^ j * ze) (Nat.le_mul_of_pos_left _ (Nat.pow_pos C1))
    rw [← mul_assoc, ← pow_succ'] at lv
    have nx := st k P a b _ _ lo _ _ _ _ ze _ s τ (γ + 2 * r) _ _ _ (hi'.trans hn) (hi.trans hn)
      (hb.trans hn) hk (h1.trans hH) (h2.trans hH) (kp.trans hK) (by omega)
      (Nat.add_le_add_left (Nat.pow_le_pow_right two_pos (by omega)) _) lv ih s1
    -- The new numbers of lookups and errors, and the new advantage, are within the bounds.
    have k0 : 0 < (k + 1) ^ r := Nat.pow_pos k.succ_pos
    have kk : k * (k + 1) ^ r + 1 ≤ (k + 1) ^ (r + 1) := by rw [pow_succ, mul_add, mul_one, mul_comm k]; omega
    refine hasWordTable_mono nx (by omega) ?_ ?_
    · have p : (0 : ℝ) ≤ 1 / 2 ^ ze := by positivity
      have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 kk) p
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_mul, one_mul, mul_assoc] at this
      exact this
    · rw [← add_mul, ← Nat.cast_add]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by rw [add_mul, one_mul]; omega)) e0

/-- One number M, at most G, bounds the t levels and their (k + 1)^t lookups. Even M seed words, of C^t (Z + t(k + 1))
bits each, have at most G Z bits. -/
theorem ch_num {g t k C Z G : ℕ} (hC : C ≤ 2 ^ g) (hk : k + 1 ≤ 2 ^ g) (Z1 : 1 ≤ Z)
    (hG : 2 ^ (2 * (g * t) + 2 * t + 2 * g + 6) ≤ G) :
    ∃ M, 4 * t ≤ M ∧ (k + 1) ^ t ≤ M ∧ 64 * (k + 1) ≤ M ∧ M ≤ G ∧ M * (C ^ t * (Z + t * (k + 1))) ≤ G * Z := by
  have a : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have pw {y : ℕ} (h : y ≤ 2 ^ g) : y ^ t ≤ 2 ^ (g * t) := by rw [pow_mul]; exact Nat.pow_le_pow_left h _
  refine ⟨2 ^ (g * t + t + g + 6), ?_, (pw hk).trans (Nat.pow_le_pow_right two_pos (by omega)), ?_,
    (Nat.pow_le_pow_right two_pos (by omega)).trans hG, ?_⟩
  · have := Nat.pow_le_pow_right two_pos (show t + 2 ≤ g * t + t + g + 6 by omega)
    rw [pow_add 2 t] at this; omega
  · have := Nat.pow_le_pow_right two_pos (show g + 6 ≤ g * t + t + g + 6 by omega)
    rw [pow_add 2 g] at this; omega
  · have x1 : t * (k + 1) ≤ t * (k + 1) * Z := Nat.le_mul_of_pos_right _ Z1
    have x2 : (t + 1) * (k + 1) * Z = t * (k + 1) * Z + k * Z + Z := by ring
    have x3 : Z + t * (k + 1) ≤ 2 ^ t * 2 ^ g * Z := le_trans (by omega) (Nat.mul_le_mul_right Z (Nat.mul_le_mul a hk))
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (pw hC) x3)).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right two_pos (by omega)).trans hG)

/-- Every 2d levels double the length of the address, so 2dl levels are enough. Then pass from words to bits, and add up
copies. -/
theorem chainSt (wa : WalkExists) (le : WalkGivesWordSampler) (st : WordTableExtends) : CompositionGivesLookups := by
  intro k d b hd
  obtain ⟨c₀, c0, wa⟩ := wa
  -- Each level shortens the words by the factor 2B.
  obtain ⟨B, hB⟩ : ∃ B, B = c₀ * (b + 1) ^ 2 := ⟨_, rfl⟩
  have B0 : 0 < B := hB ▸ Nat.mul_pos c0 (Nat.pow_pos b.succ_pos)
  obtain ⟨g, hg⟩ : ∃ g, g = 2 * B + k := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * d * (2 * g + 2) + 2 * g + 20 := ⟨_, rfl⟩
  refine ⟨x, by omega, fun P a c n lo l z q E K K' G ε ab hG xb bn nb z1 hE hε hK src => ?_⟩
  -- After t levels the address has its full length n.
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * d * l := ⟨_, rfl⟩
  have dg : 2 * d ≤ 2 * d * (2 * g + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have full : lenAt d n lo t = n := by
    have a1 := lenAt_double hd bn (show 2 * d ≤ lo by omega) l
    have a2 := lenAt_le (d := d) bn (2 * d * l)
    rw [mul_comm (2 ^ l)] at a1
    rw [ht]; omega
  -- The number G of lookups is large enough for t levels.
  have expo : 2 * (g * t) + 2 * t + 2 * g + 6 ≤ x * (l + 1) := by
    have e : 2 * (g * t) + 2 * t = 2 * d * (2 * g + 2) * l := by rw [ht]; ring
    have : 2 * d * (2 * g + 2) * l ≤ x * l := Nat.mul_le_mul_right _ (by omega)
    rw [mul_add x, mul_one]; omega
  have g2 : g < 2 ^ g := Nat.lt_two_pow_self
  obtain ⟨M, m1, m2, m3, m4, m5⟩ := ch_num (g := g) (t := t) (k := k) (C := 2 * B) (Z := z + q) (G := G) (by omega)
    (by omega) (by omega) (hG ▸ Nat.pow_le_pow_right two_pos expo)
  -- The sampler errs with probability 2^-ze, and the words of the seed have H bits.
  obtain ⟨ze, hz⟩ : ∃ ze, ze = z + q + t * (k + 1) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = (2 * B) ^ t * ze := ⟨_, rfl⟩
  rw [← hz, ← hH] at m5
  have zH : ze ≤ H := hH ▸ Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have tk : t ≤ t * (k + 1) := Nat.le_mul_of_pos_right _ k.succ_pos
  have kt : (k + 1) ^ t ≤ 2 ^ (t * (k + 1)) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have n1 := (Nat.mul_le_mul_right H m1).trans m5
  have n2 := (Nat.mul_le_mul_right H m2).trans m5
  have n3 := (Nat.mul_le_mul_right H m3).trans m5
  have n4 : 64 * (k + 1) * H = 64 * (k * H) + 64 * H := by ring
  have n5 : k ≤ k * H := Nat.le_mul_of_pos_right _ (by omega)
  -- The circuits start at size 2^γ, and the XOR lemma needs security against size 2^Kx.
  have Cn : (14 + c) * (E + n + q) ≤ (x + c) * (E + n + q) := Nat.mul_le_mul_right _ (by omega)
  have Cn' : (14 + c) * (n + q) ≤ (x + c) * (n + q) := Nat.mul_le_mul_right _ (by omega)
  have e3 : (14 + c) * (E + n + q) = c * n + c * (E + q) + 14 * E + 14 * n + 14 * q := by ring
  have e4 : (14 + c) * (n + q) = c * n + c * q + 14 * n + 14 * q := by ring
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 8 * (n + k + H) + 8 + c * n := ⟨_, rfl⟩
  obtain ⟨Kx, hKx⟩ : ∃ Kx, Kx = K' + 6 * E + 14 * (n + q) + 30 := ⟨_, rfl⟩
  generalize G * (z + q) = A at *
  have A0 : (0 : ℝ) < A := Nat.cast_pos.2 (by omega)
  -- Compose the generators.
  have src' : NoisyGeneratorsBetween P a b d c lo n K (1 / A) := fun u h1 h2 => (src u h1 h2).mono le_rfl le_rfl (by
    rw [le_div_iff₀ A0, mul_comm]; exact hε)
  have lev (h' : ℕ) (hh : ze ≤ h') : HasWordSampler a b (2 * B * h') h' ze := le _ _ _ _ _ (wa _ _ _ _ _ ab (by
    rw [← hB, mul_comm 2 B, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)))
  have tw := hasWordTable_iterate st (τ := n + k + H) (γ := γ) (R := t) (by omega) lev bn (by omega) (by omega)
    (by omega) (kt.trans (Nat.pow_le_pow_right two_pos (by omega))) (by omega) (by omega)
    (by positivity) src' t 0 (2 ^ Kx) rfl (by
      have a1 : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
      have a2 : t * 2 ^ (γ + 2 * t) ≤ 2 ^ (K - 1) := by
        refine (Nat.mul_le_mul_right _ a1).trans ?_
        rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
      have a3 : 2 ^ Kx ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right two_pos (by omega)
      have e : 2 ^ K = 2 ^ (K - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      omega)
  rw [full, ← hH] at tw
  -- The result has errors of probability 2^-(z + q), and advantage 1/4.
  have tw2 := hasWordTable_mono tw le_rfl (δ' := 1 / 2 ^ (z + q)) (ε' := 1 / 4) (by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, hz, pow_add _ (z + q), mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast kt) (by positivity)) (by
      rw [mul_one_div, div_le_div_iff₀ A0 (by positivity), one_mul]
      rw [mul_assoc, mul_comm] at n1
      exact_mod_cast n1)
  -- Keep one bit of each word, and add up 2^q copies.
  have wd := hasBitTable_of_wordTable (G := G) (R := 2 ^ A) tw2 (by rw [pow_zero]; omega) (m2.trans m4) (by omega)
    (Nat.pow_le_pow_right two_pos (by rw [mul_comm]; exact n2))
  refine cell_of_bitTable wd hE hKx.ge ?_
  have a1 : 2 ^ n ≤ 2 ^ (γ + 2 * t) := Nat.pow_le_pow_right two_pos (by omega)
  have a2 : 2 ^ (γ + 2 * t) + 2 ^ n ≤ 2 ^ (γ + 2 * t + 1) := by rw [pow_succ]; omega
  refine (Nat.mul_le_mul_left _ a2).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right two_pos (by omega)

end NoisyParity
