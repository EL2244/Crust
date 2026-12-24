import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps

/-! # Iterating the round

The inner table of a round has an address of half the length. So after a constant number of rounds the address is short,
and a uniform table will do. With the lookup matrices that composition gives, this yields a table in two parts at the
full length (`noisyTwoPart_of_generators`).

This belongs to step 4 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Pke.Keys Pke.WeakPrfs.Lin

/-- The statement `CompositionGivesLookups` for given k, d and b, with its constant x. -/
def CompositionGivesLookupsWith (k d b x : ℕ) : Prop :=
  ∀ (P : V k → F2) (a c n lo l z q E K K' G : ℕ) (ε : ℝ),
    2 * a ≤ b → G = 2 ^ (x * (l + 1)) → x ≤ lo → lo ≤ n → n ≤ lo * 2 ^ l → 1 ≤ z → E + n + q + 3 ≤ 2 ^ q →
    (G * (z + q) : ℕ) * ε ≤ 1 → K' + (x + c) * (E + n + q) + G * (z + q) ≤ K →
    NoisyGeneratorsBetween P a b d c lo n K ε →
    Cell n lo G (2 ^ (G * (z + q))) (2 ^ q) z (2 ^ K') (2 ^ ((x + c) * (n + q) + G * (z + q))) (1 / 2 ^ E)

/-- If each round doubles the length of the address, then i rounds lead from `Ne` bits to 2^i times as many. Each adds
`T4` players, q to the exponent of their products and δ to the advantage, and costs `cs` gates. The referee keeps 2^Ne
products. -/
theorem noisyTwoPart_iterate (tb : NoisyTwoPartBaseAndMono) {n f Ne Z q T4 A cs S0 Mm Pm : ℕ} {δ : ℝ} (d0 : 0 ≤ δ)
    (step : ∀ (N zz s P La₁ M : ℕ) (ε : ℝ), Ne < N → N ≤ n → zz ≤ Z → s + cs ≤ S0 → P ≤ Pm → M ≤ Mm → A ≤ La₁ →
      NoisyTwoPart (N / 2) f P La₁ Ne (zz + q) (s + cs) (M + T4 * f) ε →
      NoisyTwoPart N f (T4 + P) (La₁ + q) Ne zz s M (ε + δ)) :
    ∀ i N zz s M, N ≤ n → N ≤ Ne * 2 ^ i → zz + i * q ≤ Z → s + i * cs ≤ S0 → M + i * (T4 * f) ≤ Mm → 1 + i * T4 ≤ Pm →
      NoisyTwoPart N f (1 + i * T4) (A + i * q) Ne zz s M (i * δ) := by
  -- A short address needs no round.
  have base (i N zz s M : ℕ) (h : N ≤ Ne) : NoisyTwoPart N f (1 + i * T4) (A + i * q) Ne zz s M (i * δ) :=
    tb.2 N f 1 _ 0 _ N _ zz zz s s M M 0 _ (Nat.le_add_right _ _) (Nat.zero_le _) h le_rfl le_rfl le_rfl
      (mul_nonneg (Nat.cast_nonneg i) d0) (tb.1 N f zz s M)
  intro i
  induction i with
  | zero => exact fun N zz s M _ h _ _ _ _ => base 0 N zz s M (by simpa using h)
  | succ i ih =>
    intro N zz s M hn h hz hs hM hP
    by_cases c : N ≤ Ne
    · exact base _ N zz s M c
    rw [Nat.add_mul, one_mul] at hz hs hM hP
    rw [pow_succ, ← mul_assoc] at h
    -- Otherwise build the inner table at half of the length, and apply one round.
    have a := ih (N / 2) (zz + q) (s + cs) (M + T4 * f) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have b := step N zz s _ _ M _ (by omega) hn (by omega) (by omega) (by omega) (by omega) (Nat.le_add_right _ _) a
    refine tb.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ le_rfl le_rfl le_rfl le_rfl ?_ b
    · rw [Nat.add_mul, one_mul]; omega
    · rw [Nat.add_mul, one_mul]; omega
    · push_cast; exact le_of_eq (by ring)

/-- The advantages of X rounds add up to at most 2^-L. -/
theorem rounds_total_advantage_le (X L B : ℕ) : (X : ℝ) * (2 ^ B * (1 / 2 ^ (L + B + X))) ≤ 1 / ((2 ^ L : ℕ) : ℝ) := by
  have a : (X : ℝ) ≤ 2 ^ X := by exact_mod_cast X.lt_two_pow_self.le
  calc _ ≤ (2 : ℝ) ^ X * (2 ^ B * (1 / 2 ^ (L + B + X))) := mul_le_mul_of_nonneg_right a (by positivity)
    _ = _ := by push_cast; rw [pow_add, pow_add]; field_simp

/-- The size of a distinguisher with 2^L gates, after each of X rounds has added 2^B. -/
theorem rounds_total_size_le (X L B : ℕ) : 2 ^ L + X * 2 ^ B ≤ 2 ^ (L + B + X + 1) := by
  have a : X * 2 ^ B ≤ 2 ^ X * 2 ^ B := Nat.mul_le_mul_right _ X.lt_two_pow_self.le
  rw [← pow_add] at a
  have b := Nat.pow_le_pow_right two_pos (show X + B ≤ L + B + X by omega)
  have c := Nat.pow_le_pow_right two_pos (show L ≤ L + B + X by omega)
  rw [pow_succ]; omega

/-- The choice of the pointers' length y, about N/(32Q). A pointer is padded to at most 2y bits, and the digest is at
most Q times as long as that, so it fits easily into half of the address. -/
theorem exists_pointer_length {N Q r τ : ℕ} (Q0 : 0 < Q) (hτ : τ ≤ Q) (hN : 32 * Q * r < N) :
    ∃ y, r ≤ y ∧ 32 * y ≤ N ∧ N ≤ (y + 1) * (32 * Q) ∧ ∀ lam, lam ≤ 2 * y → 4 * (lam * τ) + y ≤ N / 2 := by
  have p : 0 < 32 * Q := by omega
  have a : r ≤ N / (32 * Q) := (Nat.le_div_iff_mul_le p).2 (by rw [mul_comm]; exact hN.le)
  have b : N / (32 * Q) * (32 * Q) ≤ N := Nat.div_mul_le_self _ _
  have c : N ≤ (N / (32 * Q) + 1) * (32 * Q) := by rw [mul_comm]; exact (Nat.lt_mul_div_succ N p).le
  generalize N / (32 * Q) = y at *
  have e : y * (32 * Q) = 32 * (y * Q) := by ring
  have g : y ≤ y * Q := Nat.le_mul_of_pos_right _ Q0
  refine ⟨y, a, by omega, c, fun lam h => ?_⟩
  have i : lam * τ ≤ 2 * y * Q := Nat.mul_le_mul h hτ
  rw [mul_assoc] at i
  omega

/-- One exponent B, linear in n, bounds the circuits and tables of every round. -/
theorem round_size_exponent_le {n z f T4 I G xc N lam P M y B : ℕ} (z1 : 1 ≤ z) (zn : z ≤ n) (hf : f ≤ n + 1)
    (hN : N ≤ n) (hl : lam ≤ 2 * n) (hP : P ≤ 1 + I * T4) (hM : M ≤ 2 * n + I * (T4 * f)) (hy : y ≤ 3 * n)
    (hB : B = (14 + 2 * xc + 5 * G + 2 * (T4 + 1) + 4 * (I * T4)) * n) :
    N + N / 2 + z + z + (xc * (N + z) + G * y) + G * lam + (T4 + P) * f + M + 8 ≤ B := by
  have a1 : xc * (N + z) ≤ xc * (2 * n) := Nat.mul_le_mul_left _ (by omega)
  have a2 : G * y ≤ G * (3 * n) := Nat.mul_le_mul_left _ hy
  have a3 : G * lam ≤ G * (2 * n) := Nat.mul_le_mul_left _ hl
  have a4 : (T4 + P) * f ≤ (T4 + 1 + I * T4) * (2 * n) := Nat.mul_le_mul (by omega) (by omega)
  have a5 : I * (T4 * f) ≤ I * (T4 * (2 * n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have e : B =
      14 * n + xc * (2 * n) + G * (3 * n) + G * (2 * n) + (T4 + 1 + I * T4) * (2 * n) + I * (T4 * (2 * n)) := by
    rw [hB]; ring
  omega

/-- Noisy generators give a table in two parts on n ≤ 2^I z address bits, by I rounds with T players each. It errs with
probability 2^-ze and has blocks of f bits. The exponent of the players' products is O(ze + u), and that of the
referee's is O(f + u). -/
theorem noisyTwoPart_of_generators (ba : NoisyTwoPartBaseAndMono) (ro : RoundLengthensAddress) {k d b x : ℕ}
    (ch : CompositionGivesLookupsWith k d b x) (P : V k → F2) {a c t τ T I κ G Bc z u n ze f L K B : ℕ} {ε : ℝ}
    (ha : 2 * a ≤ b) (hτ : τ ≤ 2 ^ t) (hκ : κ = x * (t + 5 + 1)) (hG : G = 2 ^ κ)
    (sc : ∀ lam, z ≤ lam → lam ≤ 2 * n → DecomposesWithDigest G lam T (lam * τ) z (Bc + z)) (hn : n ≤ z * 2 ^ I)
    (κz : κ + 1 ≤ z) (Bz : Bc ≤ z) (zu : I * (z + z + 1) + 4 * z ≤ u) (un : u ≤ n) (hz : ze ≤ n + 1) (hf : f ≤ n + 1)
    (hB : B = (14 + 2 * (x + c) + 5 * G + 2 * (T + 1) + 4 * (I * T)) * n) (hE : L + 2 * B ≤ 2 ^ z)
    (hK : (x + c + 3) * (L + 2 * B) ≤ K) (e0 : 0 ≤ ε) (hε : (G * (3 * n) : ℕ) * ε ≤ 1)
    (src : NoisyGeneratorsBetween P a b d c z n K ε) :
    NoisyTwoPart n f (1 + I * T) ((G + 32 * 2 ^ t) * (ze + u)) ((G + 32 * 2 ^ t) * (f + u))
      ze (2 ^ L) (2 * n) (lv L) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 ^ t := ⟨_, rfl⟩
  have eQ : 2 ^ (t + 5) = 32 * Q := by rw [hQ, pow_add]; ring
  rw [← hQ] at hτ ⊢
  have Q0 : 0 < Q := hQ ▸ Nat.two_pow_pos t
  have xκ : x ≤ κ := hκ ▸ Nat.le_mul_of_pos_right _ (by omega)
  have I_le : I ≤ I * (z + z + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have Bn : 14 * n + G * (3 * n) ≤ B := by
    have : (14 + 3 * G) * n ≤ B := hB ▸ Nat.mul_le_mul_right _ (by omega)
    exact le_trans (le_of_eq (by ring)) this
  -- Iterate the round, from addresses of 32 Q (f + 4z) bits upward.
  have main := noisyTwoPart_iterate ba (n := n) (f := f) (Ne := 32 * Q * (f + 4 * z)) (Z := ze + I * (z + z + 1))
    (q := z + z + 1) (T4 := T) (A := G * (ze + u) + (Bc + z)) (cs := 2 ^ (4 * B))
    (S0 := 2 ^ L + I * 2 ^ (4 * B)) (Mm := 2 * n + I * (T * f)) (Pm := 1 + I * T)
    (δ := 2 ^ B * (1 / 2 ^ (L + B + I))) (by positivity)
    (fun N zz s Pp La₁ M ε' lo hi hzz hs hP hM hA prev => by
      -- The round for N address bits. Choose pointers so short that the digest fits in N/2 bits.
      obtain ⟨y, y1, y2, y3, view⟩ := exists_pointer_length Q0 hτ lo
      have v := view (y + 1 + κ) (by omega)
      have j1 : G * (zz + 1 + z) ≤ G * (ze + u) := Nat.mul_le_mul_left _ (by omega)
      have j2 : G * (zz + 1 + z) ≤ G * (3 * n) := Nat.mul_le_mul_left _ (by omega)
      have j3 : (x + c) * (L + B + I + N + z) ≤ (x + c) * (L + 2 * B) := Nat.mul_le_mul_left _ (by omega)
      -- Compose the generators to a lookup matrix with such pointers.
      have cell := ch P a c N (y + 1) (t + 5) (zz + 1) z (L + B + I) K (L + 4 * B + I + 1) G ε ha (by rw [hG, hκ])
        (by omega) (by omega) (eQ ▸ y3) (by omega) (by omega)
        (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 j2) e0) hε) (by rw [Nat.add_mul (x + c)] at hK; omega)
        fun v h1 h2 => src v (by omega) (by omega)
      -- Decompose it, with the table of the last round as the inner table.
      have S := rounds_total_size_le I L (4 * B)
      have r := ro N (N / 2) (y + 1) G κ _ z f (y + 1 + κ) T _ z (Bc + z) Pp La₁ (32 * Q * (f + 4 * z)) zz s
        (s + 2 ^ (4 * B)) _ M B ε' _ hG.le le_rfl (by omega)
        (sc _ (by omega) (by omega)) (by omega) (le_trans (Nat.add_le_add_right j1 _) hA)
        (round_size_exponent_le (by omega) (by omega) hf hi (by omega) hP hM (show zz + 1 + z ≤ 3 * n by omega) hB)
        le_rfl (cell.mono (by omega) le_rfl le_rfl)
        (by rw [show zz + z + z + 1 = zz + (z + z + 1) by omega]; exact prev)
      rw [show La₁ + z + z + 1 = La₁ + (z + z + 1) by omega] at r
      exact r)
    I n ze (2 ^ L) (2 * n) le_rfl (hn.trans
      (Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_mul_of_pos_left (f + 4 * z) (show 0 < 32 * Q by omega)))))
    le_rfl le_rfl le_rfl le_rfl
  -- The totals over the I rounds are within the claimed bounds.
  refine ba.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ le_rfl ?_ (Nat.mul_le_mul (by omega) (by omega)) le_rfl le_rfl le_rfl
    (rounds_total_advantage_le I L B) main
  have : ze + u ≤ 32 * Q * (ze + u) := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.add_mul G]; omega

end NoisyParity
