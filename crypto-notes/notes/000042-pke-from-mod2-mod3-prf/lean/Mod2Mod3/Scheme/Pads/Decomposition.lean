import Mod2Mod3.Scheme.Pads.Referee
import ThreeXors.Pads.TwoPartDecomposition.ManyLookups
import ThreeXors.Pads.TwoPartDecomposition.MergingManyPointers

/-! # How long the pointers must be

The two-part decomposition of Three XORs, for about 2^l lookups, holds for pointers of 2^(9l) bits and more, and its overhead
is 2^o(l). The lemmas of that project express their bounds by a number w with l ≈ 2^(23w). -/

namespace Mod2Mod3.Pads
open Pke Filter Finset Pke.Halving Pke.LookupMatrices

private theorem referee : ∀ᶠ w : ℕ in atTop, ∀ l, 2 ^ (22 * w) ≤ l → l ≤ 2 ^ (23 * w) →
    ∃ k U, 1 ≤ k ∧ 1 ≤ U ∧ k * U ≤ 2 ^ 2 ^ (4 * w) ∧ ∀ f len, 2 ^ (8 * l + 54 * (w * 2 ^ (22 * w))) ≤ len →
      2 ^ (22 * w * 2 ^ (22 * w)) * (k * f) ≤ len → Ref k len f U (2 ^ (len / 2 ^ (2 * l))) := by
  obtain ⟨c, referee⟩ := referee_of_masks
  filter_upwards [show ∀ᶠ w : ℕ in atTop, 1000000 * (w + 1) ≤ 2 ^ w by growth, eventually_gt_atTop c]
    with w large c_lt l lower upper
  have c_le : c ≤ 2 ^ w := (c_lt.trans Nat.lt_two_pow_self).le
  have below {i : ℕ} (le : i ≤ 22 * w) : 2 ^ i ≤ 2 * l := ((two_pow_le le).trans lower).trans (Nat.le_mul_of_pos_left _ two_pos)
  have overhead : (c * (2 * (2 * l) + 2) * 2 ^ 2 ^ (3 * w)) ^ 9 ≤ 2 ^ 2 ^ (4 * w) := by
    have linear : 2 * (2 * l) + 2 ≤ 2 ^ (3 + 23 * w) :=
      le_trans (by have := (Nat.two_pow_pos _).trans_le lower; clear lower upper; omega)
        (mul_le_pow_add (show 8 ≤ 2 ^ 3 by decide) upper)
    clear lower upper
    have exponent : w + (3 + 23 * w) ≤ 2 ^ (3 * w) := by
      clear linear
      exact le_trans (by omega) (two_pow_le (i := w) (by omega))
    refine (pow_le_pow_mul (mul_le_pow_add ((mul_le_pow_add c_le linear).trans (two_pow_le exponent)) le_rfl) 9).trans
      (two_pow_le ?_)
    clear linear exponent
    calc _ = 18 * 2 ^ (3 * w) := by ring
      _ ≤ 2 ^ (w + 3 * w) := mul_le_pow_add (by omega) le_rfl
      _ ≤ _ := two_pow_le (by omega)
  -- Masks of just over 2^(8l) bits.
  have quotient : l / 2 ^ (22 * w) ≤ 2 ^ w := Nat.div_le_of_le_mul (upper.trans_eq (by rw [← pow_add, ← Nat.succ_mul]))
  have round_up := (Nat.lt_mul_div_succ l (Nat.two_pow_pos (22 * w))).le
  have round_down := Nat.mul_div_le l (2 ^ (22 * w))
  have g_pos := Nat.two_pow_pos (22 * w)
  have masks := hasMasks (n := 8 * (l / 2 ^ (22 * w) + 1)) large
  generalize l / 2 ^ (22 * w) = t at quotient round_up round_down masks
  generalize 2 ^ (22 * w) = g at lower round_up round_down g_pos masks ⊢
  have size := mul_le_pow_add (mul_le_pow_add (pow_one 2).ge upper) (pow_add 2 (22 * w * g) (8 * (t + 1) * g)).ge
  clear upper
  have wide : 4 ^ (2 * (2 * l)) ≤ 2 ^ (8 * (t + 1) * g) := (pow_mul 2 2 _).ge.trans (two_pow_le (by linarith))
  obtain ⟨k, U, k_pos, U_pos, small, ref⟩ := referee (masks (by omega)) wide (Nat.two_pow_pos _)
    (two_pow_le (i := 1) (Nat.two_pow_pos _)) (c_le.trans (below (Nat.le_mul_of_pos_left w (by decide))))
    (overhead.trans (two_pow_le (below (Nat.mul_le_mul_right w (by decide)))))
  refine ⟨k, U, k_pos, U_pos, small.trans overhead, fun f len long => ref f len (size.trans ((two_pow_le ?_).trans long))⟩
  have : w ≤ w * g := Nat.le_mul_of_pos_right w g_pos
  have : g ≤ w * g := Nat.le_mul_of_pos_left g (Nat.zero_lt_of_lt c_lt)
  linarith

/-- The decomposition of a single lookup among K, with T blocks and the overhead τ. -/
theorem one_lookup : ∀ᶠ w : ℕ in atTop, ∀ l, 64 * (w * 2 ^ (22 * w)) ≤ l → l ≤ 2 ^ (23 * w) →
    ∃ T τ, 0 < T ∧ T ≤ 2 ^ 2 ^ (6 * w + 1) ∧ τ ≤ 2 ^ (23 * w * 2 ^ (22 * w)) ∧
      ∀ K ≤ 2 ^ l, ∀ f ≥ 2 ^ (9 * l), FMerge K f T (f * τ) (2 ^ (f / 2 ^ l)) (2 ^ (f / 2 ^ l)) := by
  filter_upwards [referee, show ∀ᶠ w : ℕ in atTop, 64 * w ≤ 2 ^ w by growth, eventually_ge_atTop 2]
    with w referee large two_le l lower upper
  have exponents : ∀ {w g l : ℕ}, 2 ≤ w → 0 < g → 64 * (w * g) ≤ l → g ≤ l ∧ 1 + 17 * w + 23 * w * g ≤ l ∧
      1 + (6 * w + 17 * w + 17 * w) + l ≤ 8 * l + 54 * (w * g) ∧ 8 * l + 54 * (w * g) + 1 ≤ 9 * l := by
    clear lower upper
    intro w g l two_le g_pos lower
    have : w ≤ w * g := Nat.le_mul_of_pos_right w g_pos
    have : g ≤ w * g := Nat.le_mul_of_pos_left g (by omega)
    rw [mul_assoc 23]
    omega
  obtain ⟨g_le, digest, rest, total⟩ := exponents two_le (Nat.two_pow_pos _) lower
  obtain ⟨k, U, k_pos, U_pos, small, ref⟩ := referee l g_le upper
  obtain ⟨blocks, overhead, -⟩ := Mg.nums two_le large k_pos U_pos small
  refine ⟨_, _, Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.two_pow_pos _) k_pos), blocks, overhead,
    fun K few f long => Mg.whole (j := 2 ^ (6 * w)) (i := 2 ^ (17 * w)) k_pos U_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      ref ?_ (few.trans (two_pow_le ?_)) (le_trans ?_ long)⟩
  · exact (mul_le_pow_add (mul_le_pow_add (pow_one 2).ge le_rfl) overhead).trans (two_pow_le digest)
  · rwa [← pow_add, ← add_mul]
  · have second : 2 * (2 ^ (6 * w) * 2 ^ (17 * w) * 2 ^ (17 * w)) * 2 ^ l ≤ 2 ^ (1 + (6 * w + 17 * w + 17 * w) + l) := by
      simp only [pow_add, pow_one, le_refl]
    exact (add_le_pow_succ le_rfl le_rfl second rest).trans (two_pow_le total)

/-- Every large l has a suitable w. -/
private theorem exists_w (C : ℕ) {P : ℕ → Prop} (h : ∀ᶠ w in atTop, P w) :
    ∀ᶠ l : ℕ in atTop, ∃ w, P w ∧ C * (w * 2 ^ (22 * w)) ≤ l ∧ l ≤ 2 ^ (23 * w) := by
  obtain ⟨w₀, large⟩ := eventually_atTop.1 (h.and (show ∀ᶠ w : ℕ in atTop, 2 ^ 23 * C * w ≤ 2 ^ w from
    (UpExp.id.const_mul _).eventually_le_two_pow LowExp.id one_pos))
  filter_upwards [tendsto_log2.eventually (eventually_ge_atTop (23 * w₀)), eventually_gt_atTop 0] with l log_ge l_pos
  obtain ⟨w, w_ge, above, below⟩ : ∃ w, w₀ ≤ w ∧ l.log2 + 1 ≤ 23 * w ∧ w + 22 * w ≤ 23 + l.log2 :=
    ⟨l.log2 / 23 + 1, by omega⟩
  refine ⟨w, (large w w_ge).1, Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos 23),
    Nat.lt_log2_self.le.trans (two_pow_le above)⟩
  rw [← mul_assoc, ← mul_assoc]
  refine (mul_le_pow_add (large w w_ge).2 le_rfl).trans ((two_pow_le below).trans ?_)
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le l_pos.ne')

/-- What a decomposition with T blocks and the overhead τ costs the general construction. It must be at most ω. -/
def cost (T τ : ℕ) : ℕ := 2 ^ (256 * (T.log2 + 2) ^ 3) * (τ + 1 + 1)

private theorem cost_le {w l T τ : ℕ} (five_le : 5 ≤ w) (upper : l ≤ 2 ^ (23 * w)) (blocks : T ≤ 2 ^ 2 ^ (6 * w + 1))
    (overhead : τ ≤ 2 ^ (23 * w * 2 ^ (22 * w))) :
    cost ((l + 1) * T + 1) ((l + 1) * τ + 1) ≤ 2 ^ (50 * (w * 2 ^ (22 * w))) := by
  have times {x e : ℕ} (le : x ≤ 2 ^ e) : (l + 1) * x + 3 ≤ 2 ^ (23 * w + 1 + e + 1) :=
    add_le_pow_succ le_rfl (mul_le_pow_add (add_le_pow_succ le_rfl upper (pow_zero 2).ge (Nat.zero_le _)) le)
      (show 3 ≤ 2 ^ 2 by decide) (by clear upper blocks overhead le; omega)
  replace blocks := times blocks
  replace overhead := times overhead
  have log := (Nat.log2_lt (Nat.succ_ne_zero ((l + 1) * T))).2 (Nat.lt_of_succ_lt blocks)
  refine (mul_le_pow_add le_rfl overhead).trans (two_pow_le ?_)
  clear upper blocks overhead times
  have linear : 23 * w + 3 ≤ 2 ^ (6 * w + 1) :=
    le_trans (by omega) ((mul_le_pow_add (show 32 ≤ 2 ^ 5 by decide) (Nat.lt_two_pow_self (n := w)).le).trans
      (two_pow_le (by omega)))
  have log : ((l + 1) * T + 1).log2 + 2 ≤ 2 ^ (6 * w + 1 + 1) := by
    rw [pow_succ _ (6 * w + 1)]
    simp only [Nat.succ_eq_add_one] at log
    generalize 2 ^ (6 * w + 1) = x at *
    omega
  have cube : 256 * (((l + 1) * T + 1).log2 + 2) ^ 3 ≤ 2 ^ (22 * w) :=
    (mul_le_pow_add (show 256 ≤ 2 ^ 8 by decide) (pow_le_pow_mul log 3)).trans (two_pow_le (by linarith only [five_le]))
  have g_pos := Nat.two_pow_pos (22 * w)
  generalize 2 ^ (22 * w) = g at cube g_pos ⊢
  generalize 256 * (((l + 1) * T + 1).log2 + 2) ^ 3 = x at cube ⊢
  have w_le : w ≤ w * g := Nat.le_mul_of_pos_right w g_pos
  have g_le : 5 * g ≤ w * g := Nat.mul_le_mul_right g five_le
  linarith only [cube, w_le, g_le, five_le]

/-- From one lookup to functions of K lookups, at the scale z and for pointers of up to 2 U z bits. -/
private theorem many_lookups {K U T τ l z f : ℕ} (T_pos : 0 < T) (T_le : T ≤ 2 ^ l) (l_pos : 0 < l)
    (few : 4 * (l + 2) * ((K + 1) * U) ≤ 2 ^ l) (scale : 2 ^ (9 * l) ≤ z) (long : z < f) (short : f ≤ 2 * (U * z))
    (one : ∀ K ≤ 2 ^ l, FMerge K f T (f * τ) (2 ^ (f / 2 ^ l)) (2 ^ (f / 2 ^ l))) :
    TwoPartDecomposition K f (Option (Fin (l + 1) × Fin T)) (f * ((l + 1) * τ + 1)) z := by
  have U_pos : 0 < U := Nat.pos_of_ne_zero fun zero => by rw [zero] at short; omega
  have K_lt : K < 2 ^ l :=
    ((Nat.le_mul_of_pos_right (K + 1) U_pos).trans (Nat.le_mul_of_pos_left _ (by omega))).trans few
  have K_le := K_lt.le
  have lists : 2 * ((l + 2) * K * (f / 2 ^ l)) ≤ z := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos l)
    calc _ = 2 * (l + 2) * (K * (2 ^ l * (f / 2 ^ l))) := by ring
      _ ≤ 2 * (l + 2) * ((K + 1) * (2 * (U * z))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul K.le_succ ((Nat.mul_div_le ..).trans short))
      _ = 4 * (l + 2) * ((K + 1) * U) * z := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ few
  have rest : 2 * (l + (l + 1) * K * (l + 1) + K * (T + 3)) ≤ z := by
    have two : 2 ≤ 2 ^ l := two_pow_le l_pos
    have l_le : l ≤ 2 ^ l := Nat.lt_two_pow_self.le
    refine le_trans ?_ scale
    rw [pow_mul']
    generalize 2 ^ l = M at two l_le K_le T_le ⊢
    monomial_bound two
  refine Halving.gameSt startSt halveSt roundsSt K f T _ _ _ l _ _ T_pos K_lt (one K K_le) ?_ ?_ <;>
    generalize f / 2 ^ l = a at lists ⊢
  · linarith only [lists, rest, long, Nat.zero_le (K * a), Nat.zero_le (K * (T + 3)), Nat.zero_le l]
  · linarith only [lists, rest]

/-- **The two-part decomposition.** If K U is about 2^b, then it holds at every scale z ≥ 2^(10b), and costs 2^o(b). -/
theorem two_part_decomposition (q : ℕ) : ∀ᶠ b : ℕ in atTop,
    ∃ (Block : Type) (_ : Fintype Block) (_ : Nonempty Block) (τ s : ℕ), cost (Fintype.card Block) τ ≤ 2 ^ s ∧ q * s ≤ b ∧
      ∀ {K U z f : ℕ}, (K + 1) * U ≤ 2 ^ (b + 1) → 2 ^ (b * 10) ≤ z → z < f → f ≤ 2 * (U * z) →
        TwoPartDecomposition K f Block (f * τ) z := by
  obtain ⟨l₀, choice⟩ := eventually_atTop.1 (exists_w (100 * q + 64) (one_lookup.and (eventually_ge_atTop 5)))
  filter_upwards [eventually_ge_atTop (l₀ + 90), eventually_mul_pow_le_two_pow_div 8 1 (show 0 < 10 by decide)]
    with b large slack
  rw [pow_one] at slack
  obtain ⟨l, l_gt, l_le, room⟩ : ∃ l, l₀ < l ∧ 9 * l ≤ b * 10 ∧ 4 * (l + 2) * 2 ^ (b + 1) ≤ 2 ^ l :=
    ⟨b / 10 + (b + 1), by omega, by omega, mul_le_pow_add (le_trans (by omega) slack) le_rfl⟩
  obtain ⟨w, ⟨one, five_le⟩, lower, upper⟩ := choice l l_gt.le
  have lower' := (Nat.mul_le_mul_right _ (Nat.le_add_left 64 _)).trans lower
  obtain ⟨T, τ, T_pos, blocks, overhead, one⟩ := one l lower' upper
  have T_le : T ≤ 2 ^ l := blocks.trans <| two_pow_le <| (two_pow_le (by linarith only [five_le])).trans <|
    ((Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt five_le)).trans (Nat.le_mul_of_pos_left _ (by decide))).trans lower'
  refine ⟨Option (Fin (l + 1) × Fin T), inferInstance, inferInstance, (l + 1) * τ + 1, 50 * (w * 2 ^ (22 * w)), ?_, ?_,
    fun few scale long short => ?_⟩
  · simpa only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] using cost_le five_le upper blocks overhead
  · generalize w * 2 ^ (22 * w) = x at lower ⊢
    linarith only [lower, l_le, Nat.zero_le x, Nat.zero_le b]
  · replace scale := (two_pow_le l_le).trans scale
    exact many_lookups T_pos T_le (Nat.zero_lt_of_lt l_gt) ((Nat.mul_le_mul_left _ few).trans room) scale long short
      fun K le => one K le _ (scale.trans long.le)

end Mod2Mod3.Pads
