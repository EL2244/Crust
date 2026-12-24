import NearLinearGoldreich.Hint.Planted
import ThreeXors.AnyPredicate.NoisyParities.HardnessOfHintProblem
import ThreeXors.Background.Translation.CircuitsSchemesAndMachines
import ThreeXors.ThreeObjects.HintProblem.SumOfHiddenBits

/-! # The hint problem (Section 11)

Noisy parities give labels whose hidden bits are hard to find (`Labels.planted`). Two lemmas of Three XORs then finish the
proof. One derives a single bit that is hard to predict (`xorLockSt`), and the other lengthens the labels with a generator
(`hn_end`). We have so few samples that the labels are short, so the generator comes from much shorter secrets. -/
noncomputable section
namespace NearLinearGoldreich
open Filter Finset Pke Pke.WeakPrfs.Lin

/-- The generator without noise, cut down to twice the length of its key. -/
theorem length_doubling {b : ℝ} {q h m v K L : ℕ} (w : Walk b q h) (hard : ParitiesHard m v K b (2 ^ q) (lv q)) (large : 4 ≤ m)
    (hh : 0 < h) (hK : 0 < K) (hv : v ≤ m) (enough : 2 * (h * (K * 2 ^ v)) ≤ 2 ^ m) (level : L + 13 * m ≤ q) {ε : ℝ} (hε : lv L ≤ ε) :
    LongLabels.Gen (h * (K * 2 ^ v)) (2 * (h * (K * 2 ^ v))) (2 ^ (m * 12)) (2 ^ L) ε := by
  have few_h : h ≤ 2 ^ m := le_trans (Nat.le_mul_of_pos_right h (Nat.mul_pos hK (Nat.two_pow_pos v))) (by omega)
  have few_K : K ≤ 2 ^ m :=
    le_trans ((Nat.le_mul_of_pos_right K (Nat.two_pow_pos v)).trans (Nat.le_mul_of_pos_left _ hh)) (by omega)
  obtain ⟨place⟩ : Nonempty (Fin h × Fin K × V v ↪ Fin (h * (K * 2 ^ v))) := Function.Embedding.nonempty_of_card_le (by simp)
  generalize h * (K * 2 ^ v) = l at enough place
  obtain ⟨keep⟩ : Nonempty (Fin (2 * l) ↪ V m) := Function.Embedding.nonempty_of_card_le (by simpa using enough)
  refine ⟨Wiring m v K, inferInstance, inferInstance, inferInstance,
    fun x j => generator w x.1 (fun t a i => x.2 (place (t, a, i))) (keep j), ?_, ?_, ?_⟩
  · have sixteen : 16 ≤ 2 ^ m := Nat.pow_le_pow_right two_pos large
    have := hv.trans m.lt_two_pow_self.le
    rw [show len (Wiring m v K) = K * (2 ^ m * v) by simp, pow_mul]
    generalize 2 ^ m = Z at sixteen few_K this
    monomial_bound sixteen
  · exact IsProj.comp_circ (g := fun (y : V m → F2) j => y (keep j)) (by fun_prop) ((generator_size w large le_rfl hv few_K few_h).comp_proj
      (f := fun x : Wiring m v K × V l => (x.1, fun t a i => x.2 (place (t, a, i)))) (by fun_prop))
  · exact (((generator_pseudorandom w large le_rfl hv hK few_K few_h hard level).comp_key
      (law_pair_unif (X := fun p : Wiring m v K => p) law_id fun _ => law_key place)).map_proj
      (f := fun x : Wiring m v K × (V m → F2) => (x.1, fun j => x.2 (keep j))) (by fun_prop)
      (law_pair_unif (X := fun p : Wiring m v K => p) law_id fun _ => law_restrict keep.injective)).mono le_rfl hε

/-- (Parities) at the lengths v = u², u³ and u⁴, with the bias 1/u and the level u^(2a). -/
theorem parities_at_powers {r : ℕ} (hr : 8 ≤ r) (h : Parities r) (a : ℕ) : ∃ C, ∀ᶠ u : ℕ in atTop, ∀ i, 1 ≤ i → i ≤ 3 →
    ParitiesHard (u ^ (i + 1) + u ^ i / 2) (u ^ (i + 1)) ((u ^ 4) ^ C) (1 / u) (2 ^ (u ^ a) ^ 2) (lv ((u ^ a) ^ 2)) := by
  obtain ⟨C, hard⟩ := h a
  obtain ⟨v₀, hard⟩ := eventually_atTop.1 hard
  refine ⟨C, (eventually_gt_atTop v₀).mono fun u large i low high Coin _ _ e rate => ?_⟩
  have pos : 0 < u := by omega
  have pow {i j : ℕ} (h : i ≤ j) : u ^ i ≤ u ^ j := Nat.pow_le_pow_right pos h
  have surplus := div_le_surplus (r := r) (by omega) (Nat.pow_pos pos) (pow (show i + 1 ≤ r by omega))
  rw [show u ^ (i + 1) / u = u ^ i from Nat.mul_div_cancel _ pos] at surplus
  have level : (u ^ a) ^ 2 ≤ (u ^ (i + 1)) ^ a :=
    le_of_eq_of_le (by ring) (Nat.pow_le_pow_left (pow (show 2 ≤ i + 1 by omega)) a)
  exact (hard _ (large.le.trans (Nat.le_self_pow i.succ_ne_zero u)) _ _ _ (Nat.add_le_add_left (Nat.div_le_div_right surplus) _)
    (Nat.pow_le_pow_left (pow (by omega)) C) (one_div_pos.2 (Nat.cast_pos.2 pos)) (bias_allowed pos (pow (by omega))) Coin e rate).mono
    (Nat.pow_le_pow_right two_pos level) (lv_le level)

/-- Labels of l bits have a bit that is hard at the level E, and a generator doubles l bits at the level E. The circuits have
size 2^(u⁵), and E may be any polynomial in u. -/
theorem labels_and_generator {r : ℕ} (hr : 8 ≤ r) (h : Parities r) (a : ℕ) : ∀ᶠ u : ℕ in atTop, ∃ l g t, 0 < l ∧ t + g + 2 ≤ u ^ 5 ∧
    ∀ E ≤ u ^ (a + 5), AnyPredicate.Hard l (2 ^ t) E ∧ ∀ ε, lv E ≤ ε → LongLabels.Gen l (2 * l) (2 ^ g) (2 ^ E) ε := by
  obtain ⟨c, one_bit⟩ := AnyPredicate.xorLockSt
  obtain ⟨C, hard⟩ := parities_at_powers hr h (a + 5)
  have key (a) : ∀ᶠ u : ℕ in atTop, 2 * (32 * (u ^ a) ^ 2 * u ^ 2) * (u ^ 4) ^ C + u ^ a + 8 * u ^ 2 ≤ 2 ^ (u ^ 1 / 2) := by growth
  have samples : ∀ᶠ u : ℕ in atTop, (u ^ 4) ^ C * u ^ 4 * 16 * (u ^ 4 + u ^ 3 / 2 + 2) * u ^ 2 + 2 ≤ 2 ^ u := by growth
  have shorter : ∀ᶠ u : ℕ in atTop, u + (u ^ 2 + u ^ 1 / 2) ≤ u ^ 3 / 2 := by growth
  have sizes : ∀ᶠ u : ℕ in atTop, c * ((u ^ 4 + u ^ 3 / 2) * 12) + c + (u ^ 4 + u ^ 3 / 2) * 13 + 2 ≤ u ^ 5 := by growth
  filter_upwards [hard, key (a + 5), samples, shorter, sizes, eventually_ge_atTop 10] with u hard key samples shorter sizes large
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have pos : 0 < u := by omega
  have long : ParitiesHard (u ^ 4 + u ^ 3 / 2) (u ^ 4) _ _ _ _ := hard 3 (by omega) le_rfl
  have short : ParitiesHard (u ^ 2 + u ^ 1 / 2) (u ^ 2) _ _ _ _ := hard 1 le_rfl (by omega)
  have hX : u ^ 5 ≤ u ^ (a + 5) := Nat.pow_le_pow_right pos (by omega)
  have hv : 0 < u ^ 4 := Nat.pow_pos pos
  have hK : 0 < (u ^ 4) ^ C := Nat.pow_pos hv
  have := pow_one u
  clear hard
  generalize u ^ (a + 5) = X at *
  generalize (u ^ 4) ^ C = K at *
  have hq : 10 * X ≤ X ^ 2 := (Nat.mul_le_mul_right X (by omega)).trans (sq X).ge
  generalize X ^ 2 = q at *
  obtain ⟨w⟩ := exists_walk (q := q) pos (by omega)
  have hh : 0 < 32 * q * u ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos pos)
  generalize 32 * q * u ^ 2 = h at *
  have doubles : 2 * (h * (K * 2 ^ u ^ 2)) ≤ 2 ^ (u ^ 2 + u ^ 1 / 2) := by
    rw [pow_add]
    exact le_of_eq_of_le (by generalize 2 ^ u ^ 2 = n; ring) (Nat.mul_le_mul_left _ (show 2 * h * K ≤ _ by omega))
  have stretch (E) (hE : E ≤ X) (ε) (hε : lv E ≤ ε) := length_doubling (L := E) w short (by omega) hh hK (by omega) doubles (by omega) hε
  have hl : 0 < h * (K * 2 ^ u ^ 2) := by positivity
  generalize h * (K * 2 ^ u ^ 2) = l at *
  generalize u ^ 2 + u ^ 1 / 2 = m' at *
  generalize hm : u ^ 4 + u ^ 3 / 2 = m at *
  generalize u ^ 4 = v at *
  refine ⟨l, m' * 12, c * (m * 12) + c, hl, by omega, fun E hE => ⟨?_, stretch E hE⟩⟩
  have : Nonempty (Fin l ⊕ Fin l) := ⟨.inl ⟨0, hl⟩⟩
  obtain ⟨n, hn, lock⟩ := Labels.planted (J := Fin l ⊕ Fin l) (s := 2 ^ (7 * E + c * (m * 12) + c)) long pos hK hv (by
      rw [Fintype.card_sum, Fintype.card_fin, ← two_mul]
      calc _ ≤ K * (v * (2 * 2 ^ m')) * (8 * (m + 2) * u ^ 2 * 2 ^ v) + 2 * 2 ^ (m' + v) :=
            Nat.add_le_add (by gcongr) (Nat.le_mul_of_pos_right 2 (Nat.two_pow_pos _))
        _ = (K * v * 16 * (m + 2) * u ^ 2 + 2) * 2 ^ (m' + v) := by ring
        _ ≤ 2 ^ m := (Nat.mul_le_mul_right _ samples).trans ((pow_add ..).ge.trans (pow (by omega))))
    (by rw [← pow_mul]; exact two_sizes_le (by omega) (by omega)) (by
      rw [lv, mul_one_div, div_le_one (by positivity)]
      exact_mod_cast le_trans (show 8 * u ^ 2 ≤ _ by omega) (pow (show u ^ 1 / 2 ≤ q by omega)))
  exact one_bit n l _ (m * 12) E _ (hn.trans (pow (by omega))) (le_trans (by omega) (doubles.trans (pow (by omega))))
    (le_trans (by omega) (key.trans (pow (by omega)))) (pow_mul ..).ge le_rfl lock

/-- **Proposition 6.10.** Noisy parities make the hint problem hard. -/
theorem hint_of_parities {r : ℕ} (hr : 8 ≤ r) (h : Parities r) (A : ℕ) : ∀ᶠ y : ℕ in atTop, HintHardAt y (y ^ A) := by
  obtain ⟨u₀, labels⟩ := eventually_atTop.1 (labels_and_generator hr h (2 * 5 * 2 * (A + 1) * 3))
  obtain ⟨z₀, root⟩ := exists_root (k := 5) (by decide) (u₀ + 1)
  filter_upwards [eventually_ge_atTop (5 * (z₀ + 100))] with y large solved
  obtain ⟨u, hu, low, high⟩ := root (y / 5) (by omega)
  obtain ⟨l, g, t, pos, sizes, labels⟩ := labels u (by omega)
  have square : y ≤ (y / 5) ^ 2 := le_trans (by omega) ((Nat.mul_le_mul_right (y / 5) (show 6 ≤ y / 5 by omega)).trans (sq _).ge)
  have level : y ^ A + 5 * y + 4 ≤ u ^ (2 * 5 * 2 * (A + 1) * 3 + 5) := by
    refine le_trans ?_ ((pow_le_pow_mul (pow_le_pow_mul (square.trans (pow_le_pow_mul high 2)) (A + 1)) 3).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)))
    have h₁ : y ^ A ≤ y ^ (A + 1) := Nat.pow_le_pow_right (by omega) A.le_succ
    have h₂ : y ≤ y ^ (A + 1) := Nat.le_self_pow A.succ_ne_zero y
    generalize y ^ (A + 1) = X at h₁ h₂
    generalize y ^ A = L at h₁
    have : 100 ≤ X := by omega
    monomial_bound this
  exact NoisyParity.hn_end (y := y) (κ := y ^ A) pos (by omega)
    ((labels _ level).2 _ ((lv_le (show y ^ A + 2 * y + 2 ≤ _ by omega)).trans_eq (by unfold lv; push_cast; rfl)))
    (labels _ (by omega)).1 (ThreeXors.Bridge.hintSolved solved)

/-- The scheme uses the lengths y = 5 z. -/
theorem hint_at_all_levels {r : ℕ} (hr : 8 ≤ r) (h : Parities r) : AtAllLevels Hint := fun A => by
  obtain ⟨y₀, hard⟩ := eventually_atTop.1 (hint_of_parities hr h A)
  exact (eventually_ge_atTop y₀).mono fun z large => HintHardAt.mono (hard (5 * z) (by omega)) (Nat.pow_le_pow_left (by omega) A)

end NearLinearGoldreich
