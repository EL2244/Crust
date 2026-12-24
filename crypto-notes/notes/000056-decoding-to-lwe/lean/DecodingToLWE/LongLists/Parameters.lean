import DecodingToLWE.LongLists.BatchEncryption
import DecodingToLWE.LongLists.GarbledProgram
import DecodingToLWE.LongLists.Pads
import DecodingToLWE.Translation.Stages

/-! # The parameters (Sections 9.3 and 9.6)

All sizes are powers of z = 2 ^ j, which is a tiny power of the number `u` of rows. The tree has at most z leaves, so there
are few lists. The pads come from LPN in a dimension z ^ R of about u², which makes their noise rare, and z ^ R is also the
number of labels. An entry is named by four labels and little else, so the lists are shorter than u ^ 11. Only the size `K` of
the attacker is an arbitrary power of z. The key is chosen after it, and the lists do not grow with it. -/

noncomputable section
namespace DecodingToLWE
open Classical Filter Garbling
local prefix:max "#" => Fintype.card
local notation "𝔽" => ZMod 2

/-- Every large `u` lies between z ^ E and z ^ (2 E) for some z = 2 ^ j with large `j`. -/
theorem Large.power_of_two {E : ℕ} (E0 : 0 < E) {p : ℕ → Prop} (h : ∀ᶠ j in atTop, p j) :
    ∀ᶠ u in atTop, ∃ j, p j ∧ (2 ^ j) ^ E ≤ u ∧ u ≤ (2 ^ j) ^ (2 * E) := by
  obtain ⟨j₀, h⟩ := eventually_atTop.1 h
  have base := Nat.one_lt_two_pow E0.ne'
  filter_upwards [eventually_ge_atTop ((2 ^ E) ^ (j₀ + 1)), eventually_ne_atTop 0] with u large pos
  have hj := Nat.le_log_of_pow_le base large
  refine ⟨Nat.log (2 ^ E) u, h _ (by omega), pow_right_comm 2 E _ ▸ Nat.pow_log_le_self _ pos, ?_⟩
  calc u ≤ (2 ^ E) ^ (2 * Nat.log (2 ^ E) u) := (Nat.lt_pow_of_log_lt base (by omega)).le
    _ = _ := by ring

variable [Subroutines]

/-- **Proposition 9.1 at one size.** The pads have `w₀` lists for each of the `J` digits. They look uniform by `lists` and
`lpn`, the short key encrypts their seeds, and the garbled program does the rest. -/
theorem subsetSum_of_shortKey {g w₀ j R J u w b K c : ℕ} [NeZero g] [NeZero w₀] [NeZero J] [NeZero b]
    (key : HasShortKey g j (K ^ (c + 70))) (lists : BinaryListsAreHard (j * R) w₀ (K ^ (c + 70)))
    (lpn : ProgramHard (LPN (Fin K) (Fin (2 ^ (j * R))) 𝔽 ((2 ^ j : ℕ) / (2 ^ (j * R) : ℕ))).adv (K ^ (c + 70)))
    (tree : (J * w₀ + 1) ^ g ≤ 2 ^ j) (labels : 0 < j * R ∧ j * R ≤ 2 ^ j) (rows : (2 ^ j) ^ 30 ≤ u)
    (dimension : u * (2 ^ j) ^ 24 ≤ 2 ^ (j * R)) (many : (2 ^ j) ^ 20 ≤ w) (long : (2 ^ j) ^ (4 * R + 40) ≤ b)
    (sizes : 2 ^ J ≤ K ∧ w ≤ K ∧ b * u ≤ K) (polynomial : (K ^ 20) ^ 50 ≤ 2 ^ 2 ^ j) (loss : 1300 ≤ c) :
    ProgramHard (subsetSumMod J u w b).adv K := by
  -- Everything in the construction is at most z ^ (4 R + 40), and so at most `K`.
  obtain ⟨hQ, hw, length⟩ := sizes
  have j0 : j ≠ 0 := fun zero => by simp [zero] at labels
  have : 2 ≤ 2 ^ j := Nat.le_self_pow j0 2
  have u0 : 0 < u := lt_of_lt_of_le (by positivity) rows
  have hu : u ≤ K := (Nat.le_mul_of_pos_left u (NeZero.pos b)).trans length
  have hb : b ≤ K := (Nat.le_mul_of_pos_right b u0).trans length
  have up {x : ℕ} (h : x ≤ (2 ^ j) ^ (4 * R + 40)) : x ≤ K := h.trans (long.trans hb)
  have hV : 2 ^ (j * R) ≤ (2 ^ j) ^ R := (pow_mul ..).le
  have := labels.2
  have vertices : #(Vertex g (Fin J × Fin w₀)) ≤ 2 ^ j := by
    rwa [card_vertex, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨-, summands, _⟩ := le_of_card_vertex vertices
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at summands
  have : J ≤ 2 ^ j := (Nat.le_mul_of_pos_right J (NeZero.pos w₀)).trans summands
  have : w₀ ≤ 2 ^ j := (Nat.le_mul_of_pos_left w₀ (NeZero.pos J)).trans summands
  have two : 2 ≤ K := up (by poly)
  have pos (a : ℕ) : 0 < K ^ a := Nat.pow_pos (by omega)
  -- Encrypt the tables bit by bit, and garble. What is left to show is that the pads look uniform and rarely have noise.
  obtain ⟨E⟩ := key.batchEncryption (Bit := Node g (Fin J × Fin w₀) (ZMod (2 ^ (j * R))) × (Fin J × Fin w₀) × Fin (j * R)) two
    (up (by poly)) (up (by poly)) (up (by poly)) (le_trans (by rw [← pow_mul]; poly) polynomial)
  refine subsetSum_hard (b₂ := c - 200) (Fintype.equivOfCardEq (by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin])) E
    (ν := padNoise J (Fin u) (total fun _ : Fin w₀ => sparseEntry 𝔽 ((2 ^ j : ℕ) / (2 ^ (j * R) : ℕ))))
    (fun S _ hS => ⟨padLists J S _ _ _, ?pads⟩) ?clean vertices ⟨labels.1, labels.2, hV⟩ ?depth rows many long (NeZero.ne J)
    ⟨hQ, hu, hw, hb⟩ polynomial (by omega)
  case depth => rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
  case pads =>
    replace length : #(S × Fin u) ≤ K := by
      rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul_right u hS).trans length
    exact pad_hard (b := c) (k := Fin (2 ^ (j * R)))
      (lpn.equations_mono (length.trans (Fintype.card_fin K).ge) le_rfl (pos _) (by have : 2 ^ (j * R) ≤ K := up (by poly); poly))
      (ProgramHard.mono lists (pos _) (by poly)) two length (up (by poly)) (up (by poly)) (up (by poly)) hQ (hS.trans hb)
      (by rwa [Fintype.card_fin]) (by omega)
  case clean =>
    -- The solution has z ^ 20 pads, each with u J w₀ errors of rate z / z ^ R.
    have pos : (0 : ℝ) < (2 ^ (j * R) : ℕ) := Nat.cast_pos.2 (Nat.two_pow_pos _)
    have rate : 2 ^ j ≤ 2 ^ (j * R) := le_trans (le_trans (by poly) (Nat.le_mul_of_pos_left _ u0)) dimension
    have total : (2 ^ j) ^ 20 * (u * J * (w₀ * 2 ^ j)) * 2 ≤ 2 ^ (j * R) :=
      calc _ = u * ((2 ^ j) ^ 20 * J * w₀ * 2 ^ j * 2) := by generalize 2 ^ j = z; ring
        _ ≤ _ := (Nat.mul_le_mul_left u (by poly)).trans dimension
    refine (mul_le_mul_of_nonneg_left (padNoise_rare (by positivity) ((div_le_one pos).2 (Nat.cast_le.2 rate)))
      (Nat.cast_nonneg _)).trans ?_
    simp only [Fintype.card_fin, ← mul_div_assoc]
    rw [div_le_div_iff₀ pos two_pos, one_mul]
    exact_mod_cast total

/-- **Short keys and LPN give Long-Lists.** -/
theorem ShortKeys.longLists (keys : ShortKeys) (lpn : AllRatesLPNForPrograms) : LongListsForPrograms 11 := by
  refine fun e a => eventually_atTop.1 ?_
  -- The exponents: u ≥ z ^ E, the pads have z ^ R labels, and K = z ^ A.
  obtain ⟨E, hE⟩ : ∃ E, E = 20 * (e + 3) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * E + 24 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, 2 * E * a + R + 20 ≤ A := ⟨_, le_rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, 1300 ≤ c := ⟨_, le_rfl⟩
  have AC : A ≤ A * (c + 70) := Nat.le_mul_of_pos_right A (by omega)
  obtain ⟨k₀, lpn⟩ := lpn R (A * (c + 70))
  filter_upwards [Large.power_of_two (E := E) (by omega) <| (keys R (A * (c + 70)) (by omega) (by omega)).and <|
    (Large.pow_le_two_pow (A * (20 * 50)) 1).and (eventually_ge_atTop (k₀ + 2 * E * a + 1))]
    with u ⟨j, ⟨⟨g, w₀, g0, w0, tree, key, lists⟩, polynomial, large⟩, lo, hi⟩ J w b _ hQ many long size
  rcases J.eq_zero_or_pos with rfl | J0
  · exact subsetSumMod_zero_hard
  obtain ⟨_, _, _⟩ : NeZero g ∧ NeZero w₀ ∧ NeZero J := ⟨⟨g0.ne'⟩, ⟨w0.ne'⟩, ⟨J0.ne'⟩⟩
  rw [pow_one, mul_comm] at polynomial
  have two : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  -- The sizes of the given subset sum, in terms of `j` and z.
  have attacker : u ^ a ≤ (2 ^ j) ^ (2 * E * a) := by poly
  have digits : J ≤ j ^ 2 := ((Nat.pow_le_pow_iff_right one_lt_two).1 (hQ.trans (attacker.trans (pow_mul 2 _ _).ge))).trans
    ((Nat.mul_le_mul_left j (by omega)).trans (sq j).ge)
  replace many : (2 ^ j) ^ 20 ≤ w := le_of_not_gt fun few =>
    absurd (lo.trans (many.trans ((Nat.pow_le_pow_left few.le e).trans (pow_mul ..).ge)))
      (not_le.2 (Nat.pow_lt_pow_right two (by omega)))
  have := hQ.trans attacker
  have := ((Nat.le_mul_of_pos_right w (NeZero.pos b)).trans size).trans attacker
  have := ((Nat.le_mul_of_pos_left b (lt_of_lt_of_le (by positivity) many)).trans size).trans attacker
  -- LPN in dimension z ^ R, at the rate z / z ^ R.
  have rate : 2 * 2 ^ j ≤ 2 ^ (j * R) := by rw [pow_mul]; poly
  have level : (2 ^ j) ^ (A * (c + 70)) ≤ (2 ^ (j * R)) ^ (A * (c + 70)) := Nat.pow_le_pow_left (by omega) _
  replace lpn := (lpn (2 ^ (j * R)) (by have := j.lt_two_pow_self; omega) (2 ^ j) ((2 ^ j) ^ A) (pow_mul ..).le rate
    (le_trans (by poly) level)).mono (by positivity) level
  rw [pow_mul (2 ^ j) A] at key lists lpn
  exact subsetSum_of_shortKey key lists lpn
    ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right w₀ digits)) g).trans tree)
    ⟨Nat.mul_pos (by omega) (by omega), (Nat.mul_le_mul_left j (by omega)).trans polynomial⟩ (le_trans (by poly) lo)
    (by rw [pow_mul]; poly) many (le_trans (by rw [← pow_mul _ E]; poly) ((Nat.pow_le_pow_left lo 11).trans long))
    ⟨by poly, by poly, by poly⟩ (by simp only [← pow_mul, mul_assoc]; exact Nat.pow_le_pow_right two_pos polynomial) hc
    |>.mono (Nat.pow_pos (lt_of_lt_of_le (by positivity) lo)) (by poly)

end DecodingToLWE
