import ThresholdCircuits.Explicit.GridExpansion
import ThresholdCircuits.Explicit.System
import ThresholdCircuits.Networks.Heights

/-!
# An explicit reduction that shortens a load in the plane

This is the paper's second grid. The load consists of 60 diagonal lines in each of two directions, of total length
`7200 √2`. For the precision `K N`, we spread each line over about `K` thin lines. There are then about `K N` crossings,
and each of them adds to the weight if it fails. Unless many fail, uncrossing them all leaves a length of at most 9660.
-/

noncomputable section

namespace ThresholdCircuits

open Filter Finset Shared Counters Grid

namespace Grid

/-- The lines of the coarse grid. -/
def lines (m : ℕ) : Load Point := ∑ d, ∑ a ∈ range m, {(along m d a 0, along m d a m)}

theorem loadOf_ends (m r q : ℕ) {z : ℕ} (hz : 0 < z) :
    loadOf (ends (r := r) (q := q) m z) = (z * r * q) • lines m := by
  rw [loadOf, Fintype.sum_prod_type, lines, smul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type, mul_assoc, smul_sum]
  simp only [mul_smul z]
  rw [← sum_range_div hz, Finset.sum_range]
  simp [ends]

/-- A point of the grid, as a point of the plane. -/
def inPlane (p : Point) : Plane := ⟨p false, p true⟩

theorem dist_inPlane (u v : Point) :
    dist (inPlane u) (inPlane v) = √(((u false : ℝ) - v false) ^ 2 + ((u true : ℝ) - v true) ^ 2) :=
  Complex.dist_eq_re_im ..

theorem dist_inPlane_le (u v : Point) : dist (inPlane u) (inPlane v) ≤ blocks u v := by
  rw [dist_eq_norm, blocks, Fintype.sum_bool, add_comm]
  exact Complex.norm_le_abs_re_add_abs_im _

/-- The lines are diagonal, so each has length `√2 m`. -/
theorem len_lines (m : ℕ) : 2.8 * (m : ℝ) ^ 2 ≤ len dist (push inPlane (lines m)) := by
  simp only [lines, push_sum, len_sum, push_singleton, len_singleton, dist_inPlane]
  refine le_trans (by simp; linarith) (sum_le_sum fun d _ => sum_le_sum (f := fun _ => 1.4 * (m : ℝ)) fun a _ =>
    Real.le_sqrt_of_sq_le ?_)
  cases d <;> simp [along] <;> linarith [sq_nonneg (m : ℝ)]

end Grid

/-- A term of the gadget is longer than `2.2 q` only at the price of `K` times as much weight. -/
structure SmallGadget.Shortens {q ρ : ℕ} {O : Type} [Fintype O] (g : SmallGadget q ρ O) (C K : ℕ) : Prop where
  width_pos : 0 < q
  length_le : ∀ o, len taxicab (g.load o) ≤ C * q
  weight_ge : ∀ o, 0 ≤ (g.counters o 0 .weight + C * q : ℝ)
  long_is_heavy : ∀ o, K * (len taxicab (g.load o) - 2.2 * q) ≤ g.counters o 0 .weight + C * q

/-- There is room in an uncrossing gadget to tell the four corners which term is meant. -/
theorem UncrossingGadgetsExist.small (h : UncrossingGadgetsExist) :
    ∃ C : ℕ, ∀ K : ℕ, ∃ (q ρ : ℕ) (O : Type) (_ : Fintype O) (g : SmallGadget q ρ O), g.Shortens C K := by
  obtain ⟨C, h⟩ := h (1 / 5000) (by norm_num)
  refine ⟨2 * C + 1, fun K => ?_⟩
  obtain ⟨q, ρ, hρ, hq, few, O, _, κ, G, card, expands, terms⟩ := h (K * (2 * C + 1))
  choose bounded low y c net wires short using terms
  let g : SmallGadget q ρ O := ⟨κ, G, y, card, expands, bounded, fun o => ⟨_, net o⟩, fun o => (wires o).trans few⟩
  have hρ : (1 : ℝ) ≤ ρ := mod_cast hρ
  have q0 : (0 : ℝ) < q := by linarith
  have index (o : O) : len taxicab (g.load o) ≤ len taxicab (y o) + 0.1 * q := by
    have sides : len taxicab threeSides = 3 := by simp [threeSides, taxicab]; norm_num
    simp only [g, SmallGadget.load, len_add, len_nsmul, sides]
    push_cast
    linarith
  have length (o : O) : len taxicab (g.load o) ≤ (2 * C + 1 : ℕ) * q := by
    have wires : ((y o).card : ℝ) ≤ C * q := mod_cast wires o
    push_cast
    linarith [index o, len_taxicab_le (y o)]
  have weight (o : O) : 0 ≤ (κ o 0 .weight + (2 * C + 1 : ℕ) * q : ℝ) := by
    have low : -(C * q : ℝ) ≤ κ o 0 .weight := by simpa using (Int.cast_le (R := ℝ)).2 (low o)
    have : (0 : ℝ) ≤ C * q := by positivity
    push_cast
    linarith
  refine ⟨q, ρ, O, _, g, Nat.cast_pos.1 q0, length, weight, fun o => ?_⟩
  obtain short | heavy := short o
  · exact (mul_nonpos_of_nonneg_of_nonpos K.cast_nonneg (by linarith [index o])).trans (weight o)
  · calc K * (len taxicab (g.load o) - 2.2 * q) ≤ K * ((2 * C + 1 : ℕ) * q) := by gcongr; linarith [length o]
      _ ≤ κ o 0 .weight := by simpa [mul_assoc] using (Int.cast_le (R := ℝ)).2 heavy
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- The guarantees of the gadget add up over a grid whose lines carry `w` bits. The grid has `bits / q` crossings, and
a term of it is longer than `(2.2 m² + 8 m) w` only at the price of `K 2 ^ j` times as much weight. -/
theorem SmallGadget.Shortens.grid {q ρ C K m : ℕ} {O : Type} [Fintype O] {g : SmallGadget q ρ O} (h : g.Shortens C K)
    (hm : 0 < m) :
    ∃ b : Budget, ∀ N j r w bits : ℕ, 0 < r → w = 2 ^ j * r * q → bits = m ^ 2 * (2 ^ j * w) → 2 ^ j ≤ N →
      bits ≤ N ^ 2 → ExpandsInto 1 (wireTensor (Wire (2 ^ j * m) r q)) 1 (b.size N) fun κ G =>
        κ.Bounded (b.size N) ∧ 0 ≤ (κ 0 .weight + (C + 4) * bits : ℝ) ∧
        ∃ y, Net (sites m) (endLoc (ends m (2 ^ j))) y ⟨b.height * bits, b.size N, b.degree N⟩ G ∧
          Within y (sites m) ∧ y.card ≤ (C * m ^ 2 + 8 * m) * w ∧
          K * (2 ^ j * (len blocks y - (2.2 * m ^ 2 + 8 * m) * w)) ≤ κ 0 .weight + (C + 4) * bits := by
  obtain ⟨b, grid⟩ := g.grid m hm
  refine ⟨b.addSize fun N => N ^ 2 * 2 ^ ρ + 4 * N ^ 2, fun N j r w bits r0 hw hbits hj le => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R, Fintype.card (Cell (2 ^ j * m) r) = R := ⟨_, rfl⟩
  have count : q * R = bits := by simp only [hbits, hw, ← hR, Fintype.card_prod, Fintype.card_fin]; ring
  have R_le : R ≤ bits := count ▸ Nat.le_mul_of_pos_left R h.width_pos
  refine (grid N j r R hj r0 hR (R_le.trans le)).mono le_rfl le_self_add ?_
  rintro _ G ⟨o, y, rfl, net, within, proper, short⟩
  refine ⟨((Bounded.sum _ fun c => g.bounded _).add (bounded_only (by rw [abs_neg, Nat.abs_cast]))).mono
    (le_add_left (by rw [card_univ, hR, count]; have := R_le.trans le; dsimp only; gcongr)), ?_⟩
  have length := sum_le_sum (s := univ) fun c _ => h.length_le (o c)
  have weight := sum_nonneg (s := univ) fun c _ => h.weight_ge (o c)
  have heavy := sum_le_sum (s := univ) fun c _ => h.long_is_heavy (o c)
  simp only [← mul_sum (a := (K : ℝ)), sum_add_distrib, sum_sub_distrib, sum_const, card_univ, hR, nsmul_eq_mul]
    at length weight heavy
  simp only [Pi.add_apply, Finset.sum_apply, only, ite_true, Int.cast_add, Int.cast_sum, Int.cast_neg, Int.cast_natCast]
  rw [show (2 ^ j * r * q : ℝ) = w from mod_cast hw.symm] at short
  subst count
  have hbits : (q * R : ℝ) = m ^ 2 * (2 ^ j * w) := mod_cast hbits
  push_cast
  refine ⟨by linarith only [weight], y, net.mono subset_rfl le_rfl ⟨Nat.mul_le_mul_left _ R_le, le_self_add, le_rfl⟩,
    within, ?_, ?_⟩
  · have : len blocks y - 8 * m * w ≤ C * m ^ 2 * w :=
      le_of_mul_le_mul_left (short.trans (length.trans_eq (by linear_combination C * hbits))) (by positivity)
    exact (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith only [this, proper])
  · exact (mul_le_mul_of_nonneg_left (by linarith only [short, hbits]) K.cast_nonneg).trans (heavy.trans_eq (by ring))

/-- A line of `W` bits can be spread over about `K` thin lines, with lanes of `q` bits, wasting at most a tenth. -/
theorem exists_lanes {K q W : ℕ} (hK : 1 ≤ K) (hq : 0 < q) (large : 20 * K * q ≤ W) :
    ∃ j r, K ≤ 2 ^ j ∧ 2 ^ j ≤ 2 * K ∧ 0 < r ∧ W ≤ 2 ^ j * r * q ∧ 10 * (2 ^ j * r * q) ≤ 11 * W := by
  obtain ⟨j, Kz, zK⟩ : ∃ j, K ≤ 2 ^ j ∧ 2 ^ j ≤ 2 * K := ⟨Nat.log 2 K + 1, (Nat.lt_pow_succ_log_self one_lt_two K).le,
    by have := Nat.pow_log_le_self 2 (show K ≠ 0 by omega); omega⟩
  exact ⟨j, W / (2 ^ j * q) + 1, Kz, zK, Nat.succ_pos _,
    by linarith only [Nat.lt_mul_div_succ W (Nat.mul_pos (Nat.two_pow_pos j) hq)],
    by linarith only [Nat.mul_div_le W (2 ^ j * q), Nat.mul_le_mul_right q zK, large]⟩

/-- The lines of the grid reduce to loads of length `2.5 m² + O(m)`. The multiplicity `M` absorbs the loss from rounding
the outcomes to finitely many loads. -/
theorem UncrossingGadgetsExist.shortens_lines (h : UncrossingGadgetsExist) {m : ℕ} (hm : 0 < m) :
    ∃ M > 0, Achieves (M • lines m) {o | o.2 = 0 → len blocks o.1 ≤ (2.5 * m ^ 2 + 11 * m) * (M : ℕ)} := by
  obtain ⟨C, h⟩ := h.small
  obtain ⟨loss, round⟩ := exists_rounding (sites m) blocks_nonneg
  obtain ⟨M, M0, hM⟩ : ∃ M : ℕ, 0 < M ∧ loss ≤ M := ⟨⌈loss⌉₊ + 1, by omega, (Nat.le_ceil _).trans (by simp)⟩
  obtain ⟨B, round⟩ := round ((C * m ^ 2 + 8 * m) * (2 * M))
  refine ⟨M, M0, sites m, B.image fun β => (β, if len blocks β ≤ (2.5 * m ^ 2 + 11 * m) * M then 0 else 1),
    fun o ho => by obtain ⟨β, -, rfl⟩ := mem_image.1 ho; simp, fun γ hγ => ?_⟩
  -- The price is so low that the weights of the good terms do not matter. Then the failing terms are made heavy enough.
  obtain ⟨price, pos, rfl⟩ : ∃ p : ℝ, 0 < p ∧ p * ((C + 4) * (4 * m ^ 2 * M)) = γ :=
    ⟨γ / ((C + 4) * (4 * m ^ 2 * M)), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge price⁻¹
  obtain ⟨q, ρ, O, _, g, shortens⟩ := h K₀
  obtain ⟨b, grid⟩ := shortens.grid hm
  refine ⟨⟨1, fun _ => price, fun _ => pos.le⟩, { b with height := b.height * (4 * m ^ 2 * M) }, ?_⟩
  filter_upwards [wide_one_le, wide_le (w := fun K => 4 * m ^ 2 * M * K + 20 * K * q + 2 * K) (by fun_prop)]
  rintro ⟨K, N⟩ (hK : 1 ≤ K) (large : 4 * m ^ 2 * M * K + 20 * K * q + 2 * K ≤ N)
  have NM := Nat.le_mul_of_pos_right N M0
  obtain ⟨j, r, Kz, zK, r0, ge, le⟩ := exists_lanes (W := N * M) hK shortens.width_pos (by omega)
  generalize hw : 2 ^ j * r * q = w at ge le
  have w_le : w ≤ 2 * (N * M) := by omega
  have bits_le : m ^ 2 * (2 ^ j * w) ≤ 4 * m ^ 2 * M * (K * N) :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul zK w_le)).trans_eq (by ring)
  refine .of_wires (ends (r := r) (q := q) m (2 ^ j)) ?_ ((grid N j r w _ r0 hw.symm rfl (by omega)
    (bits_le.trans (by rw [← mul_assoc, sq N]; gcongr; omega))).mono le_rfl le_rfl ?_)
  · rw [loadOf_ends _ _ _ (Nat.two_pow_pos j), smul_smul, hw]
    exact nsmul_le_nsmul_left (Multiset.zero_le _) ge
  rintro κ G ⟨bounded, weight, y, net, within, card, heavy⟩
  obtain ⟨β, hβ, fits, length⟩ := round N (by omega) y within
    (card.trans ((Nat.mul_le_mul_left _ w_le).trans_eq (by ring)))
  refine ⟨bounded, _, mem_image_of_mem _ hβ,
    net.mono subset_rfl fits ⟨(Nat.mul_le_mul_left _ bits_le).trans (mul_assoc ..).ge, le_rfl, le_rfl⟩, ?_⟩
  generalize m ^ 2 * (2 ^ j * w) = bits at weight heavy bits_le
  have allowance := mul_le_mul_of_nonneg_left (mod_cast bits_le : (bits : ℝ) ≤ 4 * m ^ 2 * M * (K * N))
    (by positivity : 0 ≤ price * (C + 4))
  simp only [Rounds.excess, sum_range_one]
  push_cast at allowance
  split_ifs with good <;> push_cast
  · linarith only [mul_nonneg pos.le weight, allowance]
  have long : N ≤ len blocks y - (2.2 * m ^ 2 + 8 * m) * w := by
    have waste := mul_le_mul_of_nonneg_left (mod_cast le : 10 * (w : ℝ) ≤ 11 * (N * M))
      (by positivity : (0 : ℝ) ≤ 2.2 * m ^ 2 + 8 * m)
    linarith only [length, waste, mul_le_mul_of_nonneg_left (not_le.1 good).le N.cast_nonneg,
      mul_le_mul_of_nonneg_left hM N.cast_nonneg, (mod_cast NM : (N : ℝ) ≤ N * M), N.cast_nonneg (α := ℝ),
      (mod_cast Nat.le_mul_of_pos_left _ hm : (N * M : ℝ) ≤ m * (N * M)), (by positivity : (0 : ℝ) ≤ m ^ 2 * (N * M))]
  have many := mul_le_mul (mod_cast Kz : (K : ℝ) ≤ 2 ^ j) long N.cast_nonneg (by positivity)
  replace heavy := (mul_le_mul hK₀ many (by positivity) K₀.cast_nonneg).trans heavy
  linarith only [(inv_mul_le_iff₀ pos).1 heavy, allowance]

/-- **If two wires can be uncrossed, then an explicit reduction shortens a load in the plane.** -/
theorem UncrossingGadgetsExist.shortensPlane (h : UncrossingGadgetsExist) (identity : CrossingIdentity) :
    (explicit identity).ShortensPlane := by
  obtain ⟨M, M0, h⟩ := h.shortens_lines (m := 60) (by norm_num)
  have long := len_lines 60
  generalize lines 60 = σ at h long
  refine ⟨_, (explicit identity).push (B := {β | len blocks β ≤ (2.5 * (60 : ℕ) ^ 2 + 11 * (60 : ℕ)) * M}) inPlane h
    fun β hβ => ⟨inPlane, fun _ _ => ⟨rfl, rfl⟩, ?_⟩⟩
  rw [Set.mem_ofPred_eq, push_nsmul, len_nsmul, len_push, mul_comm]
  exact ((len_le_len fun e _ => dist_inPlane_le ..).trans hβ).trans_lt
    (mul_lt_mul_of_pos_right (lt_of_lt_of_le (by norm_num) long) (Nat.cast_pos.2 M0))

end ThresholdCircuits
