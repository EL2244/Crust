import Proof.Instances

/-! # The byte layer, exactly

The values below 2^bits - p have two masked representatives and the others one. -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

section General
variable {α β γ : Type*} [Fintype α] [Fintype β]

private theorem fibre_eq' [DecidableEq γ] (f : α → γ) (y : γ) : fibre f y = #{a | f a = y} := by
  unfold fibre; congr

theorem fibre_comp [DecidableEq γ] (f : β → γ) (e : α → β) (y : γ) :
    fibre (fun a => f (e a)) y = ∑ b ∈ univ.filter fun b => f b = y, fibre e b := by
  rw [fibre_eq']
  unfold fibre
  rw [card_eq_sum_card_fiberwise (f := e) (t := univ.filter fun b => f b = y) (by intro a ha; simpa using ha)]
  refine sum_congr rfl fun b hb => ?_
  congr 1; ext a
  simp only [mem_filter, mem_univ, true_and] at hb ⊢
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hb, h⟩⟩

theorem fibre_pair (e : α → γ) (x y : γ) :
    fibre (fun a : α × α => (e a.1, e a.2)) (x, y) = fibre e x * fibre e y := by
  unfold fibre
  rw [← card_product]; congr 1; ext a; simp

end General

variable {C : Curve}

/-- The number of values of the padding bits. -/
abbrev pads (C : Curve) [C.Layout] : ℕ := 2 ^ (8 * C.bytes - C.bits)

/-- The number of field elements with two masked representatives. -/
abbrev excess (C : Curve) : ℕ := 2 ^ C.bits - C.p

theorem two_pow_lt : 2 ^ C.bits < 2 * C.p := by
  have := C.p_lower
  rw [C.bits_eq] at *
  rw [Nat.add_sub_cancel] at this
  omega

theorem fibre_toField [C.Layout] (x : C.F) :
    fibre (toField (C := C)) x = pads C * if x.val < excess C then 2 else 1 := by
  have hp := two_pow_lt (C := C)
  have hu := C.p_upper
  have hp0 : 0 < C.p := C.p_prime.pos
  have hx := ZMod.val_lt x
  have hM : 0 < 2 ^ C.bits := by positivity
  rw [fibre_eq, mul_comm, ← card_range (pads C), ← card_range (if x.val < 2 ^ C.bits - C.p then 2 else 1), ← card_product]
  refine card_bij (fun b _ => (beNat b % 2 ^ C.bits / C.p, beNat b / 2 ^ C.bits)) ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    have h1 : beNat b % 2 ^ C.bits % C.p = x.val := by rw [← hb, toField, ZMod.val_natCast]
    have h2 := Nat.mod_lt (beNat b) hM
    have h3 := Nat.div_add_mod (beNat b % 2 ^ C.bits) C.p
    simp only [mem_product, mem_range]
    refine ⟨?_, (Nat.div_lt_iff_lt_mul hM).2 (pow_bytes (C := C) ▸ beNat_lt b)⟩
    rw [Nat.div_lt_iff_lt_mul hp0]
    split_ifs with h
    · omega
    · by_contra hc
      have : 1 ≤ beNat b % 2 ^ C.bits / C.p := (Nat.le_div_iff_mul_le hp0).2 (by omega)
      have := Nat.mul_le_mul_left C.p this
      unfold excess at h; omega
  · intro a ha b hb e
    simp only [mem_filter, mem_univ, true_and] at ha hb
    simp only [Prod.mk.injEq] at e
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (ha.trans hb.symm)
    apply beNat_injective
    rw [← Nat.div_add_mod (beNat a) (2 ^ C.bits), ← Nat.div_add_mod (beNat b) (2 ^ C.bits), e.2,
      ← Nat.div_add_mod (beNat a % 2 ^ C.bits) C.p, ← Nat.div_add_mod (beNat b % 2 ^ C.bits) C.p, e.1, h]
  · rintro ⟨c, q⟩ h
    simp only [mem_product, mem_range] at h
    have h1 : x.val + C.p * c < 2 ^ C.bits := by
      have := h.1
      unfold excess at this
      split_ifs at this
      · have : C.p * c ≤ C.p * 1 := Nat.mul_le_mul_left _ (by omega)
        omega
      · obtain rfl : c = 0 := by omega
        omega
    have h2 : x.val + C.p * c + 2 ^ C.bits * q < 256 ^ C.bytes := by
      rw [pow_bytes]; nlinarith [Nat.mul_le_mul_left (2 ^ C.bits) (Nat.succ_le_of_lt h.2)]
    obtain ⟨b, h3⟩ : ∃ b : Bytes C, beNat b = _ := ⟨_, beNat_digits h2⟩
    refine ⟨b, ?_, ?_⟩
    · rw [mem_filter_univ, toField, h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
      simp
    · simp only [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.add_mul_div_left _ _ hM,
        Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt hx, zero_add]

theorem card_val_lt : #{x : C.F | x.val < excess C} = excess C := by
  have hp := two_pow_lt (C := C)
  conv_rhs => rw [← card_range (excess C)]
  refine card_bij (fun x _ => x.val) (by simp) (fun a _ b _ e => ZMod.val_injective _ e) fun n hn => ?_
  have hn' : n < C.p := by have := mem_range.1 hn; unfold excess at this; omega
  exact ⟨n, by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hn'] using hn, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn']⟩

theorem card_val_ge : (#{x : C.F | ¬x.val < excess C} : ℝ) = C.p - excess C := by
  have := card_filter_add_card_filter_not (s := (univ : Finset C.F)) fun x => x.val < excess C
  rw [card_val_lt, card_univ, card_F] at this
  have := congrArg (Nat.cast (R := ℝ)) this
  rw [Nat.cast_add] at this; linarith

variable [C.Layout]

/-- The strings in a half that read into a set S: for each value of the top bits, at most one more for each doubled value. -/
theorem sum_fibre_toField_le (S : Finset C.F) :
    ∑ x ∈ S, fibre (toField (C := C)) x ≤ pads C * (#S + min #S (excess C)) := by
  simp only [fibre_toField, ← mul_sum]
  refine Nat.mul_le_mul_left _ ?_
  have (x : C.F) : (if x.val < excess C then 2 else 1) = 1 + if x.val < excess C then 1 else 0 := by
    split_ifs <;> rfl
  simp only [this, sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter]
  refine Nat.add_le_add_left (le_min (card_filter_le _ _) ?_) _
  exact (card_le_card (filter_subset_filter _ (subset_univ S))).trans_eq card_val_lt

theorem fibre_bytes_le (f : C.F → C.Point) (P : C.Point) {m : ℕ} (h : fibre f P ≤ m) :
    fibre (fun b : Bytes C => f (toField b)) P ≤ pads C * (m + min m (excess C)) := by
  rw [fibre_comp]
  refine (sum_fibre_toField_le _).trans (Nat.mul_le_mul_left _ ?_)
  rw [fibre_eq] at h
  exact Nat.add_le_add h (min_le_min_right _ h)

/-- The distance of the two reduced halves from uniform. -/
theorem tv_toField_pair (h2 : (2 ^ C.bits) ^ 2 ≤ 2 * C.p ^ 2) :
    tv (fun b : Bytes C × Bytes C => (toField b.1, toField b.2))
      = ((C.p : ℝ) - excess C) ^ 2 * (1 / C.p ^ 2 - 1 / (2 ^ C.bits) ^ 2) := by
  have hp : ((2 : ℝ) ^ C.bits) ^ 2 ≤ 2 * C.p ^ 2 := by exact_mod_cast h2
  have hu : (C.p : ℝ) < 2 ^ C.bits := by exact_mod_cast C.p_upper
  have hp0 : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  rw [tv_eq_sum_pos, Fintype.card_prod, Fintype.card_prod, card_F, Nat.cast_mul, Nat.cast_mul, card_bytes,
    ← card_val_ge, ← Nat.cast_pow, sq (#_), ← card_product, ← nsmul_eq_mul (#_), ← sum_const,
    ← filter_product, univ_product_univ, sum_filter]
  refine sum_congr rfl fun ⟨x, y⟩ _ => ?_
  rw [fibre_pair, fibre_toField, fibre_toField]
  have e (u v : ℝ) : 2 ^ (8 * C.bytes - C.bits) * u * (2 ^ (8 * C.bytes - C.bits) * v)
      / (2 ^ (8 * C.bytes - C.bits) * 2 ^ C.bits * (2 ^ (8 * C.bytes - C.bits) * 2 ^ C.bits))
      = u * v / (2 ^ C.bits) ^ 2 := by field_simp
  have big (c : ℝ) (hc : 2 ≤ c) : max (1 / ((C.p : ℝ) * C.p) - c / (2 ^ C.bits) ^ 2) 0 = 0 := by
    refine max_eq_right (sub_nonpos.2 ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos hp0 hp0]
  by_cases hx : x.val < excess C <;> by_cases hy : y.val < excess C <;>
    simp only [hx, hy, if_true, if_false, not_true, not_false_eq_true, and_self, and_false, false_and] <;>
    push_cast <;> rw [e]
  iterate 3 exact big _ (by norm_num)
  rw [one_mul, sq (C.p : ℝ), max_eq_left]
  exact sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (by nlinarith))

/-! ## Points, counted on bytes -/

/-- If every line with a fixed half meets the fibre at most m times, reading bytes adds at most 3 m
preimages for each doubled value and each value of the top bits. -/
theorem fibre_fromBytes (f : C.F × C.F → C.Point) (P : C.Point) {m : ℕ}
    (hl : ∀ a, fibre (fun b => f (a, b)) P ≤ m) (hr : ∀ b, fibre (fun a => f (a, b)) P ≤ m) :
    pads C ^ 2 * fibre f P ≤ fibre (fromBytes f) P ∧
      fibre (fromBytes f) P ≤ pads C ^ 2 * (fibre f P + 3 * m * excess C) := by
  have e : fibre (fromBytes f) P = pads C ^ 2 * ∑ ab ∈ univ.filter fun ab => f ab = P,
      (if ab.1.val < excess C then 2 else 1) * if ab.2.val < excess C then 2 else 1 := by
    have := fibre_comp f (fun b : Bytes C × Bytes C => (toField b.1, toField b.2)) P
    rw [mul_sum]
    refine this.trans (sum_congr rfl fun ⟨a, b⟩ _ => ?_)
    rw [fibre_pair, fibre_toField, fibre_toField]; ring
  have l : #{ab : C.F × C.F | f ab = P ∧ ab.1.val < excess C} ≤ m * excess C := by
    rw [card_filter, Fintype.sum_prod_type, ← congrArg (m * ·) (card_val_lt (C := C))]
    simp only [card_filter, mul_sum]
    refine sum_le_sum fun a _ => ?_
    have := hl a
    rw [fibre_eq, card_filter] at this
    by_cases h : a.val < excess C <;> simp only [h, and_true, and_false, if_true, if_false, mul_one]
    · exact this
    · simp
  have r : #{ab : C.F × C.F | f ab = P ∧ ab.2.val < excess C} ≤ m * excess C := by
    rw [card_filter, Fintype.sum_prod_type_right, ← congrArg (m * ·) (card_val_lt (C := C))]
    simp only [card_filter, mul_sum]
    refine sum_le_sum fun b _ => ?_
    have := hr b
    rw [fibre_eq, card_filter] at this
    by_cases h : b.val < excess C <;> simp only [h, and_true, and_false, if_true, if_false, mul_one]
    · exact this
    · simp
  rw [e, fibre_eq f]
  refine ⟨Nat.mul_le_mul_left _ ?_, Nat.mul_le_mul_left _ ?_⟩
  · rw [card_eq_sum_ones]
    exact sum_le_sum fun ab _ => by split_ifs <;> norm_num
  · rw [← filter_filter, card_filter] at l r
    calc _ ≤ ∑ ab ∈ univ.filter fun ab => f ab = P,
          (1 + 2 * (if ab.1.val < excess C then 1 else 0) + if ab.2.val < excess C then 1 else 0) :=
          sum_le_sum fun ab _ => by split_ifs <;> norm_num
      _ ≤ _ := by
          simp only [sum_add_distrib, ← mul_sum, ← card_eq_sum_ones]
          nlinarith

end HashToGroup.Proof
