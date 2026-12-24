import Standards.Sp80090a.Lemmas
import Theorems.Basic
import Theorems.Sp80038d
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.CardEmbedding

/-! Table 1, and what C.3 says of the limits in Table 3. -/
namespace Standards.Sp80090a

/-- The strengths at which an instantiation can stand are those up to the highest. -/
theorem table1 {M : Mechanism} {k : Nat} {σ : Type} {Get : Source M.unit σ} {D D' : DRBG M k σ} {n s p x h i}
    (e : Instantiate_function Get D n s p x h = (.ok i, D')) :
    ∃ t, D'.internal_state[i].map (·.security_strength) = some t ∧
      (M.highest_supported_security_strength, t) ∈ [(112, 112), (128, 112), (128, 128), (192, 112), (192, 128),
        (192, 192), (256, 112), (256, 128), (256, 192), (256, 256)] := by
  obtain ⟨t, _, _, _, ⟨ht, -⟩, hle, -, -, -, rfl⟩ := Instantiate_ok e
  have := M.strength
  refine ⟨t, by rw [getElem_set]; simp, ?_⟩
  generalize M.highest_supported_security_strength = u at *
  simp only [strengths, List.mem_cons, List.not_mem_nil, or_false] at ht this
  rcases ht with rfl | rfl | rfl | rfl <;> rcases this with rfl | rfl | rfl | rfl <;> simp at hle ⊢

/-- Each of them is reached, if the source answers and a state is empty. -/
theorem table1_reached {M : Mechanism} {k : Nat} {σ : Type} {Get : Source M.unit σ} {D : DRBG M k σ} {n t e source}
    (ht : t ∈ strengths ∧ t ≤ M.highest_supported_security_strength) (empty : none ∈ D.internal_state)
    (he : Get t (M.min_length t) M.max_length false D.source = (.ok e, source)) :
    ∃ i D', Instantiate_function Get D n t false [] = (.ok i, D') ∧
      D'.internal_state[i].map (·.security_strength) = some t := by
  have : (if t ≤ 112 then 112 else if t ≤ 128 then 128 else if t ≤ 192 then 192 else 256) = t := by
    simp only [strengths, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht.1 with rfl | rfl | rfl | rfl <;> rfl
  rw [Instantiate_eq, if_no (by omega), if_no (by simp), dif_no (by simp), this, seeded, he]
  rcases h : D.internal_state.findFinIdx? (·.isNone) with _ | i
  · simpa using Vector.findFinIdx?_eq_none_iff.1 h _ empty
  · simp only [h]
    refine ⟨i, _, rfl, ?_⟩
    rw [getElem_set]; simp

/-- An update takes two, three or four encryptions. -/
theorem update_blocks (E : BlockCipher) : ceilDiv E.seedlen E.blocklen ∈ [2, 3, 4] := by
  obtain ⟨_, _, _, h⟩ := E
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ceilDiv, BlockCipher.seedlen]

/-- C.3: the chance that an ideal source repeats a whole block within one of `requests` outputs of `bits` bits each. -/
noncomputable def repeated (E : BlockCipher) (bits requests : ℕ) : ℚ :=
  let Outputs := Fin requests → Fin (bits / E.blocklen) → Vector Bool E.blocklen
  Nat.card {f : Outputs // ∃ i, ¬(f i).Injective} / Nat.card Outputs

private theorem none_repeated (N k : ℕ) (hN : 0 < N) (h : k ≤ N) : let q : ℚ := N.descFactorial k / N ^ k
    0 ≤ q ∧ 1 - k.choose 2 / N ≤ q ∧ q * (1 + k.choose 2 / N) ≤ 1 := by
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih (by omega)
    have e : (N.descFactorial (k + 1) / N ^ (k + 1) : ℚ) = N.descFactorial k / N ^ k * (1 - k / N) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), pow_succ]; field_simp
    have e' : ((k + 1).choose 2 / N : ℚ) = k.choose 2 / N + k / N := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, Nat.cast_add, add_div, add_comm]
    have a0 : (0 : ℚ) ≤ k / N := by positivity
    have a1 : (k / N : ℚ) ≤ 1 := (div_le_one hN').2 (by exact_mod_cast (by omega : k ≤ N))
    have x0 : (0 : ℚ) ≤ k.choose 2 / N := by positivity
    simp only [e, e']
    generalize (N.descFactorial k / N ^ k : ℚ) = q, (k / N : ℚ) = a, (k.choose 2 / N : ℚ) = x at *
    have : q ≤ 1 := by nlinarith [mul_nonneg h0 x0]
    refine ⟨mul_nonneg h0 (by linarith), by nlinarith [mul_nonneg a0 (sub_nonneg.2 this)], ?_⟩
    nlinarith [mul_nonneg h0 (mul_nonneg a0 (add_nonneg x0 a0))]

/-- The chance is near the expected number `x` of equal pairs of blocks, as long as that is small. -/
theorem repeated_near (E : BlockCipher) (bits requests : ℕ) (h : bits / E.blocklen ≤ 2 ^ E.blocklen) :
    let x : ℚ := requests * (bits / E.blocklen).choose 2 / 2 ^ E.blocklen
    x / (1 + x) ≤ repeated E bits requests ∧ repeated E bits requests ≤ x := by
  have card : Nat.card (Vector Bool E.blocklen) = 2 ^ E.blocklen := Sp80038d.card_strings _
  have := Fintype.ofFinite (Vector Bool E.blocklen)
  obtain ⟨h0, h1, h2⟩ := none_repeated _ _ (Nat.two_pow_pos _) h
  have e : repeated E bits requests =
      1 - ((2 ^ E.blocklen).descFactorial (bits / E.blocklen) / ((2 ^ E.blocklen : ℕ) : ℚ) ^ (bits / E.blocklen)) ^ requests := by
    classical
    rw [Nat.card_eq_fintype_card] at card
    simp only [repeated, ← not_forall, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    rw [Nat.cast_sub (Fintype.card_subtype_le _), Fintype.card_congr (Equiv.subtypePiEquivPi.trans
      (Equiv.piCongrRight fun _ => Equiv.subtypeInjectiveEquivEmbedding _ _))]
    simp [card, sub_div, div_pow]
  rw [e, mul_div_assoc]; push_cast at h0 h1 h2 ⊢
  have x0 : (0 : ℚ) ≤ (bits / E.blocklen).choose 2 / 2 ^ E.blocklen := by positivity
  generalize ((bits / E.blocklen).choose 2 / 2 ^ E.blocklen : ℚ) = x at *
  generalize (_ / _ : ℚ) = q at h0 h1 h2 ⊢
  have up := one_add_mul_sub_le_pow (by linarith : -1 ≤ q) requests
  have low := one_add_mul_le_pow (by linarith : -2 ≤ x) requests
  have := pow_le_one₀ (n := requests) (by positivity) h2
  have r0 : (0 : ℚ) ≤ requests := by positivity
  rw [mul_pow] at this
  refine ⟨(div_le_iff₀ (by positivity)).2 ?_, by nlinarith⟩
  nlinarith [mul_le_mul_of_nonneg_left low (pow_nonneg h0 requests)]

/-- The figures of C.3 bound the chance within the limits of Table 3, for one request and for as many of one length as
lie between two reseeds. -/
theorem repeated_le (E : BlockCipher) (c : CounterLength E) {d P n r} (h : Table3 E c d P)
    (hn : n ≤ P.max_number_of_bits_per_request) (hr : r ≤ P.reseed_interval) :
    repeated E n 1 ≤ (if E.blocklen = 64 then 1 / 2 ^ 51 else 1 / 2 ^ 105) ∧
    repeated E n r ≤ if E.blocklen = 64 then 1 / 2 ^ 19 else 1 / 2 ^ 57 := by
  have hn := hn.trans (Nat.le_min.1 h.2.1).2
  have hr := hr.trans h.2.2
  have le (r) := repeated_near E n r
  rcases E.sizes.1 with e | e <;> simp only [e, ite_true, ite_false, Nat.reduceEqDiff] at hn hr le ⊢
  all_goals
    have hk := Nat.div_le_div_right (c := E.blocklen) hn
    rw [e] at hk
    have hc := Nat.cast_le (α := ℚ).2 (Nat.choose_le_choose 2 hk)
    have hr := Nat.cast_le (α := ℚ).2 hr
    refine ⟨(le 1 (by omega)).2.trans ?_, (le r (by omega)).2.trans ?_⟩ <;>
      refine (div_le_div_of_nonneg_right (mul_le_mul (by first | exact hr | rfl) hc (Nat.cast_nonneg _) (by positivity))
        (by positivity)).trans ?_ <;> norm_num [Nat.choose_two_right]

/-- Table 3 admits limits at which the chance reaches 99% of these figures. -/
theorem repeated_reached (E : BlockCipher) (d) : ∃ c P, Table3 E c d P ∧
    (if E.blocklen = 64 then 0.99 / 2 ^ 51 else 0.99 / 2 ^ 105) ≤ repeated E P.max_number_of_bits_per_request 1 ∧
    (if E.blocklen = 64 then 0.99 / 2 ^ 19 else 0.99 / 2 ^ 57) ≤
      repeated E P.max_number_of_bits_per_request P.reseed_interval := by
  have := E.sizes
  have le (n r) := repeated_near E n r
  refine ⟨⟨E.blocklen, by omega⟩, ⟨112, true, E.seedlen, 0, 0, 0, if E.blocklen = 64 then 2 ^ 13 else 2 ^ 19,
    if E.blocklen = 64 then 2 ^ 32 else 2 ^ 48, by decide, by split <;> decide⟩, ?_⟩
  rcases E.sizes.1 with e | e <;> simp only [Table3, BlockCipher.seedlen, e, ite_true, ite_false, Nat.reduceEqDiff] at le ⊢ <;>
    refine ⟨⟨by cases d <;> simp; omega, by decide, le_rfl⟩, le_trans ?_ (le _ _ (by decide)).1, le_trans ?_ (le _ _ (by decide)).1⟩ <;>
    norm_num [Nat.choose_two_right]

/-- The example of 2^64 bits in requests of 2^13 bits: the chance at the text's 2^45 requests, and at 2^51. -/
theorem estimates (E : BlockCipher) (e : E.blocklen = 64) :
    0.97 / 2 ^ 6 ≤ repeated E (2 ^ 13) (2 ^ 45) ∧ repeated E (2 ^ 13) (2 ^ 45) ≤ 1 / 2 ^ 6 ∧
    2 ^ 64 / 2 ^ 13 = 2 ^ 51 ∧ 0.49 ≤ repeated E (2 ^ 13) (2 ^ 51) := by
  have le (r) := repeated_near E (2 ^ 13) r
  simp only [e] at le
  refine ⟨le_trans ?_ (le _ (by decide)).1, (le _ (by decide)).2.trans ?_, rfl, le_trans ?_ (le _ (by decide)).1⟩ <;>
    norm_num [Nat.choose_two_right]

/-- The blocks of one request differ, if the cipher is a permutation under the key. -/
theorem blocks_distinct (E : BlockCipher) (c : CounterLength E) {d P n} (h : Table3 E c d P)
    (hn : n ≤ P.max_number_of_bits_per_request) (K V) (inj : Function.Injective (E.Block_Encrypt K)) :
    Function.Injective fun j : Fin (ceilDiv n E.blocklen) =>
      E.Block_Encrypt K ((j.val + 1).repeat (increment E c) V) := by
  intro i j e
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact absurd (inj e) (counters_distinct E c h hn V (by omega) (by omega))
  · exact Fin.ext hij
  · exact absurd (inj e).symm (counters_distinct E c h hn V (by omega) (by omega))

end Standards.Sp80090a
