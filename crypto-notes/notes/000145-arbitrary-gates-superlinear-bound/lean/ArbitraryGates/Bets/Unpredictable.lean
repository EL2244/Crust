import ArbitraryGates.Background.Characters
import ArbitraryGates.Bets.Luck

/-! # Small circuits are not lucky (Lemma 7.1)

A circuit that guesses the sorted words also predicts their inner product with a random string, and its correlation is
exactly its chance of being right. So a level without a predictor has no lucky circuit, for any number of copies. -/

noncomputable section
namespace ArbitraryGates
open Complexity Filter Finset Superlinear
set_option synthInstance.maxSize 4096
variable {L j K T q s E : ℕ}

/-- However many blocks of the level `j` there are, `K` gates for each bit do not predict the sorting form. -/
def Unpredictable (L j K : ℕ) : Prop :=
  ∀ T, 0 < len (Words L j T) → ∀ guess, HasCirc guess (K * len (Words L j T)) →
    correlation guess (sortingForm L j T) < (2 : ℝ) ^ (-(len (Words L j T) / L ^ 15 : ℝ))

/-- The correlation bound in the form in which we use it: for every `K`, some level with addresses of poly(K) bits is
unpredictable. -/
theorem CorrelationBound.exists_unpredictable (h : CorrelationBound) :
    ∃ L ≥ 2, L.isPowerOfTwo ∧ ∃ C : ℕ, ∀ K, ∃ j ≥ 1, addressLength L j ≤ (K + 2) ^ C ∧ Unpredictable L j K := by
  obtain ⟨c, pos, L, base, power, h⟩ := h
  obtain ⟨t₀, h⟩ := eventually_atTop.1 h
  obtain ⟨a, large⟩ := exists_nat_ge (1 / c)
  refine ⟨L, base, power, L * (16 + t₀) + a, fun K => ?_⟩
  -- Take a last level whose address length is `(K + 2) ^ a`, up to a constant factor.
  obtain ⟨t, late, above, below⟩ :
      ∃ t ≥ t₀, (K + 2) ^ a ≤ addressLength L t ∧ addressLength L t ≤ L ^ (16 + t₀) * (K + 2) ^ a := by
    refine ⟨t₀ + 1 + Nat.log L ((K + 2) ^ a), by omega,
      (Nat.lt_pow_succ_log_self base _).le.trans (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
    calc _ = L ^ (16 + t₀) * L ^ Nat.log L ((K + 2) ^ a) := by rw [addressLength, ← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by positivity))
  have enough : (K : ℝ) ≤ (addressLength L t : ℝ) ^ c :=
    calc (K : ℝ) ≤ (K + 2 : ℝ) ^ (1 : ℝ) := by simp
      _ ≤ (K + 2 : ℝ) ^ (a * c) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [K.cast_nonneg (α := ℝ)]) ((div_le_iff₀ pos).1 large)
      _ = ((K + 2 : ℝ) ^ a) ^ c := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast above) pos.le
  obtain ⟨j, level, le, hard⟩ := h t late
  refine ⟨j, level, ?_, fun T long guess cheap =>
    hard T (Nat.pos_of_ne_zero (by rintro rfl; simp at long)) guess _ cheap (by rw [Nat.cast_mul]; gcongr)⟩
  refine ((Nat.pow_le_pow_right (by omega) (by omega : 15 + j ≤ 15 + t)).trans below).trans ?_
  rw [pow_add (K + 2), pow_mul]
  gcongr
  exact L.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) L)

/-- The keys are a small part of the input. -/
theorem keys_le_words (base : 2 ≤ L) (j T : ℕ) : len (Keys L j T) ≤ len (Words L j T) := by
  have : keyLength L j ≤ wordLength L j := Nat.mul_le_mul_right _ (by omega)
  lengths
  gcongr

/-- Two more gates for each bit turn a guess of the sorted words into a predictor. -/
theorem Unpredictable.rarely_sorts (h : Unpredictable L j K) (pos : 0 < len (Words L j T))
    {guess : Keys L j T × Words L j T → Words L j T} (cheap : HasCirc guess s)
    (size : s + 2 * len (Words L j T) ≤ K * len (Words L j T)) :
    (unif _).pr (fun x => guess x = sortBlocks L j T x) < (2 : ℝ) ^ (-(len (Words L j T) / L ^ 15 : ℝ)) := by
  classical
  have predictor : HasCirc (fun x : Keys L j T × Words L j T × Words L j T => bits (guess (x.1, x.2.1)) ⬝ᵥ bits x.2.2)
    (s + 2 * Fintype.card (Idx (Words L j T))) := by gates
  refine lt_of_le_of_lt (le_trans (le_of_eq ?_) (le_abs_self _)) (h T pos _ (predictor.mono (by rwa [card_idx])))
  have form (s X Z) : bitSign (sortingForm L j T (s, X, Z)) = character (sortBlocks L j T (s, X)) Z := by
    simp only [sortingForm, bitSign_sum, character_pi, character_bit]
  simp only [Law.pr_eq, ex_unif_pair, bitSign_add, form, ← ind_eq_ite]
  exact Law.ex_congr _ fun s => Law.ex_congr _ fun X => (ex_character_mul _ _).symm

/-- Copies of the sorting map are the sorting map for more blocks. -/
theorem Lucky.more_blocks (h : Lucky (copies (Word q) (sortBlocks L j T)) s E) :
    Lucky (sortBlocks L j (2 ^ q * T)) s E := by
  obtain ⟨guess, cheap, often⟩ := h
  have e : Word q × Fin T ≃ Fin (2 ^ q * T) := Fintype.equivOfCardEq (by lengths)
  generalize 2 ^ q * T = T' at e ⊢
  let split : Keys L j T' × Words L j T' ≃ (Word q → Keys L j T × Words L j T) :=
    ⟨fun x u => (fun t => x.1 (e (u, t)), fun t => x.2 (e (u, t))),
      fun y => (fun t => (y (e.symm t).1).1 (e.symm t).2, fun t => (y (e.symm t).1).2 (e.symm t).2),
      fun x => by simp, fun y => by simp⟩
  have splitting : HasCirc (fun (x : Keys L j T' × Words L j T') u =>
    (fun t => x.1 (e (u, t)), fun t => x.2 (e (u, t)))) 0 := by gates
  have joining : HasCirc (fun (Y : Word q → Words L j T) t => Y (e.symm t).1 (e.symm t).2) 0 := by gates
  refine ⟨_, (joining.comp (cheap.comp splitting)).mono (by omega), often.trans ((pr_unif_equiv split _).ge.trans ?_)⟩
  exact Law.pr_mono _ fun x right => funext fun t =>
    (congrFun (congrFun right _) _).trans (by simp [copies, sortBlocks, split])

/-- **Lemma 7.1.** A bet on one bit for every `L ^ 15` bits of words does not bring the size down to `K - 2` gates for
each bit. -/
theorem Unpredictable.not_lucky (h : Unpredictable L j K) (base : 2 ≤ L) (pos : 0 < len (Words L j T))
    (size : s + 2 * (2 ^ q * len (Words L j T)) ≤ K * (2 ^ q * len (Words L j T)))
    (luck : E * L ^ 15 ≤ 2 ^ q * len (Words L j T)) : ¬Lucky (copies (Word q) (sortBlocks L j T)) s E := fun lucky => by
  obtain ⟨guess, cheap, often⟩ := lucky.more_blocks
  have length : len (Words L j (2 ^ q * T)) = 2 ^ q * len (Words L j T) := by lengths; ring
  rw [← length] at size luck
  refine (h.rarely_sorts (by rw [length]; positivity) cheap size).not_ge (le_trans ?_ often)
  rw [one_div, ← Real.rpow_natCast 2 E, ← Real.rpow_neg two_pos.le]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ((le_div_iff₀ (by positivity)).2 (mod_cast luck)))

/-- **Small circuits are not lucky.** The statement counts all bits of the input, which are at most twice the bits of
the words. -/
theorem CorrelationBound.noLuckyCircuits (h : CorrelationBound) : NoLuckyCircuits := by
  obtain ⟨L, base, power, C, levels⟩ := h.exists_unpredictable
  refine ⟨1 / (2 * L ^ 15), by positivity, L, base, power, 2 * C + 1, fun K => ?_⟩
  obtain ⟨j, level, short, hard⟩ := levels (2 * K + 2)
  refine ⟨j, level, ?_, fun T blocks guess cheap => ?_⟩
  · have : (2 * K + 2 + 2) ^ C ≤ (K + 2) ^ (2 * C) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by nlinarith) C
    have : (K + 2) ^ (2 * C) < (K + 2) ^ (2 * C + 1) := Nat.pow_lt_pow_succ (by omega)
    rw [blockLength, ← Nat.pow_succ']
    exact Nat.pow_le_pow_right two_pos (by omega)
  have input : len (Keys L j T × Words L j T) ≤ 2 * len (Words L j T) := by
    linarith [len_prod (α := Keys L j T) (β := Words L j T), keys_le_words base j T]
  refine (hard.rarely_sorts (by lengths; unfold blockLength wordLength addressLength; positivity) cheap
    (by linarith [Nat.mul_le_mul_left K input])).trans_le (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_))
  calc _ ≤ 1 / (2 * L ^ 15) * (2 * len (Words L j T) : ℝ) := by gcongr; exact_mod_cast input
    _ = _ := by field_simp

end ArbitraryGates
