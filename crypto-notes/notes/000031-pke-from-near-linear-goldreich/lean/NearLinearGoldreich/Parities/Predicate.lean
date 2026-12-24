import NearLinearGoldreich.Parities.Chance
import ThreeXors.AnyPredicate.ToParities.KeyFromListDecoder
import ThreeXors.AnyPredicate.ToParities.MinimalCharacter
import ThreeXors.AnyPredicate.ToParities.ParitiesFromSamples
import ThreeXors.AnyPredicate.ToParities.SelectingTheKey
import ThreeXors.AnyPredicate.ToParities.TranslatingPredicateAssumptions

/-! # From the list to a preimage, for a predicate (Section 7.2)

If we forget some positions of each tuple, then the outputs of a predicate become noisy parities, provided that the
forgotten positions fall in a set on which the key is balanced. Three XORs has all of this except for the size of the bias.
It also picks the key from the list, by its score on further outputs. -/

noncomputable section
namespace NearLinearGoldreich.Recovery
open Classical Finset Pke NoisyPredicate
open Pke.F2 (sign)

variable {k : ℕ}

/-- Two functions of k bits have the same bias, or biases that are 2^(1 - k) apart. -/
theorem bias_gap {f g : V k → F2} (h : bias f ≠ bias g) : 2 ≤ |bias f - bias g| * 2 ^ k := by
  have count (f : V k → F2) : ∃ n : ℕ, bias f * 2 ^ k = 2 ^ k - 2 * n :=
    ⟨#{z | f z = 1}, by rw [bias_eq, pr_unif, show (Fintype.card (V k) : ℝ) = 2 ^ k by simp]; field_simp⟩
  have pos : (0 : ℝ) < 2 ^ k := by positivity
  have apart (f g : V k → F2) (lt : bias g < bias f) : 2 ≤ (bias f - bias g) * 2 ^ k := by
    obtain ⟨a, ha⟩ := count f
    obtain ⟨b, hb⟩ := count g
    have less : a < b := (Nat.cast_lt (α := ℝ)).1 (by linarith [mul_lt_mul_of_pos_right lt pos])
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast less
    linarith
  rcases lt_or_gt_of_ne h with lt | lt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.2 lt)]; exact apart g f lt
  · rw [abs_of_pos (sub_pos.2 lt)]; exact apart f g lt

/-- **Lemma 7.5.** A predicate that is not constant has inputs e with the following property (`Proj`). If its other inputs
are uniform, then a randomized map g turns its value into the parity of the inputs e, with noise of bias at least 2^-k. -/
theorem parity_inside_predicate {P : V k → F2} (varies : ∃ z z', P z ≠ P z') :
    ∃ (r : ℕ) (e : Fin (r + 1) ↪ Fin k) (g : F2 → F2 × V k → F2) (ν : V k × Fin (0 + 1) × F2 × V k → F2),
      Proj (fun z (_ : Fin (0 + 1)) => P z) e g ν ∧ 1 ≤ bias ν * 2 ^ k := by
  -- Take a minimal nonempty set S whose Fourier coefficient β is not zero.
  obtain ⟨S, β, nonempty, ne, minimal⟩ := fo_min (fun z => sign (P z)) (varies.imp fun z => Exists.imp fun z' => by
    rcases F2.eq_zero_or_one (P z) with h | h <;> rcases F2.eq_zero_or_one (P z') with h' | h' <;> norm_num [h, h'])
  obtain ⟨r, hr⟩ : ∃ r, #S = r + 1 := ⟨#S - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e : Fin (r + 1) ↪ Fin k, S = univ.map e := ⟨_, (S.map_orderEmbOfFin_univ hr).symm⟩
  let fill (z w : V k) : F2 := P fun i => if ∃ j, e j = i then z i else w i
  have filled (z : V k) : bias (fill z) - bias P = sign (∑ j, z (e j)) * β := by
    rw [← sum_map univ e z, ← minimal]
    exact congrArg (· - bias P) (ex_congr _ fun w => congrArg (fun z => sign (P z)) (funext fun i => if_congr (by simp) rfl rfl))
  obtain ⟨σ, hσ⟩ : ∃ σ, sign σ * β = |β| := (le_total 0 β).elim (fun h => ⟨0, by rw [F2.sign_zero, one_mul, abs_of_nonneg h]⟩)
    fun h => ⟨1, by rw [F2.sign_one, neg_one_mul, abs_of_nonpos h]⟩
  -- Half of the time, replace the value by the complement of a fresh one. This cancels the bias of P itself.
  let g (y : F2) (t : F2 × V k) : F2 := σ + if t.1 = 0 then y else 1 + P t.2
  have mapped (y : F2) : ((unif _).ex fun t => sign (g y t)) = sign σ / 2 * (sign y - bias P) := by
    simp only [g, ex_unif_pair, ex_unif_F2, ite_true, one_ne_zero, ite_false, F2.sign_add, Law.ex_const_mul, Law.ex_const, F2.sign_one, bias]
    ring
  let out (z : V k) (w : V k × Fin (0 + 1) × F2 × V k) : F2 := g (fill z w.1) w.2.2
  have result (z : V k) : bias (out z) = sign (∑ j, z (e j)) * (|β| / 2) := by
    have : bias (out z) = (unif (V k)).ex fun w => sign σ / 2 * (sign (fill z w) - bias P) :=
      (ex_unif_pair _).trans (ex_congr _ fun w =>
        (ex_of_law (e := fun t : Fin (0 + 1) × F2 × V k => t.2) (law_snd id) fun t => sign (g (fill z w) t)).trans (mapped _))
    rw [this, Law.ex_const_mul, Law.ex_sub, Law.ex_const, ← bias, filled, ← hσ]
    ring
  have base : bias (out 0) = |β| / 2 := by simpa using result 0
  refine ⟨r, e, g, out 0, fun z => ?_, ?_⟩
  · have same : bias (out z) = bias fun w => ∑ j, z (e j) + out 0 w := by
      rw [result, ← base]
      simp only [bias, F2.sign_add _ (out 0 _), Law.ex_const_mul]
    rw [bias_eq, bias_eq] at same
    show ((unif _).pr fun w => out z w = 1) = (unif _).pr fun w => ∑ j, z (e j) + out 0 w = 1
    linarith
  · have first : bias (fill 0) - bias P = β := by simpa using filled 0
    have gap := bias_gap (sub_ne_zero.1 (first ▸ ne))
    rw [first] at gap
    rw [base]
    linarith

/-- Every key is a preimage under a constant predicate. -/
theorem varies_of_oneWay {P : V k → F2} {v M S : ℕ} (h : AnyPredicate.Inv P v M S) : ∃ z z', P z ≠ P z' := by
  by_contra constant
  have half := (Law.pr_mono _ (E := fun _ => True) fun ω _ => funext fun i => not_not.1 fun ne => constant ⟨_, _, ne⟩).trans
    (h (fun _ => 0) (IsProj.const _).hasCirc)
  rw [Law.pr_eq, Law.ex_const] at half
  norm_num at half

/-- A circuit that lists the key of the noisy parities inside P gives a circuit that inverts Goldreich's function. -/
theorem not_oneWay_of_lists : ∃ c, ∀ {v k r m M τ : ℕ} {T N L : Type} [Finite T] [Nonempty T] [Finite N] [Nonempty N] [Fintype L]
    {P : V k → F2} {e : Fin (r + 1) ↪ Fin k} {g : F2 → T → F2} {ν : N → F2}, Proj (fun z (_ : Fin (0 + 1)) => P z) e g ν →
    2 ≤ v → v ≤ τ → k ≤ τ → M ≤ 2 ^ τ → Fintype.card L ≤ 2 ^ τ →
    2 ^ m * (2 ^ (2 * k) * (m + 4)) + 16 * 2 ^ (v + 4 * k) * (5 * τ + 4) ≤ M →
    NoisyPredicate.Lists (par (r + 1) ν) v (2 ^ m) L ((2 ^ τ) ^ 51) (fun _ => True) ((1 / 2) ^ 4) → ¬AnyPredicate.Inv P v M ((2 ^ τ) ^ c) := by
  have pow {i j : ℕ} (le : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos le
  obtain ⟨c, project⟩ := projSt
  obtain ⟨c', pick⟩ := pickSt
  refine ⟨2 * c + 6 * c' + 57, fun {v k r m M τ T N L} _ _ _ _ _ {P e g ν} inside two key tuple input few samples lists oneWay => ?_⟩
  -- Seven keys in eight are balanced on one of a few sets H, each with a quarter of the positions.
  obtain ⟨J, _, H, sets, dense, balanced⟩ := balSt v 2 two
  replace sets := sets.trans (pow (show _ ≤ 4 * τ by omega))
  have each (j : J) := project v k r 2 (m + 4) _ (2 ^ m) _ τ _ T N L _ e g ν (H j) _ inside (dense j) key tuple (by omega) le_rfl (by omega) lists
  have reads : Reads fun z (_ : Fin (0 + 1)) => P z := (varies_of_oneWay oneWay).imp fun z => Exists.imp fun z' => by
    simp only [mean, Law.pr_eq, Law.ex_const]
    rcases F2.eq_zero_or_one (P z) with h | h <;> rcases F2.eq_zero_or_one (P z') with h' | h' <;> norm_num [h, h']
  have size : Fintype.card J * ((2 ^ τ) ^ 51 + 2 ^ (c * τ + c)) + 2 ^ (c' * (5 * τ) + c') ≤ (2 ^ τ) ^ (2 * c + 6 * c' + 57) := by
    have := Nat.le_mul_of_pos_right c (show 0 < τ by omega)
    have := Nat.le_mul_of_pos_right c' (show 0 < τ by omega)
    obtain ⟨x, hx⟩ : ∃ x, x = 2 * (c * τ) + 6 * (c' * τ) + 55 * τ := ⟨_, rfl⟩
    refine (Nat.add_le_add_right (Nat.mul_le_mul_right _ sets) _).trans ?_
    rw [← pow_mul, ← pow_mul, mul_add, ← pow_add, ← pow_add, mul_left_comm c',
      show τ * (2 * c + 6 * c' + 57) = x + 2 * τ by rw [hx]; ring]
    exact (Nat.add_le_add (Nat.add_le_add (pow (j := x) (by omega)) (pow (j := x) (by omega))) (pow (j := x) (by omega))).trans
      (le_trans (by rw [pow_add]; omega) (pow (i := x + 2) (by omega)))
  have found := pick v k 3 (5 * τ + 4) _ M _ _ (5 * τ) _ (J × L) _ _ _ _ (1 / 2) reads (fun x ⟨j, bal⟩ => fi_dens (dense j) bal) balanced
    (by positivity) (by omega) (by omega) (input.trans (pow (by omega)))
    (by rw [Fintype.card_prod]; exact (Nat.mul_le_mul sets few).trans ((pow_add ..).ge.trans (pow (by omega))))
    samples (by simp) (unionSt _ _ _ _ _ _ _ _ _ _ each) (find_inv P fun A hA => oneWay A (hA.mono size))
  have sixteenth (n : ℕ) : (2 : ℝ) ^ n / 2 ^ (n + 4) = 1 / 16 := by rw [pow_add]; field_simp; norm_num
  rw [Nat.cast_pow, Nat.cast_ofNat, sixteenth, sixteenth] at found
  norm_num at found

end NearLinearGoldreich.Recovery
