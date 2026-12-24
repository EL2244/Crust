import CipherToDecoding.Search.Decode
import CipherToDecoding.Search.Parameters

/-!
# A distinguisher reveals the key

Proposition 9.2. One *run* is made for each predicted position `j` and each value of the key bits that the tests need at
the start. A run finds the other bits of the final key one at a time, going once round the block from `j`.
-/

noncomputable section
namespace CipherToDecoding.Search
open Complexity Function

variable {E : Cipher} {q S N m ℓ : ℕ}

/-- The bits `w`, placed from the position `a + lo` on. -/
def placed {m : ℕ} (a : ZMod E.n) (lo : ℤ) (w : Fin m → F2) : Block E.n := bitsAt (a + (lo : ZMod E.n)) w

/-- The true value of these bits. -/
def trueBits (m : ℕ) (a : ZMod E.n) (lo : ℤ) (k : Block E.n) : Fin m → F2 := bitsFrom m (a + (lo : ZMod E.n)) k

theorem placed_agreeOn (k : Block E.n) (a : ZMod E.n) {lo hi : ℤ} {m : ℕ} (h : hi ≤ lo + m) :
    AgreeOn (placed a lo (trueBits m a lo k)) k a lo hi := fun x _ _ => by
  have := bitsAt_bitsFrom m (a + (lo : ZMod E.n)) k (x - lo) (by omega) (by omega)
  rwa [add_assoc, ← Int.cast_add, add_sub_cancel] at this

/-- A run starts with the `60 ℓ + 1` bits around `j`. -/
abbrev start (ℓ : ℕ) (j : ZMod E.n) : ZMod E.n := j - (30 * ℓ : ℕ)

/-- The site at which the run for `j` tests its bit number `i`. -/
def site (large : 3 ≤ ℓ) (j : ZMod E.n) (i : Fin (E.n - (60 * ℓ + 1))) : Site E where
  ℓ := ℓ
  j := j
  p := start ℓ j + (60 * ℓ + 1 + i.val : ℕ)
  three_le := large
  fits := by have := i.2; omega
  apart x _ _ e := by
    have := i.2
    have := (offset_inj j (x := 30 * ℓ + 1 + i.val + x) (y := 0) (by omega) (by omega)).1
      (by push_cast [start] at e ⊢; linear_combination e)
    omega

/-- The `3 ℓ` bits of the final key near the position 0, and zeros elsewhere. -/
def keyNearZero (ℓ : ℕ) (K : Block E.n) : Block E.n := placed (E := E) 0 (-2) (trueBits (3 * ℓ) 0 (-2) (E.finalKey K))

/-- What the run with the true values knows at this site, if it has made no mistake so far. -/
def knowledge (large : 3 ≤ ℓ) (j : ZMod E.n) (i : Fin (E.n - (60 * ℓ + 1))) :
    Knowledge (site large j i) (Fin (3 * ℓ) → F2) where
  κ₀ := keyNearZero ℓ
  c K := placed j 1 (trueBits (15 * ℓ) j 1 (E.roundKey E.last.succ K))
  κ K := guess (start ℓ j) (60 * ℓ + 1 + i) (E.finalKey K)
  truth K := bitsFrom (3 * ℓ) (site large j i).p (E.finalKey K)
  guessed _ := placed_agreeOn _ _ (by simp only [site]; omega)
  known _ _ := guess_agreeOn _ _ _ _ (offset := 30 * ℓ) (by simp [site, start]) (by omega) (by simp only [site]; omega)
  below _ _ :=
    guess_agreeOn _ _ _ _ (offset := 60 * ℓ + 1 + i.val) (by simp [site]) (by simp only [site]; omega) (by omega)
  right _ := (true_guess_agreeOn (m := 3 * ℓ) (start ℓ j) (60 * ℓ + 1 + i) _).mono
    (by simp only [site]; omega) (by simp only [site]; omega)

/-- A run is named by its position `j` and by its guesses for the final key near 0, for the last round key above `j`,
and for the final key around `j`. -/
abbrev Run (E : Cipher) (ℓ : ℕ) : Type := ZMod E.n × (Fin (3 * ℓ) → F2) × (Fin (15 * ℓ) → F2) × (Fin (60 * ℓ + 1) → F2)

/-- One list of pairs is dealt out to the trials, and serves all runs and all tests. -/
def deal {Y : Type} (f : Fin (2 * N * (2 * (q + 1))) → Y) (a : Fin (2 * N)) (b : Fin 2) (c : Fin (q + 1)) : Y :=
  f (finProdFinEquiv (a, finProdFinEquiv (b, c)))

theorem deal_bijective {Y : Type} : Bijective (deal (N := N) (q := q) (Y := Y)) := by
  let e := ((Equiv.refl (Fin (2 * N))).prodCongr (finProdFinEquiv (m := 2) (n := q + 1))).trans finProdFinEquiv
  refine bijective_iff_has_inverse.2 ⟨fun P i => P (e.symm i).1 (e.symm i).2.1 (e.symm i).2.2,
    fun f => funext fun i => congrArg f (e.apply_symm_apply i), fun P => ?_⟩
  funext a b c
  exact congrArg (fun p => P p.1 p.2.1 p.2.2) (e.symm_apply_apply (a, b, c))

/-- Each run is a circuit. If all the tests for some position `j` decide, then the run with the true values finds the
final key. -/
theorem exists_runs (large : 3 ≤ ℓ) (test : ZMod E.n → Fin (E.n - (60 * ℓ + 1)) → Test E q N)
    (circ : ∀ j i, HasCirc (test j i) S) :
    ∃ A : Run E ℓ → E.View (2 * N * (2 * (q + 1))) → Block E.n,
      (∀ r, HasCirc (A r) (E.n * (2 ^ (3 * ℓ) * (S + 1) + 1))) ∧ ∀ ω P j,
        (∀ i, (knowledge large j i).Decides (test j i) (ω, deal P)) → ∃ r, A r (view ω P) = E.finalKey ω.1 := by
  choose A size finds using fun r : Run E ℓ =>
    exists_decoder (X := E.View (2 * N * (2 * (q + 1)))) (start ℓ r.1) (60 * ℓ + 1) (3 * ℓ)
      (fun i z => test r.1 i (((placed (E := E) 0 (-2) r.2.1, placed r.1 1 r.2.2.1, z.1), z.2.1), deal z.2.2))
      (fun i => (circ r.1 i).comp_proj (by unfold deal; fun_prop)) (bitsAt (start ℓ r.1) r.2.2.2)
  exact ⟨A, size, fun ω P j decides =>
    ⟨(j, trueBits _ 0 (-2) (E.finalKey ω.1), trueBits _ j 1 (E.roundKey E.last.succ ω.1),
      bitsFrom _ (start ℓ j) (E.finalKey ω.1)), finds _ _ _ (bitsAt_bitsFrom _ _ _) decides⟩⟩

variable [NeZero q] (D : Distinguisher E q S)

/-- An advantage of `2 q n / 2 ^ m` gives some position the correlation that the tests need. -/
theorem Distinguisher.exists_position (large : m + 3 ≤ ℓ) (fits : 2 * ℓ ≤ E.n) {ω : E.Instance}
    (advantage : 2 * q * E.n / 2 ^ m ≤ D.advantage ω) : ∃ j, 1 / 2 ^ m ≤ D.correlation ω j (keyNearZero ℓ ω.1) := by
  obtain ⟨j, correlated⟩ := D.exists_correlation ω (κ₀ := keyNearZero ℓ ω.1) (placed_agreeOn _ _ (by omega)) fits
  have positive : (0 : ℝ) < q * E.n := by exact_mod_cast Nat.mul_pos (NeZero.pos q) (NeZero.pos E.n)
  have enough : 2 / 2 ^ m ≤ D.advantage ω / q / E.n := by
    rw [div_div, le_div_iff₀ positive]
    exact le_of_eq_of_le (by ring) advantage
  have redrawing : (8 / 2 ^ ℓ : ℝ) ≤ 1 / 2 ^ m :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ one_le_two large)).trans_eq
      (by rw [pow_add]; field_simp; norm_num)
  exact ⟨j, by linarith [div_eq_mul_one_div (2 : ℝ) (2 ^ m)]⟩

/-- The size of one run. -/
def runSize (N : ℕ) : ℕ := N * (N * (testSize N + 1) + 1)

/-- **Proposition 9.2.** Let `2 ^ m` bound the block length and the distinguisher's number of pairs. From `N ^ O(1)`
pairs, circuits of size `N ^ O(1)` compute a list of at most `N` blocks, where `N` need only exceed `2 ^ O(m)` and the
size of the distinguisher. Up to an error of `2 ^ (-m)`, the list contains the final key at least as often as the
distinguisher has the advantage `2 q n / 2 ^ m`. -/
theorem Distinguisher.exists_list (𝓛 : E.Ensemble) (large : 7 ≤ m) (fits : 960 * m < E.n) (hn : E.n ≤ 2 ^ m)
    (hq : q < 2 ^ m) (hS : S ≤ N) (hN : 2 ^ (1300 * m) ≤ N) :
    ∃ (Q : ℕ) (ι : Type) (_ : Fintype ι) (A : ι → E.View Q → Block E.n),
      Q ≤ 2 * N * (2 * N) ∧ Fintype.card ι ≤ N ∧ (∀ r, HasCirc (A r) (runSize N)) ∧
      (𝓛.instances.pr fun ω => 2 * q * E.n / 2 ^ m ≤ D.advantage ω) ≤
        ((E.keyRecovery 𝓛.matrices Q).pr fun x => ∃ r, A r x.1 = E.finalKey x.2) + 1 / 2 ^ m := by
  have le {a : ℕ} (h : a ≤ 1300 * m) : 2 ^ a ≤ N := (Nat.pow_le_pow_right two_pos h).trans hN
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = 16 * m := ⟨_, rfl⟩
  have three : 3 ≤ ℓ := by omega
  choose test circ reliable using fun j i =>
    D.exists_reliable_test 𝓛 (σ := site three j i) (knowledge three j i) hℓ large hn hq hS (le (by omega))
  obtain ⟨A, size, finds⟩ := exists_runs three test circ
  refine ⟨_, Run E ℓ, inferInstance, A, ?_, ?_, fun r => (size r).mono ?_, ?_⟩
  · gcongr
    exact hq.trans_le (le (by omega))
  · simp only [Run, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact (Nat.mul_le_mul_right _ hn).trans (by simp only [← pow_add]; exact le (by omega))
  · exact Nat.mul_le_mul (hn.trans (le (by omega))) (Nat.succ_le_succ (Nat.mul_le_mul_right _ (le (by omega))))
  -- on an instance with an advantage, the key is listed unless one of at most `n ^ 2` tests fails
  have failures := Law.pr_exists_le_card_mul_const _ fun j => Law.pr_exists_le_card_mul_const _ (reliable j)
  rw [← pr_select_plaintexts _ (law_bijective deal_bijective), ZMod.card, Fintype.card_fin] at failures
  rw [keyRecovery_eq, Law.pr_map, ← pr_ignore_plaintexts (X := Fin (2 * N * (2 * (q + 1))) → Block E.n)]
  refine (Law.pr_le_add _ fun x advantage => or_iff_not_imp_right.2 fun fine => ?_).trans
    (add_le_add le_rfl (failures.trans ?_))
  · obtain ⟨j, correlated⟩ := D.exists_position (ℓ := ℓ) (by omega) (by omega) advantage
    exact finds x.1 x.2 j fun i => by_contra fun undecided => fine ⟨j, i, correlated, undecided⟩
  · have hn : (E.n : ℝ) ≤ 2 ^ m := by exact_mod_cast hn
    calc _ ≤ (2 : ℝ) ^ m * (2 ^ m * (1 / 2 ^ m) ^ 3) := by gcongr; exact (Nat.cast_le.2 (Nat.sub_le _ _)).trans hn
      _ = _ := by field_simp

end CipherToDecoding.Search
