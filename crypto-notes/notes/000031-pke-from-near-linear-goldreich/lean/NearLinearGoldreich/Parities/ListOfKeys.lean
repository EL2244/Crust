import NearLinearGoldreich.Parities.Attempt
import ThreeXors.AnyPredicate.ToParities.SearchAndDecisionProblems

/-! # A distinguisher gives a list of keys (Lemma 7.1)

`Lists P v M L s Good δ`, from Three XORs, says that a probabilistic circuit of size s reads M samples of the randomized
predicate P and outputs a list of keys indexed by L. For every good key, the list contains it except with probability δ.
The predicate `par k ν` is the parity of k bits plus the noise bit ν. -/
open scoped Classical

set_option synthInstance.maxSize 2048
noncomputable section
namespace NearLinearGoldreich.Recovery
open Finset Function Pke Pke.WeakPrfs.Lin
open NoisyPredicate (par)

variable {v k M τ : ℕ} {N : Type} [Finite N] [Nonempty N] {ν : N → F2}

/-- Repeating an attempt with fresh samples. -/
theorem lists_of_attempt {I L C : Type} [Fintype I] [Fintype L] [Finite C] [Nonempty C] {c B : ℕ} {p : ℝ}
    (F : C → (I → Tuple v k × F2) → L → Secret v) (small : ∀ coins l, Small τ c (F coins · l))
    (succeeds : ∀ x, p ≤ (unif (C × (I → Tuple v k × N))).pr fun w => ∃ l, F w.1 (fun i => sample ν x (w.2 i)) l = x)
    (often : 4 ≤ B * p) (samples : B * Fintype.card I ≤ M) (big : 16 ≤ 2 ^ τ) (few : Fintype.card (Fin B × L) ≤ 2 ^ τ) :
    NoisyPredicate.Lists (par k ν) v M (Fin B × L) ((2 ^ τ) ^ (c + 1)) (fun _ => True) ((1 / 2) ^ 4) := by
  obtain ⟨e⟩ : Nonempty (Fin B × I ↪ Fin M) := Embedding.nonempty_of_card_le (by simpa using samples)
  refine ⟨Fin B → C, inferInstance, inferInstance, fun coins s l => F (coins l.1) (fun i => (s.1 (e (l.1, i)), s.2 (e (l.1, i)))) l.2,
    fun coins => Small.pi few (fun l big => (small (coins l.1) l.2 big).comp_proj (by fun_prop)) big, fun x _ => ?_⟩
  let regroup : (Fin B → C) × (Fin B × I → Tuple v k × N) ≃ (Fin B → C × (I → Tuple v k × N)) :=
    ⟨fun w b => (w.1 b, fun i => w.2 (b, i)), fun w => (fun b => (w b).1, fun q => (w q.1).2 q.2), fun _ => rfl, fun _ => rfl⟩
  have some := some_trial (I := Fin B) (k := 4) (succeeds x) (by simpa using often)
  rw [← pr_of_law ((law_comp_snd (fun _ => law_restrict e.injective) regroup).trans (law_bijective regroup.bijective))] at some
  exact some.trans (Law.pr_mono _ fun w ⟨b, l, found⟩ => ⟨(b, l), found⟩)

/-- **Lemma 7.1.** Suppose that Par, with pointers for 2h parities of r + 1 bits, is not hard at level E. Then a circuit of
size 2^O(v r h) lists the key of such parities. Their number M depends on m and on their bias 1/Q, but not on E. -/
theorem list_of_keys {m m' r K h E Q : ℕ} {b : ℝ} (b0 : 0 < b) (noisier : 4 * b ≤ bias ν) (noise : 1 ≤ bias ν * Q)
    (level : m + E + 1 ≤ 2 * h) (pointers : 2 * h * (r + 1) ≤ K) (batch : m ≤ m') (votes : 128 * (v + 1) * Q ^ 2 * 2 ^ v ≤ 2 ^ m')
    (samples : 2 ^ (m' + 14) ≤ M) (size : 2 * h * ((r + 1) * v) + 10 * h + m' + v + 14 ≤ τ)
    (easy : ¬ParitiesHard m v K b (2 ^ E) (lv E)) :
    ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ 2 ^ τ ∧ NoisyPredicate.Lists (par (r + 1) ν) v M L ((2 ^ τ) ^ 51) (fun _ => True) ((1 / 2) ^ 4) := by
  have pow {i j : ℕ} (le : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos le
  have card (n : ℕ) : Fintype.card (V n) = 2 ^ n := by simp
  have tuples : Fintype.card (Fin (2 * h) → Tuple v (r + 1)) = 2 ^ (2 * h * ((r + 1) * v)) := by rw [card_eq_two_pow_len]; simp
  have tuple : (r + 1) * v ≤ 2 * h * ((r + 1) * v) := Nat.le_mul_of_pos_left _ (by omega)
  have advantage : (2 : ℝ) ^ m * (2 / 4 ^ h) ≤ lv E := by
    have : (2 : ℝ) ^ (m + E + 1) ≤ 4 ^ h := by exact_mod_cast (pow level).trans_eq (pow_mul 2 2 h)
    rw [lv, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    rw [pow_succ, pow_add] at this
    linarith
  -- If there is no such list, then no predictor works, and so Par is hard.
  by_contra none
  refine easy fun Coin _ _ e rate => (paritiesHard_of_unpredictable (τ := τ) (δ := 2 / 4 ^ h) (by positivity) pointers ?_ (by omega)
    (fun Coin _ _ e he A hA => le_of_not_gt fun works => none ?_) Coin e rate).mono le_rfl advantage
  · have := pow (show m + E + 1 ≤ τ by omega)
    have := pow (m.le_add_right E)
    have := pow (E.le_add_left m)
    omega
  obtain ⟨N', _, _, f, hf⟩ := exists_further_noise (ν := ν) (e := e) (by linarith) (by linarith)
  have ν0 : 0 < bias ν := by linarith
  have strong : |bias f| ≤ 1 / 4 :=
    abs_le.2 ⟨le_of_mul_le_mul_left (by linarith) ν0, le_of_mul_le_mul_left (by linarith) ν0⟩
  rw [noiseString_add hf] at works
  have few : Fintype.card (Fin (2 ^ 13) × Fin (256 ^ h) × Fin (2 * h) × (Fin (2 * h) → Tuple v (r + 1)) × V v × F2) ≤ 2 ^ τ := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [tuples, card, ZMod.card, show 256 ^ h = 2 ^ (8 * h) from (pow_mul 2 8 h).symm]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le))).trans ?_
    rw [← pow_succ, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    exact pow (by omega)
  refine ⟨_, _, few, lists_of_attempt (I := V m ⊕ V m')
    (fun (coins : Secret v × (Fin (256 ^ h) → (Fin (2 * h) → Component (V m) v (r + 1)) × (V m → N'))) s l =>
      candidate A coins.1 (coins.2 l.1).1 (fun α => f ((coins.2 l.1).2 α)) s l.2)
    (fun coins l => small_candidate hA ((card m).trans_le (pow (by omega))) ?_ (by omega) (by omega) _ _ _ _)
    (attempt_succeeds noise strong (by omega) (votes.trans (card m').ge) works.le) (by norm_num) ?_ (pow (i := 4) (by omega)) few⟩
  · rw [Fintype.card_prod, Fintype.card_prod, tuples, card, ZMod.card, ← pow_succ, ← pow_add]
    exact pow (by omega)
  · have := pow batch
    rw [Fintype.card_sum, card, card]
    rw [pow_add] at samples
    omega

end NearLinearGoldreich.Recovery
