import CipherToDecoding.Cipher.Family
import CipherToDecoding.Search.Costs
import CipherToDecoding.Search.Lists
import CipherToDecoding.Search.Recover
import Shared.Probability.Duality.Minimax

/-!
# From key recovery to pseudorandomness

Section 9. Suppose that known pairs can be told from uniform ones under every dense distribution of instances. By the
minimax theorem, one random distinguisher then has an advantage on almost every instance. On such instances it yields a
short list that contains the key (`Search/Recover`), and `n / 4` pairs pick the key out of the list (`Search/Lists`).
-/

noncomputable section
namespace CipherToDecoding
open Complexity Cryptography Filter Shared Search

/-- **Minimax.** Either known pairs look uniform under some distribution of instances of density at most `C` in `ν`, or
one random distinguisher has an advantage on all but a fraction `1 / C` of the instances. -/
theorem Cipher.dense_or_distinguisher (E : Cipher) (ν : Law E.Instance) (q : ℕ) {C : ℕ} (hC : 0 < C) :
    (∃ μ : Law E.Instance, (∀ ω, μ.mass ω ≤ C * ν.mass ω) ∧ E.PairsLookUniform μ q q) ∨
      ∃ D : Distinguisher E q (q + 1), (ν.pr fun ω => D.advantage ω ≤ 2 * (1 / q)) < 1 / C := by
  have hC : (1 : ℝ) ≤ C := by exact_mod_cast hC
  let advantage (ω : E.Instance) (T : E.View q → F2) : ℝ :=
    ((unif _).ex fun P => bitSign (T (view ω P))) - (unif _).ex fun pairs => bitSign (T (E.entries ω.2, pairs))
  rcases minimax_dense ν (δ := 1 / C) (by positivity) ((div_le_one (by linarith)).2 hC)
    (HasCirc · (q + 1)) advantage (2 * (1 / q)) with ⟨μ, dense, secure⟩ | ⟨ρ, circ, wins⟩
  · refine .inl ⟨μ, fun ω => (div_le_iff₀' (by linarith)).1 (le_of_eq_of_le (by ring) (dense ω)), fun T hT => ?_⟩
    have direct := secure T (hT.mono q.le_succ)
    have negated := secure (T · + 1) (hT.op (· + ·) ((IsProj.const 1).hasCirc (s := 0)))
    simp only [advantage, bitSign_add, bitSign_one, Law.ex_mul_const] at direct negated
    simp only [Law.ex_bitSign, Law.ex_sub, Law.ex_const_mul, Law.ex_mul_const, Law.ex_const, view] at direct negated
    simp only [Law.pr_bind, Law.pr_map, Cipher.knownPairs, examples, pr_law]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine .inr ⟨⟨_, ρ, circ, fun _ => rfl⟩, lt_of_le_of_lt (Law.pr_mono _ fun ω h => le_of_eq_of_le ?_ h) wins⟩
    exact (Law.ex_sub _ _ _).trans (congrArg₂ _ (Law.ex_comm _ _ _) (Law.ex_comm _ _ _))

/-- A polynomial bound on the size and the data of the whole search. -/
def Search.totalSize (c N : ℕ) : ℕ := 2 * N * (2 * N) + N * (2 * (N ^ c + runSize N) + N) + N

theorem Search.polyBounded_totalSize (c : ℕ) : PolyBounded fun N => totalSize c N := by
  unfold totalSize runSize testSize estimateSize statisticSize
  fun_prop

/-- Lemma 9.3 at one block length. -/
theorem Cipher.exists_dense {E : Cipher} (𝓛 : E.Ensemble) {c q m N B C : ℕ} {δ : ℝ} (bounded : E.Bounded c)
    (hard : Unpredictable (E.keyRecovery 𝓛.matrices B) B (1 - δ)) (hC : 0 < C) (pos : 0 < q) (large : 7 ≤ m)
    (fits : 960 * m < E.n) (scale : q * q * E.n ≤ 2 ^ m) (hN : 2 ^ (1300 * m) ≤ N) (check : checkSize c E.n ≤ N)
    (size : totalSize c N ≤ B) (errors : 1 / C + 1 / 2 ^ m + ambiguity E.n ≤ δ) :
    ∃ μ : Law E.Instance, (∀ ω, μ.mass ω ≤ C * 𝓛.instances.mass ω) ∧ E.PairsLookUniform μ q q := by
  have : NeZero q := ⟨pos.ne'⟩
  have hq : q < 2 ^ m := by linarith [Nat.mul_le_mul (Nat.le_mul_self q) E.three_le]
  have hn : E.n ≤ 2 ^ m := (Nat.le_mul_of_pos_left _ (Nat.mul_pos pos pos)).trans scale
  have hm : 2 ^ m ≤ N := (Nat.pow_le_pow_right two_pos (by omega)).trans hN
  refine (E.dense_or_distinguisher 𝓛.instances q hC).resolve_right fun ⟨D, wins⟩ => ?_
  -- the distinguisher would put the key on a short list almost always
  obtain ⟨Q, ι, _, A, pairs, runs, sizes, listed⟩ := D.exists_list 𝓛 large fits hn hq (hq.trans_le hm) hN
  have enough : (2 * q * E.n / 2 ^ m : ℝ) ≤ 2 * (1 / q) := by
    have : (q * q * E.n : ℝ) ≤ 2 ^ m := by exact_mod_cast scale
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have cover := 𝓛.instances.pr_le_add (E := fun _ => True) (F := fun ω => D.advantage ω ≤ 2 * (1 / q))
    (G := fun ω => 2 * q * E.n / 2 ^ m ≤ D.advantage ω) fun ω _ => (le_total _ _).imp_right enough.trans
  rw [Law.pr_true] at cover
  -- but every short list misses the key with probability about `δ`
  rw [totalSize] at size
  have missed := pr_list_le 𝓛 bounded hard (by omega) (by omega) (fun r => bounded.finalKey.2.hasCirc.comp (sizes r))
    (le_trans (b := N * (2 * (N ^ c + runSize N) + N)) (by gcongr; omega) (by omega))
  simp only [Equiv.symm_apply_eq] at missed
  linarith

variable {y : ℝ} (E : Family y)

/-- Lemma 9.3 at each large block length by itself. -/
theorem Family.eventually_dense (𝓛 : ∀ i, (E.member i).Ensemble) {α α₀ δ : ℝ} (hδ : 0 < δ) (pos : 0 < α₀) (lt : α₀ < α)
    (one : α < 1) : ∃ C : ℕ, ∀ᶠ i in atTop,
      Unpredictable ((E.member i).keyRecovery (𝓛 i).matrices (subexp α (E.member i).n)) (subexp α (E.member i).n)
        (1 - δ) →
      ∃ μ : Law (E.member i).Instance, (∀ ω, μ.mass ω ≤ C * (𝓛 i).instances.mass ω) ∧
        (E.member i).PairsLookUniform μ (subexp α₀ (E.member i).n) (subexp α₀ (E.member i).n) := by
  obtain ⟨c, bounded⟩ := E.exists_bounded
  obtain ⟨C, hC⟩ := exists_nat_one_div_lt (show 0 < δ / 3 by positivity)
  -- we take `m = 3 ⌈n ^ α₀⌉` and `N = 2 ^ (1300 m)`
  have one₀ : α₀ < 1 := lt.trans one
  have large : ∀ᶠ n : ℕ in atTop, 7 ≤ 3 * ⌈(n : ℝ) ^ α₀⌉₊ := by growth
  have fits : ∀ᶠ n : ℕ in atTop, 960 * (3 * ⌈(n : ℝ) ^ α₀⌉₊) < n := by growth
  have error : ∀ᶠ n : ℕ in atTop, 1 / 2 ^ (3 * ⌈(n : ℝ) ^ α₀⌉₊) < δ / 3 := by growth
  have short := eventually_poly_le_two_pow .id pos
  have check := eventually_poly_le_two_pow (polyBounded_checkSize c) pos
  have size := eventually_poly_le_subexp (polyBounded_totalSize c) 3900 pos lt
  have unique := eventually_ambiguity_lt (show 0 < δ / 3 by positivity)
  have at_n {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) := E.tendsto_n.eventually h
  refine ⟨C + 1, ?_⟩
  filter_upwards [at_n large, at_n fits, at_n error, at_n short, at_n check, at_n size, at_n unique]
    with i large fits error short check size unique hard
  have pairs := subexp_le_two_pow α₀ (E.member i).n
  exact Cipher.exists_dense (𝓛 i) (bounded i) hard C.succ_pos (subexp_pos _ _) large fits
    ((Nat.mul_le_mul (Nat.mul_le_mul pairs pairs) short).trans_eq (by ring)) (Nat.pow_le_pow_right two_pos (by omega))
    (check.trans (Nat.pow_le_pow_right two_pos (by omega))) size (by push_cast; linarith)

/-- **Lemma 9.3.** If key recovery costs `2 ^ n ^ α`, then the cipher is pseudorandom on a dense distribution of
instances, at every smaller exponent. -/
theorem Family.pseudorandomOnDense (𝓛 : ∀ i, (E.member i).Ensemble) {α α₀ : ℝ}
    (h : KeyRecoveryHard E.member (subexp α) (subexp α) fun i => (𝓛 i).matrices) (pos : 0 < α₀) (lt : α₀ < α)
    (one : α < 1) : E.PseudorandomOnDense α₀ := by
  obtain ⟨δ, hδ, hard⟩ := h
  obtain ⟨C, dense⟩ := E.eventually_dense 𝓛 hδ pos lt one
  exact ⟨C, (dense.and hard).mono fun i h => ⟨𝓛 i, h.1 h.2⟩⟩

/-- With `n / 4` pairs, trying all keys almost always finds the right one. -/
theorem Family.exhaustive_search : ∃ B : ℕ → ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
    ¬Unpredictable ((E.member i).keyRecovery (unif _) ((E.member i).n / 4)) (B (E.member i).n) (1 - δ) := by
  obtain ⟨c, bounded⟩ := E.exists_bounded
  refine ⟨fun n => 2 ^ n * checkSize c n, fun δ pos => ?_⟩
  filter_upwards [E.tendsto_n.eventually (eventually_ambiguity_lt pos)] with i unique hard
  have := pr_list_le .uniform (bounded i) hard le_rfl le_rfl (A := fun K _ => K) (S := 0)
    (fun K => (IsProj.const K).hasCirc) (by simp)
  rw [Law.pr_eq_one _ fun x => ⟨x.2, rfl⟩] at this
  linarith

end CipherToDecoding
