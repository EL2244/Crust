import Foundations.Math.Growth
import LearningDnf.Juntas.Combiner

/-! # A combiner for all settings

A larger attacker needs a larger setting of the Three XORs scheme, and we cannot tell from which length on a setting is
secure. So we run them all. The paper takes every setting that fits into the running time. It is enough to take the
settings (W, j) = (2^s, 4s), each with the longest scale that fits. -/

noncomputable section
namespace LearningDnf.Juntas
open Pke Pke.Unif Pke.GeneralProof Filter
open Pke.WeakPrfs.Lin (lv lv_le)

/-- The absolute constant κ of the Three XORs scheme. -/
abbrev κ₀ : ℕ := IndependentFactors.Sig.ka

theorem six_le_E (κ : ℕ) : 6 ≤ Generic.E κ := six_le κ _

theorem U_pow (κ s k : ℕ) : Generic.U κ (4 * s) ^ k = 2 ^ (s * (4 * k * Generic.E κ)) := by
  rw [Generic.U, ← pow_mul, ← pow_mul]; congr 1; ring

/-- Setting number s, with the largest scale m for which the scheme's tables have U² m ≤ N coordinates. -/
def setting (s N : ℕ) : ℕ × ℕ × ℕ := (2 ^ s, 4 * s, N / U (4 * s) ^ 2)

/-- The last setting with U⁴ ≤ N. -/
def lastSetting (N : ℕ) : ℕ := N.log2 / (4 * 4 * Generic.E κ₀)

theorem le_lastSetting {s N : ℕ} (pos : 0 < N) : s ≤ lastSetting N ↔ U (4 * s) ^ 4 ≤ N := by
  rw [lastSetting, Nat.le_div_iff_mul_le (by have := six_le_E κ₀; omega), Nat.le_log2 pos.ne', ← U_pow]

theorem U_pos (j k : ℕ) : 0 < U j ^ k := Nat.pow_pos (Nat.pow_pos j.two_pow_pos)

/-- Up to the last setting, the scale m is at least about the square root of N. -/
theorem scale_is_large {s N : ℕ} (h : U (4 * s) ^ 4 ≤ N) :
    s ≤ N / U (4 * s) ^ 2 ∧ N < (N / U (4 * s) ^ 2 + 1) ^ 2 ∧ N ≤ 2 * (U (4 * s) ^ 2 * (N / U (4 * s) ^ 2)) := by
  have s_le : s ≤ U (4 * s) ^ 2 :=
    (U_pow κ₀ s 2) ▸ (Nat.le_mul_of_pos_right s (by have := six_le_E κ₀; omega)).trans Nat.lt_two_pow_self.le
  have pos := U_pos (4 * s) 2
  have le : U (4 * s) ^ 2 ≤ N / U (4 * s) ^ 2 := (Nat.le_div_iff_mul_le pos).2 (by rwa [← pow_add])
  have lt := Nat.lt_mul_div_succ N pos
  clear h
  generalize N / U (4 * s) ^ 2 = m at *
  generalize U (4 * s) ^ 2 = u at *
  exact ⟨s_le.trans le, by nlinarith, by nlinarith⟩

/-- Candidate i at the security parameter t: the setting nearest to i between s₀ and the last one, for N = log t. -/
def candidate (s₀ t i : ℕ) : ℕ × ℕ × ℕ :=
  let N := max t.log2 (U (4 * s₀) ^ 4)
  setting (max s₀ (min i (lastSetting N))) N

theorem candidate_eq (s₀ t i : ℕ) : ∃ s ≥ s₀, ∃ N ≥ t.log2, U (4 * s) ^ 4 ≤ N ∧ candidate s₀ t i = setting s N :=
  have pos : 0 < max t.log2 (U (4 * s₀) ^ 4) := (U_pos _ _).trans_le (le_max_right ..)
  ⟨_, le_max_left .., _, le_max_left ..,
    (le_lastSetting pos).1 (max_le ((le_lastSetting pos).2 (le_max_right ..)) (min_le_right i _)), rfl⟩

/-- The parameters of a candidate, and the length 2^(U² m) of its tables, are polynomial in t. -/
theorem candidate_time (s₀ : ℕ) :
    PTime candidateCode fun p => (args (candidate s₀ p.1 p.2), 2 ^ top (candidate s₀ p.1 p.2)) := by
  unfold candidate
  generalize U (4 * s₀) ^ 4 = N₀
  have ht : PTime candidateCode fun p => p.1 := (PTime.self : PTime (Coded.enc : ℕ → Unif.Tree) fun t => t).weaken
  have hi : PTime candidateCode fun p => p.2.val := PTime.finVal PTime.var
  have hN : PTime candidateCode fun p => max p.1.log2 N₀ := ht.log2.maxNat (.const _)
  have bound : PBound candidateCode fun p => 2 ^ max p.1.log2 N₀ :=
    ((ht.pbound.two_pow_of_le_log 1 fun _ => (one_mul _).ge).mul (.const (2 ^ N₀))).of_le fun _ => by
      rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (max_le (by omega) (by omega))
  have hs : PTime candidateCode fun p => max s₀ (min p.2.val (lastSetting (max p.1.log2 N₀))) :=
    (PTime.const s₀).maxNat (hi.minNat (hN.log2.divNat (.const _)))
  have hW := PTime.powNat (.const 2) hs <| (bound.mul (.const (2 ^ s₀))).of_le fun p => by
    have : lastSetting (max p.1.log2 N₀) ≤ max p.1.log2 N₀ := (Nat.div_le_self ..).trans (Nat.log2_le_self _)
    rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have hU := ((hW.two_pow_mul 4).powConst (Generic.E κ₀)).powConst 2
  have hm := hN.divNat hU
  exact (hW.cons (((PTime.const 4).mulNat hs).cons (hm.cons .nil))).pair
    (.powNat (.const 2) (hU.mulNat hm) (bound.two_pow_of_le fun _ => Nat.mul_div_le ..))

/-- The error 2^(-2^m) of every candidate is negligible in t. -/
theorem candidate_error (s₀ j : ℕ) : ∀ᶠ t : ℕ in atTop, ∀ i, t ^ j ≤ 2 ^ 2 ^ (candidate s₀ t i).2.2 := by
  obtain ⟨m₀, exponential⟩ := eventually_atTop.1 (eventually_mul_pow_le_two_pow_div j 2 one_pos)
  filter_upwards [tendsto_log2.eventually (eventually_ge_atTop (m₀ ^ 2))] with t large i
  obtain ⟨s, -, N, le, fits, eq⟩ := candidate_eq s₀ t i
  have root := (scale_is_large fits).2.1
  have exponential := exponential (N / U (4 * s) ^ 2) <|
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left two_ne_zero).1 ((large.trans le).trans_lt root))
  rw [Nat.div_one] at exponential
  rw [eq]
  refine (Nat.pow_le_pow_left Nat.lt_log2_self.le j).trans ?_
  rw [← pow_mul']
  exact Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left j (Nat.succ_le_of_lt (lt_of_le_of_lt le root))).trans exponential)

private theorem lv_le_of_le {S L : ℕ} (pos : 0 < S) (le : S ≤ 2 ^ L) : lv L ≤ 1 / S :=
  one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 le)

/-- **Lemma 11.7.** Suppose that for every q, infinitely many settings satisfy the scheme's hypothesis at the level q U²
z for all large scales z. Then there is encryption. -/
theorem passive_encryption_of_settings
    (h : ∀ q, ∃ᶠ s in atTop, ∀ᶠ z in atTop, Generic.Hypothesis κ₀ (2 ^ s) (4 * s) z (q * (Generic.U κ₀ (4 * s) ^ 2 * z))) :
    PassiveSchemeExists := by
  obtain ⟨c₀, a, -, ⟨ω, k, r, c, E, time, good⟩, -⟩ := eng
  obtain ⟨s₀, c₀_le, settings⟩ := along_ok c₀
  have admissible (t i) : Ok c₀ (candidate s₀ t i) := by
    obtain ⟨s, s_ge, N, -, fits, eq⟩ := candidate_eq s₀ t i
    exact eq ▸ ⟨settings s s_ge, (c₀_le.trans s_ge).trans (scale_is_large fits).1⟩
  refine passive_encryption_of_candidates (time.pull (fun p : Σ t, Fin t => ⟨_, admissible p.1 p.2⟩) (candidate_time s₀))
    (fun j => ?_) fun j => ?_
  · filter_upwards [candidate_error s₀ j, eventually_gt_atTop 0] with t error pos i
    exact le_trans (good _).1 (lv_le_of_le (Nat.pow_pos pos) (error i))
  -- Against the size t^j we use a setting s that works for q = 2a(2j + 3).
  obtain ⟨s, s_ge, hypothesis⟩ := frequently_atTop.1 (h (a * (2 * (j + 1) + 1) * 2)) s₀
  obtain ⟨z₀, hypothesis⟩ := eventually_atTop.1 hypothesis
  filter_upwards [candidate_error s₀ (j + 1), eventually_gt_atTop (s + 1),
    tendsto_log2.eventually (eventually_ge_atTop (U (4 * s) ^ 4)),
    tendsto_log2.eventually (eventually_ge_atTop ((z₀ + 1) * U (4 * s) ^ 2))] with t error t_gt fits long
  have log_pos : 0 < t.log2 := (U_pos _ _).trans_le fits
  have s_le := (le_lastSetting log_pos).2 fits
  have eq : candidate s₀ t s = setting s t.log2 := by
    simp only [candidate, max_eq_left ((le_lastSetting log_pos).1 (le_trans s_ge s_le)), min_eq_left s_le, max_eq_right s_ge]
  replace long := (Nat.le_div_iff_mul_le (U_pos _ _)).2 long
  have holds (z) (le : t.log2 / U (4 * s) ^ 2 ≤ z) :
      HypI κ₀ (2 ^ s) (4 * s) z (a * (2 * (j + 1) * t.log2 + top (setting s t.log2))) :=
    (hypIn padsIff shallowIn (by omega) (hypothesis z (by omega))).mono <|
      calc _ ≤ a * (2 * (j + 1) * t.log2 + t.log2) := Nat.mul_le_mul_left a (Nat.add_le_add_left (Nat.mul_div_le ..) _)
        _ = a * (2 * (j + 1) + 1) * t.log2 := by ring
        _ ≤ a * (2 * (j + 1) + 1) * (2 * (U (4 * s) ^ 2 * z)) :=
          Nat.mul_le_mul_left _ ((scale_is_large fits).2.2.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ le)))
        _ = _ := (mul_assoc ..).symm
  have secure := (good ⟨_, admissible t s⟩).2 (2 * (j + 1) * t.log2) <| by
    show Both (candidate s₀ t s) (a * (_ + top (candidate s₀ t s)))
    rw [eq]
    exact ⟨holds _ le_rfl, holds _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.two_pow_pos _)))⟩
  have size : t ^ (j + 1) ≤ 2 ^ (2 * (j + 1) * t.log2) := (Nat.pow_le_pow_left Nat.lt_log2_self.le _).trans <| by
    rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by clear * - log_pos; nlinarith)
  have pos : 0 < t ^ j := Nat.pow_pos (by omega)
  have double : 2 * t ^ j ≤ t ^ (j + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨⟨s, by omega⟩, _, le_trans (by omega) size, _, secure, ?_⟩
  refine (add_le_add (lv_le_of_le (by omega) (double.trans size))
    ((lv_le (Nat.le_succ _)).trans (lv_le_of_le (by omega) (double.trans (error s))))).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm, ← div_div, add_halves]

end LearningDnf.Juntas
