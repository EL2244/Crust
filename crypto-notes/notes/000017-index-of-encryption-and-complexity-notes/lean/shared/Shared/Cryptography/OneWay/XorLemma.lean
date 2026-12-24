import Shared.Cryptography.Indist
import Shared.Cryptography.OneWay.Counting
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Fourier.Cube

/-!
# Yao's XOR lemma

A law on `X × F2` gives a view and a hidden bit. If small circuits get the bit wrong with probability `η`, then their
correlation with the XOR of `N` independent hidden bits is about `(1 - 2 η) ^ N` at most. The proof is Levin's.
-/

noncomputable section
namespace Cryptography
open Complexity Finset

variable {X Y : Type} {s M : ℕ} {η ρ : ℝ}

theorem ex_bitSign_add_eq (μ : Law X) (a b : X → F2) :
    (μ.ex fun x => bitSign (a x + b x)) = 2 * (μ.pr fun x => a x = b x) - 1 := by
  simp only [bitSign_zmod, F2.add_eq_one_iff, ne_eq, ite_not, Law.ex_ite]
  ring

theorem sum_bitSign_eq {ι : Type} [Fintype ι] (b : ι → F2) :
    ∑ l, bitSign (b l) = Fintype.card ι - 2 * (#{l | b l = 1} : ℝ) := by
  have point (c : F2) : bitSign c = 1 - 2 * if c = 1 then 1 else 0 := by rw [bitSign_zmod]; split_ifs <;> norm_num
  simp only [point, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one]

/-- On average, the mean of `M ^ 2` samples is within `1 / M` of the expectation. -/
theorem ex_abs_sampleMean_sub_le (μ : Law X) {u : X → ℝ} (hu : ∀ x, |u x| ≤ 1) (hM : 0 < M) :
    ((μ.iid (Fin (M ^ 2))).ex fun x => |(∑ l, u (x l)) / M ^ 2 - μ.ex u|) ≤ 1 / M := by
  have pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have variance := Law.variance_pi_sum (fun _ : Fin (M ^ 2) => μ) univ fun _ => u
  rw [Law.variance, Law.ex_pi_sum (fun _ : Fin (M ^ 2) => μ) univ fun _ => u] at variance
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at variance
  have point (t : ℝ) : |t / M ^ 2 - μ.ex u| ^ 2 = (t - M ^ 2 * μ.ex u) ^ 2 / M ^ 4 := by rw [sq_abs]; field_simp
  refine (pow_le_pow_iff_left₀ (Law.ex_nonneg _ _ fun _ => abs_nonneg _) (by positivity) two_ne_zero).1
    ((Law.ex_sq_le _ _).trans ?_)
  simp only [point, Law.ex_div_const, variance]
  calc _ ≤ (M ^ 2 * 1 / M ^ 4 : ℝ) := by gcongr; exact μ.ex_sub_ex_sq_le hu
    _ = _ := by field_simp

/-- Clamping `t` to an interval moves it no farther from any point of that interval. -/
theorem abs_sub_clamp_le {T : ℝ} (h : |T| ≤ ρ) (t : ℝ) : |T - max (-ρ) (min ρ t)| ≤ |t - T| := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have := le_abs_self (t - T)
  have := neg_abs_le (t - T)
  have := abs_nonneg (t - T)
  rw [abs_le]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- One sample estimates a whole family of expectations well on average. -/
theorem exists_good_sample (μ : Law X) (ν : Law Y) (u : X → Y → ℝ) (hu : ∀ x y, |u x y| ≤ 1) (hM : 0 < M) :
    ∃ y : Fin (M ^ 2) → Y, (μ.ex fun x => |(∑ l, u x (y l)) / M ^ 2 - ν.ex (u x)|) ≤ 1 / M := by
  obtain ⟨y, hy⟩ := (ν.iid (Fin (M ^ 2))).exists_le_ex fun y => μ.ex fun x => |(∑ l, u x (y l)) / M ^ 2 - ν.ex (u x)|
  rw [Law.ex_comm (ν.iid (Fin (M ^ 2))) μ] at hy
  exact ⟨y, hy.trans (μ.ex_le_const fun x => ex_abs_sampleMean_sub_le ν (hu x) hM)⟩

variable [Bits X] [Bits Y] {μ : Law (X × F2)} {ν : Law (Y × F2)}

/-- No circuit of size `s` has correlation above `ρ` with the hidden bit. -/
def BitUncorrelated (μ : Law (X × F2)) (s : ℕ) (ρ : ℝ) : Prop :=
  ∀ C : X → F2, HasCirc C s → |μ.ex fun p => bitSign (C p.1 + p.2)| ≤ ρ

/-- A hard bit has small correlation with any bounded function of the number of ones that `m` small circuits output. -/
theorem Unpredictable.abs_ex_count_le {m : ℕ} (hard : Unpredictable μ (m * s + (m + 2) ^ 3) (1 - η)) {b : Fin m → X → F2}
    (hb : ∀ l, HasCirc (b l) s) {h : ℕ → ℝ} (hρ : ∀ c, |h c| ≤ ρ) :
    |μ.ex fun p => h #{l | b l p.1 = 1} * bitSign p.2| ≤ (1 - 2 * η) * ρ := by
  let e (k : ℕ) : ℝ := μ.ex fun p => if #{l | b l p.1 = 1} = k then bitSign p.2 else 0
  have split (h : ℕ → ℝ) : (μ.ex fun p => h #{l | b l p.1 = 1} * bitSign p.2) = ∑ k ∈ range (m + 1), h k * e k :=
    μ.ex_comp_mul (fun p => mem_range.2 (Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m)))) h _
  let φ (k : ℕ) : F2 := if 0 ≤ e k then 0 else 1
  have best : ∑ k ∈ range (m + 1), |e k| ≤ 1 - 2 * η := by
    have point (k : ℕ) : |e k| = bitSign (φ k) * e k := by
      simp only [φ]
      split_ifs with h
      · rw [bitSign_zero, one_mul, abs_of_nonneg h]
      · rw [bitSign_one, neg_one_mul, abs_of_neg (not_le.1 h)]
    simp only [point, ← split, ← bitSign_add, ex_bitSign_add_eq]
    linarith [hard _ (hasCirc_count hb (Fintype.card_fin m).le φ)]
  rw [split, mul_comm]
  calc _ ≤ ∑ k ∈ range (m + 1), ρ * |e k| := (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun k _ => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_right (hρ k) (abs_nonneg _)))
    _ ≤ _ := (mul_sum ..).ge.trans (mul_le_mul_of_nonneg_left best ((abs_nonneg _).trans (hρ 0)))

/-- Levin's isolation lemma. The correlation with the second bit, as a function of the first view, is estimated from a
sample that is wired into the circuit. -/
theorem Unpredictable.xor_pair (hard : Unpredictable μ (M ^ 2 * (s + 1) + (M ^ 2 + 2) ^ 3) (1 - η)) (hM : 0 < M)
    (other : BitUncorrelated ν s ρ) :
    BitUncorrelated (μ.bind fun p => ν.map fun q => ((p.1, q.1), p.2 + q.2)) s ((1 - 2 * η) * ρ + 1 / M) := by
  intro C hC
  have unit (c : F2) : |bitSign c| = 1 := by rcases bitSign_eq_or c with h | h <;> simp [h]
  let T (x : X) : ℝ := ν.ex fun q => bitSign (C (x, q.1) + q.2)
  have hT (x : X) : |T x| ≤ ρ := other _ (hC.comp_proj (f := fun y => (x, y)) (by fun_prop))
  obtain ⟨y, hy⟩ := exists_good_sample μ ν (fun p q => bitSign (C (p.1, q.1) + q.2)) (fun _ _ => (unit _).le) hM
  let b (l : Fin (M ^ 2)) (x : X) : F2 := C (x, (y l).1) + (y l).2
  have hb (l : Fin (M ^ 2)) : HasCirc (b l) (s + 1) :=
    (hC.comp_proj (f := fun x => (x, (y l).1)) (by fun_prop)).op (· + ·) ((IsProj.const (y l).2).hasCirc (s := 0))
  let h (c : ℕ) : ℝ := max (-ρ) (min ρ (((M ^ 2 : ℕ) - 2 * c) / M ^ 2))
  have hρ : 0 ≤ ρ := μ.nonempty.elim fun p => (abs_nonneg _).trans (hT p.1)
  have small := hard.abs_ex_count_le hb (h := h) fun c => abs_le.2 ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩
  have close : |(μ.ex fun p => T p.1 * bitSign p.2) - μ.ex fun p => h #{l | b l p.1 = 1} * bitSign p.2| ≤ 1 / M := by
    refine le_trans (μ.abs_ex_sub_le fun p => ?_) hy
    rw [← sub_mul, abs_mul, unit, mul_one, sum_bitSign_eq, Fintype.card_fin]
    exact abs_sub_clamp_le (hT p.1) (((M ^ 2 : ℕ) - 2 * (#{l | b l p.1 = 1} : ℕ)) / M ^ 2)
  have goal : (μ.ex fun p => ν.ex fun q => bitSign (C (p.1, q.1) + (p.2 + q.2))) = μ.ex fun p => T p.1 * bitSign p.2 := by
    simp only [T, ← Law.ex_mul_const, ← bitSign_add]
    exact μ.ex_congr fun p => ν.ex_congr fun q => congrArg bitSign (by ring)
  simp only [Law.ex_bind, Law.ex_map]
  rw [goal]
  linarith [abs_sub_abs_le_abs_sub (μ.ex fun p => T p.1 * bitSign p.2) (μ.ex fun p => h #{l | b l p.1 = 1} * bitSign p.2)]

/-- `N` independent views, with the XOR of their hidden bits. -/
def xorOfCopies (μ : Law (X × F2)) (N : ℕ) : Law ((Fin N → X) × F2) :=
  (μ.iid (Fin N)).map fun p => (fun i => (p i).1, ∑ i, (p i).2)

/-- **Yao's XOR lemma.** -/
theorem Unpredictable.xor (hard : Unpredictable μ (M ^ 2 * (s + 1) + (M ^ 2 + 2) ^ 3) (1 - η)) (hM : 0 < M) (h0 : 0 ≤ η)
    (N : ℕ) : BitUncorrelated (xorOfCopies μ N) s ((1 - 2 * η) ^ N + N / M) := by
  induction N with
  | zero =>
    intro C _
    exact Law.abs_ex_le_const _ fun p => by rcases bitSign_eq_or (C p.1 + p.2) with h | h <;> simp [h]
  | succ N ih =>
    intro C hC
    have step := hard.xor_pair hM ih (fun p => C (Fin.cons p.1 p.2)) (hC.comp_proj (IsProj.cons IsProj.id.fst IsProj.id.snd))
    have views (p : X × F2) (q : Fin N → X × F2) :
        (fun i => ((Fin.cons p q : Fin (N + 1) → X × F2) i).1) = Fin.cons p.1 fun i => (q i).1 :=
      funext fun i => by cases i using Fin.cases <;> simp
    simp only [xorOfCopies, Law.iid, Law.pi_finCons, Law.ex_bind, Law.ex_map, views, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ] at step ⊢
    have : 0 ≤ η * (N / M) := by positivity
    rw [pow_succ', Nat.cast_succ, add_div]
    linarith

theorem BitUncorrelated.unpredictable (h : BitUncorrelated μ s ρ) : Unpredictable μ s (1 / 2 + ρ / 2) := fun C hC => by
  have := (le_abs_self _).trans (h C hC)
  rw [ex_bitSign_add_eq] at this
  linarith

theorem BitUncorrelated.pseudorandomGiven (h : BitUncorrelated μ s ρ) : PseudorandomGiven μ s (ρ / 2) := fun D hD => by
  have h0 := abs_le.1 (h _ (hD.comp_proj (f := fun x => (x, 0)) (by fun_prop)))
  have h1 := abs_le.1 (h _ (hD.comp_proj (f := fun x => (x, 1)) (by fun_prop)))
  have point (p : X × F2) : (if D p = 1 then 1 else 0) - ((unif F2).pr fun u => D (p.1, u) = 1) =
      (bitSign (D (p.1, 1) + p.2) - bitSign (D (p.1, 0) + p.2)) / 4 := by
    obtain ⟨x, b⟩ := p
    simp only [Law.pr_eq, ex_unif_F2, bitSign_add]
    rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one (D (x, 0)) with e0 | e0 <;>
      rcases F2.eq_zero_or_one (D (x, 1)) with e1 | e1 <;> norm_num [e0, e1, bitSign_zero, bitSign_one]
  change |μ.pr (D · = 1) - μ.ex fun p => (unif F2).pr fun u => D (p.1, u) = 1| ≤ _
  rw [Law.pr_eq, ← Law.ex_sub, μ.ex_congr point, Law.ex_div_const, Law.ex_sub]
  exact abs_le.2 ⟨by linarith [h0.2, h1.1], by linarith [h0.1, h1.2]⟩

end Cryptography
