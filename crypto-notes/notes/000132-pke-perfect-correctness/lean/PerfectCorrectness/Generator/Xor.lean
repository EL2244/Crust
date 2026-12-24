import PerfectCorrectness.Generator.Hybrid
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Concentration.Chebyshev

/-!
# A generator from a mildly hard function

Each output bit is the XOR of `k` calls of `f`. The calls of all the bits form one design, so `f` may be exchanged for its
blur. The inputs of the `k` calls are shifted so as to be pairwise independent, and then one of them is likely to meet the
blur, which makes the output bit truly random. Pairwise independence is enough because `k` may be polynomially large.
-/

noncomputable section
namespace PerfectCorrectness.Generator
open Complexity Cryptography Finset NisanWigderson WeakDesign

variable {n b v t k : ℕ}

/-! ## Pairwise independent inputs -/

/-- The product of the vector `c` with the matrix whose antidiagonals are `a`. -/
def hankel (a : Str (n + v)) (c : Str v) : Str n := fun r => ∑ j : Fin v, a ⟨r + j, by omega⟩ * c j

/-- For `c ≠ 0` the product takes every value: the equations are triangular in the entries that meet the last 1 of `c`. -/
theorem hankel_surjective {c : Str v} (ne : c ≠ 0) (x : Str n) : ∃ a, hankel a c = x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
  obtain ⟨top, one, last⟩ := exists_max_image ({j | c j ≠ 0} : Finset (Fin v)) Fin.val ⟨j, mem_filter.2 ⟨mem_univ j, hj⟩⟩
  have one : c top = 1 := (F2.eq_zero_or_one _).resolve_left (mem_filter.1 one).2
  have solve (x : ℕ → F2) (n : ℕ) : ∃ a : ℕ → F2, ∀ r < n, ∑ j : Fin v, a (r + j) * c j = x r := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨gap, hgap⟩ : ∃ gap, ∑ j : Fin v, a (n + j) * c j + gap = x n := ⟨_, add_sub_cancel _ _⟩
      refine ⟨fun i => a i + if i = n + top then gap else 0, fun r hr => ?_⟩
      simp only [add_mul, sum_add_distrib]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with lt | rfl
      · rw [ha r lt, sum_eq_zero fun j _ => ?_, add_zero]
        by_cases zero : c j = 0
        · rw [zero, mul_zero]
        · have := last j (mem_filter.2 ⟨mem_univ j, zero⟩)
          rw [ite_eq_right (by omega), zero_mul]
      · simpa [Fin.val_inj, one] using hgap
  obtain ⟨a, ha⟩ := solve (fun r => if h : r < n then x ⟨r, h⟩ else 0) n
  exact ⟨fun i => a i, funext fun r => (ha r r.2).trans (dite_eq_left r.2)⟩

/-- A seed for the design, and a seed for the shifts. -/
abbrev Seeds (n b v : ℕ) : Type := Seed n b × Str (n + v)

/-- The input of the call that reads the positions `p` and has the number `c`. -/
def shiftedQuery (p : Choice n b) (c : ℕ) (s : Seeds n b v) : Str n := query p (hankel s.2 (bin v c)) s.1

theorem law_shiftedQuery (p : Choice n b) (c : ℕ) : law (shiftedQuery (v := v) p c) = unif (Str n) := by
  rw [law_prod']
  refine (congrArg _ (funext fun a => ?_)).trans (Law.bind_const _ _)
  exact (law_comp (law_coordinates (σ := fun r => (r, p r)) fun _ _ h => (Prod.mk.inj h).1) (· + hankel a (bin v c))).trans
    (law_add_right _)

theorem indep_shiftedQuery (p p' : Choice n b) {c c' : ℕ} (ne : bin v c ≠ bin v c') :
    (unif (Seeds n b v)).Indep (shiftedQuery p c) (shiftedQuery p' c') := by
  have additive (p : Choice n b) (c : ℕ) (s s' : Seeds n b v) :
      shiftedQuery p c (s + s') = shiftedQuery p c s + shiftedQuery p c s' := funext fun r => by
    simp only [shiftedQuery, query, hankel, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
    ring
  rw [Law.Indep, unif_map, unif_map, unif_map, law_shiftedQuery, law_shiftedQuery, unif_prod_unif]
  refine law_of_surjective (.mk' (fun s => (shiftedQuery p c s, shiftedQuery p' c' s)) fun s s' => by simp [additive])
    fun (x, x') => ?_
  obtain ⟨a, ha⟩ := hankel_surjective (sub_ne_zero.2 ne) (x - x')
  refine ⟨(fun q => x q.1 - hankel a (bin v c) q.1, a), Prod.ext (funext fun r => sub_add_cancel _ _) (funext fun r => ?_)⟩
  have difference := congrFun ha r
  simp only [hankel, Pi.sub_apply, mul_sub, sum_sub_distrib] at difference
  change x r - hankel a (bin v c) r + hankel a (bin v c') r = x' r
  unfold hankel
  linear_combination -difference

/-! ## The XOR of blurred calls is nearly uniform -/

theorem prod_one_sub_mul_le {ι : Type} (T : Finset ι) {w : ι → ℝ} (nonneg : ∀ i, 0 ≤ w i) (le_one : ∀ i, w i ≤ 1) :
    (∏ i ∈ T, (1 - w i)) * (1 + ∑ i ∈ T, w i) ≤ 1 := by
  refine (mul_le_mul (Real.prod_one_sub_le_exp_neg_sum T fun i _ => le_one i)
    ((add_comm _ _).trans_le (Real.add_one_le_exp _)) (add_nonneg zero_le_one (sum_nonneg fun i _ => nonneg i))
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- By Chebyshev's argument, pairwise independent inputs are unlikely all to miss the blur. -/
theorem ex_all_miss_le {Ω : Type} {ρ : Law Ω} {Z : Fin k → Ω → Str n} (uniform : ∀ c, ρ.map (Z c) = unif _)
    (pairwise : ∀ c c', c ≠ c' → ρ.Indep (Z c) (Z c')) {w : Str n → ℝ} (nonneg : ∀ y, 0 ≤ w y) (le_one : ∀ y, w y ≤ 1)
    {m : ℝ} (mean : k * (unif _).ex w = m) (pos : 0 < m) : (ρ.ex fun ω => ∏ c, (1 - w (Z c ω))) ≤ 3 / m := by
  have each (c : Fin k) : (ρ.ex fun ω => w (Z c ω)) = (unif _).ex w := by rw [← uniform c, Law.ex_map]
  have expected : (ρ.ex fun ω => ∑ c, w (Z c ω)) = m := by simp [Law.ex_sum, each, mean]
  have variance : (ρ.variance fun ω => ∑ c, w (Z c ω)) ≤ m := by
    have one : (unif _).variance w ≤ (unif _).ex w := by
      rw [Law.variance_eq]
      exact (sub_le_self _ (sq_nonneg _)).trans (Law.ex_mono _ fun y => by nlinarith [nonneg y, le_one y])
    rw [ρ.variance_sum_of_pairwise univ (fun _ => w) fun c _ c' _ => pairwise c c', ← mean]
    simpa [uniform] using mul_le_mul_of_nonneg_left one k.cast_nonneg
  have pointwise (ω : Ω) : (∏ c, (1 - w (Z c ω))) * m ^ 2 ≤ 2 * m + (∑ c, w (Z c ω) - m) ^ 2 := by
    have small := prod_one_sub_mul_le univ (fun c => nonneg (Z c ω)) fun c => le_one (Z c ω)
    have hP : 0 ≤ ∏ c, (1 - w (Z c ω)) := prod_nonneg fun c _ => sub_nonneg.2 (le_one _)
    have hW : 0 ≤ ∑ c, w (Z c ω) := sum_nonneg fun c _ => nonneg _
    generalize ∏ c, (1 - w (Z c ω)) = P at *
    generalize ∑ c, w (Z c ω) = W at *
    have le : P ≤ 1 := by linarith [mul_nonneg hP hW]
    linarith [mul_le_mul_of_nonneg_right le (sq_nonneg (W - m)), mul_nonneg hP (sq_nonneg W),
      mul_le_mul_of_nonneg_left small pos.le, mul_nonneg pos.le hP]
  have average := ρ.ex_mono pointwise
  rw [Law.variance, expected] at variance
  rw [Law.ex_mul_const, Law.ex_add, Law.ex_const] at average
  rw [le_div_iff₀ pos]
  exact le_of_mul_le_mul_right (by linarith) pos

variable {f : Str n → F2} {w : Str n → ℝ} {μ : Law (Str n → F2)}

/-- At fixed inputs, the XOR of independently blurred calls is uniform unless they all miss the blur. -/
theorem IsBlur.close_xor (blur : IsBlur f w μ) (y : Fin k → Str n) :
    Close (∏ c, (1 - w (y c))) ((μ.iid (Fin k)).map fun g => ∑ c, g c (y c)) (unif F2) := by
  have bias : |(μ.iid (Fin k)).ex fun g => bitSign (∑ c, g c (y c))| = ∏ c, (1 - w (y c)) := by
    simp only [bitSign_sum]
    rw [Law.ex_pi_prod (fun _ => μ) fun c g => bitSign (g (y c)), abs_prod]
    refine prod_congr rfl fun c _ => ?_
    simp [blur.mean (y c) bitSign, abs_mul, abs_bitSign, blur.le_one]
  intro E
  classical
  have affine (z : F2) : (if E z then 1 else 0 : ℝ) =
      (unif F2).pr E + ((if E 0 then 1 else 0) - (if E 1 then 1 else 0)) / 2 * bitSign z := by
    rw [Law.pr_eq, ex_unif_F2]
    rcases F2.eq_zero_or_one z with rfl | rfl <;> simp only [bitSign_zero, bitSign_one] <;> ring
  rw [Law.pr_eq (Law.map _ _), Law.ex_congr _ affine, Law.ex_add, Law.ex_const, add_sub_cancel_left, Law.ex_const_mul,
    Law.ex_map, abs_mul, ← bias]
  exact mul_le_of_le_one_left (abs_nonneg _) (by split_ifs <;> norm_num [abs_le])

/-! ## The generator -/

/-- The output when call `c` of bit `j` is answered by the function `g (j, c)`. The generator itself uses `f` for all. -/
def xorOfCalls (D : Fin t × Fin k → Choice n b) (g : Fin t × Fin k → Str n → F2) (s : Seeds n b v) : Str t :=
  fun j => ∑ c, g (j, c) (shiftedQuery (D (j, c)) c s)

/-- The seed and the output, when each call has its own function from `μ`. -/
def withOutput (v : ℕ) (D : Fin t × Fin k → Choice n b) (μ : Law (Str n → F2)) : Law (Seeds n b v × Str t) :=
  (μ.iid _).bind fun g => law fun s : Seeds n b v => (s, xorOfCalls D g s)

theorem withOutput_pure (D : Fin t × Fin k → Choice n b) (f : Str n → F2) :
    withOutput v D (.pure f) = law fun s => (s, xorOfCalls D (fun _ => f) s) := by
  simp [withOutput, Law.iid]

/-- The functions of the calls can be exchanged. -/
theorem IsDesign.indist_withOutput {D : Fin t × Fin k → Choice n b} {B S : ℕ} {γ : ℝ} {ν : Law (Str n → F2)}
    (design : IsDesign D B) (h : graph μ ≈[S + t * k + tablesSize (t * k) B n, γ] graph ν) :
    withOutput v D μ ≈[S, (t * k : ℕ) * γ] withOutput v D ν := by
  have shape (μ : Law (Str n → F2)) : withOutput v D μ = (unif (Str (n + v))).bind fun a =>
      ((μ.iid _).bind (calls D fun i => hankel a (bin v i.2))).map fun p => ((p.1, a), fun j => ∑ c, p.2 (j, c)) := by
    refine Law.ext' fun φ => ?_
    simp only [withOutput, calls, Law.ex_bind, Law.ex_map, ex_law]
    rw [(unif (Str (n + v))).ex_comm]
    exact Law.ex_congr _ fun g => (ex_unif_pair _).trans (Law.ex_comm ..)
  have card : Fintype.card (Fin t × Fin k) = t * k := by simp
  rw [shape, shape, ← card]
  refine .bind _ fun a => (design.exchange_all (S := S + t * k) _ (by rwa [card])).map
    (.prodMk (s := 0) (IsProj.hasCirc (by fun_prop)) (.pi_const fun j => .sum (s := 0) univ fun c _ =>
      IsProj.hasCirc (by fun_prop))) (by simp)

/-- With blurred functions, the output is nearly uniform even when the seed is known. -/
theorem IsBlur.close_withOutput (blur : IsBlur f w μ) (D : Fin t × Fin k → Choice n b) (numbered : k ≤ 2 ^ v) {m : ℝ}
    (pos : 0 < m) (dense : m ≤ k * (unif _).ex w) : Close (t * (3 / m)) (withOutput v D μ) (unif _) := by
  have shape : withOutput v D μ = (unif (Seeds n b v)).bind fun s =>
      (Law.pi fun j => (μ.iid (Fin k)).map fun g => ∑ c, g c (shiftedQuery (D (j, c)) c s)).map fun z => (s, z) := by
    refine Law.ext' fun φ => ?_
    simp only [withOutput, Law.pi_map, Law.ex_bind, Law.ex_map, ex_law]
    rw [Law.ex_comm, Law.iid, Law.pi_uncurry]
    rfl
  rw [shape, unif_prod (Ξ := Seeds n b v), unif_fun (Fin t)]
  refine (Close.bind_ex _ fun s => (Close.pi fun j => blur.close_xor fun c => shiftedQuery (D (j, c)) c s).map _).mono ?_
  have miss (j : Fin t) : ((unif (Seeds n b v)).ex fun s => ∏ c, (1 - w (shiftedQuery (D (j, c)) c s))) ≤ 3 / m :=
    (ex_all_miss_le (Z := fun c => shiftedQuery (D (j, c)) c) (fun c => law_shiftedQuery _ _)
      (fun c c' ne => indep_shiftedQuery _ _ fun eq => ne (Fin.ext (bin_injOn (c.2.trans_le numbered)
        (c'.2.trans_le numbered) eq))) blur.nonneg blur.le_one rfl (pos.trans_le dense)).trans (by gcongr)
  rw [Law.ex_sum]
  exact (sum_le_sum fun j _ => miss j).trans (by simp)

theorem ptime_xorOfCalls {α : Type} {e : α → Tree} {n b v t k : α → ℕ} {D : ∀ a, Fin (t a) × Fin (k a) → Choice (n a) (b a)}
    {f : ∀ a, Str (n a) → F2} {s : ∀ a, Seeds (n a) (b a) (v a)} (hn : PTime e n) (hv : PTime e v) (ht : PTime e t)
    (hk : PTime e k) (hD : PTime e D) (hf : PTime (ext e fun a => Str (n a)) fun p => f p.1 p.2) (hs : PTime e s) :
    PTime e fun a => xorOfCalls (D a) (fun _ => f a) (s a) := by
  unfold xorOfCalls shiftedQuery query hankel
  ptime

end PerfectCorrectness.Generator
