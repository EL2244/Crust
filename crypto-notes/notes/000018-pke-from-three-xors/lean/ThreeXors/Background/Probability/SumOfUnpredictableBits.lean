import Mathlib
import Foundations.Bits.DegreeSmul
import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Math.Growth
import Foundations.Notions.EveryLength
import Foundations.Prob.Hiding
import Foundations.Prob.Hits
import Foundations.Prob.Independent
import Foundations.Prob.MapsIn
import Foundations.Prob.Plant
import Foundations.Prob.XorLemma
import Foundations.Extra

/-! # The XOR lemma for a hidden bit

Parts (a) to (c) of Lemma 12.28, with a larger loss in size. A bit is unpredictable from a view if it has small
correlation with every small circuit applied to the view (`XUnc`). For a sum of independent copies the correlations
multiply, up to a small error (`x_sum`). An unpredictable bit is indistinguishable from a uniform one, given the view
(`unpredictable_indist_uniform`). -/

open scoped Classical

namespace Pke.LocalGenerators

variable {Ω Ξ X Y : Type} [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ] [Bits X] [Bits Y] {s : ℕ} {θ ρ : ℝ}

/-- The bit f is (s, ρ)-unpredictable from the view v (Section 12.5): its correlation with every circuit of size s on
the view is at most ρ. The view need not determine the bit. -/
def XUnc (s : ℕ) (ρ : ℝ) (v : Ω → X) (f : Ω → F2) : Prop :=
  ∀ C : X → F2, HasCirc C s → |(unif Ω).ex fun ω => F2.sign (C (v ω) + f ω)| ≤ ρ

/-- A bit remains unpredictable from anything that is computed from the view, at the cost of the size of that
computation. -/
theorem XUnc.comp {v : Ω → X} {f : Ω → F2} {t : ℕ} (h : XUnc (s + t) ρ v f) {π : X → Y} (hπ : HasCirc π t) :
    XUnc s ρ (fun ω => π (v ω)) f := fun C hC => h (fun x => C (π x)) (hC.comp hπ)

/-- If f is unpredictable with correlation θ, then it has correlation at most θρ with any function, bounded by ρ, of the
number of ones among m small tests on the view. The reason is that the best choice of signs for the counts is a
symmetric function, which has a small circuit. -/
theorem correlation_with_count_le {v : Ω → X} {f : Ω → F2} {m : ℕ} (hf : XUnc (m * s + 16 * (2 * m + 3) ^ 3) θ v f)
    {b : X → Fin m → F2} (hb : ∀ l, HasCirc (fun x => b x l) s) {h : ℕ → ℝ} (hρ : ∀ c, |h c| ≤ ρ) :
    |(unif Ω).ex fun ω => h (Finset.univ.filter fun l => b (v ω) l = 1).card * F2.sign (f ω)| ≤ θ * ρ := by
  -- The worst h takes only the values ±ρ. Let φ give its sign at each count.
  obtain ⟨φ, hφ⟩ := (unif Ω).exists_abs_ex_comp_mul_le (S := Finset.range (m + 1))
    (c := fun ω => (Finset.univ.filter fun l => b (v ω) l = 1).card)
    (fun x => Finset.mem_range_succ_iff.2 ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m)))
    fun ω => F2.sign (f ω)
  -- A function of the count is symmetric in the m tests, so it has a small circuit.
  have size : HasCirc (fun x => φ (Finset.univ.filter fun l => b x l = 1).card) (m * s + 16 * (2 * m + 3) ^ 3) := by
    refine (((HasThr.symm φ).hasCirc.comp (HasCirc.pi_const hb)).mono ?_)
    rw [Fintype.card_fin, add_comm]
    calc _ = m * s + 16 * ((2 * m + 2) * (2 * m + 3) ^ 2) := by ring
      _ ≤ m * s + 16 * ((2 * m + 3) * (2 * m + 3) ^ 2) := by gcongr; omega
      _ = _ := by ring
  -- That circuit has correlation at most θ with f.
  refine (hφ h ρ hρ).trans ?_
  simp only [← F2.sign_add]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (hf (fun x => φ (Finset.univ.filter fun l => b x l = 1).card) size))
    ((abs_nonneg _).trans (hρ 0))

/-- A form of Lemma 12.28(a): for the sum of two independent unpredictable bits, the bounds on the correlation multiply,
up to 1/M. The proof estimates the correlation with the second bit from M² fixed samples, and that estimate is a
function of a count. -/
theorem unpredictable_add {v : Ω → X} {f : Ω → F2} {w : Ξ → Y} {g : Ξ → F2} {M : ℕ} (hM : 0 < M)
    (hf : XUnc (M ^ 2 * (s + 1) + 16 * (2 * M ^ 2 + 3) ^ 3) θ v f) (hg : XUnc s ρ w g) :
    XUnc s (θ * ρ + 1 / M) (fun p : Ω × Ξ => (v p.1, w p.2)) fun p => f p.1 + g p.2 := by
  intro C hC
  -- T x is the correlation of the test with the second bit, when the first coins are fixed to x. So |T x| ≤ ρ.
  let T (x : Ω) : ℝ := (unif Ξ).ex fun y => F2.sign (C (v x, w y) + g y)
  have hT (x : Ω) : |T x| ≤ ρ := hg (fun y => C (v x, y)) (hC.comp_proj (f := fun y => (v x, y)) (by fun_prop))
  -- What has to be bounded is the correlation of T with the first bit.
  have goal : ((unif (Ω × Ξ)).ex fun p => F2.sign (C (v p.1, w p.2) + (f p.1 + g p.2))) =
      (unif Ω).ex fun x => T x * F2.sign (f x) := by
    rw [ex_unif_pair]
    refine congrArg _ (funext fun x => ?_)
    rw [mul_comm, ← Law.ex_const_mul]
    refine congrArg _ (funext fun y => ?_)
    show F2.sign (C (v x, w y) + (f x + g y)) = _
    rw [add_left_comm, F2.sign_add]
  -- Fix M² samples of the second coins whose average estimates T to within 1/M in the mean.
  obtain ⟨y, hy⟩ := (unif (Fin (M ^ 2) → Ξ)).exists_le_ex fun y =>
    (unif Ω).ex fun x => |(∑ l, F2.sign (C (v x, w (y l)) + g (y l))) / M ^ 2 - T x|
  replace hy := hy.trans <| (Law.ex_comm _ _ _).trans_le <| (unif Ω).ex_le_const fun x =>
    ex_abs_mean_sub_le (fun y => (F2.abs_sign (C (v x, w y) + g y)).le) hM (Fintype.card_fin _)
  -- The estimate depends only on how many of these M² small tests accept.
  let b (x : X) (l : Fin (M ^ 2)) : F2 := C (x, w (y l)) + g (y l)
  have hb (l : Fin (M ^ 2)) : HasCirc (fun x => b x l) (s + 1) := by
    simpa using (hC.comp_proj (f := fun x => (x, w (y l))) (by fun_prop)).add
      ((IsProj.const (g (y l))).hasCirc (s := 0))
  -- As a function h of that count, it may be clipped to [−ρ, ρ], which brings it no further from T.
  let h (c : ℕ) : ℝ := max (-ρ) (min ρ (((M ^ 2 : ℕ) - 2 * c) / M ^ 2))
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans (hT (Classical.arbitrary Ω))
  have hh (c : ℕ) : |h c| ≤ ρ := abs_le.2 ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩
  -- So the estimate has correlation at most θρ with the first bit, and that of T differs by at most 1/M.
  have small := correlation_with_count_le hf hb hh
  have close : |((unif Ω).ex fun x => T x * F2.sign (f x)) -
      (unif Ω).ex fun x => h (Finset.univ.filter fun l => b (v x) l = 1).card * F2.sign (f x)| ≤ 1 / M := by
    refine ((unif Ω).abs_ex_sub_le fun x => ?_).trans hy
    rw [← sub_mul, abs_mul, F2.abs_sign, mul_one, abs_sub_comm _ (T x), F2.sum_sign, Fintype.card_fin]
    exact abs_sub_max_min_le (hT x) _
  rw [goal]
  linarith [abs_sub_abs_le_abs_sub ((unif Ω).ex fun x => T x * F2.sign (f x))
    ((unif Ω).ex fun x => h (Finset.univ.filter fun l => b (v x) l = 1).card * F2.sign (f x))]

/-- A form of Lemma 12.28(b): the sum of N independent copies of a bit with correlation θ has correlation at most θ^N +
N/M, given all the views. -/
theorem x_sum {v : Ω → X} {f : Ω → F2} {M : ℕ} (hM : 0 < M) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hf : XUnc (M ^ 2 * (s + 1) + 16 * (2 * M ^ 2 + 3) ^ 3) θ v f) (N : ℕ) :
    XUnc s (θ ^ N + N / M) (fun (x : Fin N → Ω) i => v (x i)) fun x => ∑ i, f (x i) := by
  induction N with
  | zero =>
    intro C _
    simpa using (unif _).abs_ex_sub_const_le (b := 0) fun x => by rw [sub_zero, F2.abs_sign (C fun i => v (x i))]
  | succ N ih =>
    intro C hC
    -- Apply the case of two bits to the first copy and the sum of the other N.
    have pc : IsProj fun p : X × (Fin N → X) => (Fin.cons p.1 p.2 : Fin (N + 1) → X) :=
      IsProj.cons IsProj.id.fst IsProj.id.snd
    have step := unpredictable_add hM hf ih (fun p => C (Fin.cons p.1 p.2)) (hC.comp_proj pc)
    -- Split the N + 1 coins into the first and the rest.
    have e : ((unif (Fin (N + 1) → Ω)).ex fun x => F2.sign (C (fun i => v (x i)) + ∑ i, f (x i))) =
        (unif (Ω × (Fin N → Ω))).ex fun p =>
          F2.sign (C (Fin.cons (v p.1) fun i => v (p.2 i)) + (f p.1 + ∑ i, f (p.2 i))) := by
      rw [← law_bijective (Fin.consEquiv fun _ : Fin (N + 1) => Ω).bijective]
      show (unif (Ω × (Fin N → Ω))).ex _ = _
      refine congrArg _ (funext fun p => ?_)
      show F2.sign (C (fun i => v ((Fin.cons p.1 p.2 : Fin (N + 1) → Ω) i)) +
        ∑ i, f ((Fin.cons p.1 p.2 : Fin (N + 1) → Ω) i)) = _
      rw [Fin.sum_univ_succ]
      congr 3
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
    rw [e]
    refine step.trans ?_
    -- θ(θ^N + N/M) + 1/M ≤ θ^(N + 1) + (N + 1)/M.
    have : θ * (N / M) ≤ N / M := mul_le_of_le_one_left (by positivity) h1
    rw [pow_succ', Nat.cast_succ, add_div]
    linarith

/-- Next to its view, an unpredictable bit is indistinguishable from its negation (Lemma 12.28(c)). -/
theorem x_flip {v : Ω → X} {g : Ω → F2} (h : XUnc s ρ v g) :
    (law fun y => (v y, g y)) ≈[s, ρ] law fun y => (v y, g y + 1) := by
  intro D hD
  -- The advantage of D is half the difference of the correlations of the tests D(·, 1) and D(·, 0) with the bit.
  have h0 := h (fun y => D (y, 0)) (hD.comp_proj (f := fun y => (y, 0)) (by fun_prop))
  have h1 := h (fun y => D (y, 1)) (hD.comp_proj (f := fun y => (y, 1)) (by fun_prop))
  have point (y : Ω) : ((if D (v y, g y) = 1 then 1 else 0) - if D (v y, g y + 1) = 1 then 1 else 0) =
      1 / 2 * F2.sign (D (v y, 1) + g y) - 1 / 2 * F2.sign (D (v y, 0) + g y) := by
    rcases F2.eq_zero_or_one (g y) with e | e <;> rcases F2.eq_zero_or_one (D (v y, 0)) with e0 | e0 <;>
      rcases F2.eq_zero_or_one (D (v y, 1)) with e1 | e1 <;> norm_num [e, e0, e1, CharTwo.add_self_eq_zero]
  rw [pr_law, pr_law, Law.pr_eq, Law.pr_eq, ← Law.ex_sub]
  simp only [point, Law.ex_sub, Law.ex_const_mul]
  rw [abs_le] at h0 h1 ⊢
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-- Next to its view, an unpredictable bit is indistinguishable from a uniform bit (Lemma 12.28(c), with ρ in place of
ρ/2). -/
theorem unpredictable_indist_uniform {v : Ω → X} {g : Ω → F2} (h : XUnc s ρ v g) :
    (law fun y => (v y, g y)) ≈[s, ρ] law fun p : Ω × F2 => (v p.1, p.2) := by
  -- A uniform bit is g plus a uniform bit b. Fix b: either nothing changes, or the bit is negated.
  have e1 : (law fun y => (v y, g y)) = law fun p : Ω × F2 => (v p.1, g p.1) := (law_fst fun y => (v y, g y)).symm
  have e2 : (law fun p : Ω × F2 => (v p.1, g p.1 + p.2)) = law fun p : Ω × F2 => (v p.1, p.2) :=
    law_comp_snd (e := fun y b => g y + b) (fun y => law_add_left (g y)) fun p => (v p.1, p.2)
  rw [e1, ← e2]
  refine Indist.law_prod' fun b => ?_
  rcases F2.eq_zero_or_one b with rfl | rfl
  · exact (Indist.of_eq (law_congr fun y => by simp)).mono le_rfl (x_flip h).nonneg
  · exact x_flip h

end Pke.LocalGenerators
