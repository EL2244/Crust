import SharpSplitFormula
import PinRowChecker

/-! A checker, with its proof, for parameter rows of the sharper bound. -/
open Finset
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr)

/-- the bound on Pr Sp(T,ρ) -/
def spB (q p θ : ℕ) (E2 : ℕ → ℚ) (m ρ : ℕ) : ℚ := cS q p m * q ^ max ρ (3 * ρ + θ + 1 - m) * E2 m

namespace Row
variable (r : Row) (θ : ℕ) (e2n : ℕ → ℕ)
def m0 (ρ : ℕ) : ℕ := min (r.a - r.κ) (2 * ρ + θ + 1)
def tBase (ρ : ℕ) : ℕ := r.n * (r.n - 1) / 2 * (r.rt (r.κ + ρ) (r.a - ρ) r.κ (r.a - ρ - r.κ) 1 (r.L * (2 * ρ))
  (r.L * r.η * ρ) * r.en ρ)
def tSharp (ρ : ℕ) : ℕ := fc (r.m0 θ ρ) fun m => (r.p + 1) * (1 + (m + 1) * (m + 1 - 1) / 2) *
  (r.rt (r.κ + m) (r.a - ρ - 2) (r.a - r.κ - m) (r.a - ρ - 2 - (r.a - r.κ - m)) 1
    (r.L * max ρ (3 * ρ + θ + 1 - m)) (r.L * r.η * ρ) * e2n m)
def mq (ρ : ℕ) : ℕ := if r.tSharp θ e2n ρ ≤ r.tBase ρ then r.m0 θ ρ else 0
def sB2 : ℕ := sumN (fun ρ => if r.κ + ρ + 2 ≤ r.a then min (r.tSharp θ e2n ρ) (r.tBase ρ) else 0) r.t0
def finSharp : Prop := (1 ≤ r.L ∧ 2 ≤ r.D ∧ 2 ≤ r.D' ∧ r.κ + r.t0 ≤ r.a ∧ r.n ≤ (2 ^ r.L) ^ r.η ∧
    r.lτ ≤ r.lmu ∧ r.lτ ≤ r.L * r.η * r.D ∧ r.t0 ≤ r.g * r.nb ∧ 0 < r.p ∧ 1 ≤ θ) ∧
  r.k0 ^ 2 * r.sA / r.ed / (1 / 2 ^ r.lmu) ^ 2 +
    (((2 ^ r.L : ℕ) : ℚ) / ((2 ^ r.L : ℕ) - 1)) ^ (r.p + 2) * r.sB2 θ e2n / r.ed / (1 / 2 ^ r.lal) ≤ 1 / 2 ^ r.l0 ∧
  (r.rt (r.κ + r.t0) (r.a - r.t0) r.κ (r.a - r.t0 - r.κ) 1 (r.l1 + 30) (r.L * r.η * r.t0) : ℚ) /
    2 ^ (r.l1 + 30) + (1 / 2 ^ r.lal + (1 / 2 ^ r.lmu +
      r.ee / (((2 ^ r.L : ℕ) : ℚ) ^ r.η) ^ min (r.s0 + 1) r.D')) ≤ 1 / 2 ^ r.l1
instance : Decidable (r.finSharp θ e2n) := by unfold finSharp; infer_instance

structure OKSharp : Prop where
  par : Par (2 ^ r.L) r.η r.n r.κ r.a r.t0 r.D r.D' r.s0 r.mm r.ee r.τ (1 / 2 ^ r.lmu) (1 / 2 ^ r.lal)
  pin : ∀ Em : ℕ → ℚ → ℚ, (∀ δ om, 0 ≤ om → om ≤ 2 ^ r.lτ / 2 ^ (r.L * r.η * r.D) →
      0 ≤ Em δ om ∧ Em δ om ≤ r.en δ / r.ed) → ∀ E2 : ℕ → ℚ, (∀ m, 0 ≤ E2 m ∧ E2 m ≤ e2n m / r.ed) →
    pinP2 (2 ^ r.L) r.η r.n r.κ r.a r.t0 r.D r.mm r.ee r.τ (1 / 2 ^ r.lmu) (1 / 2 ^ r.lal) 0 Em
      (r.mq θ e2n) (fun ρ => spB (2 ^ r.L) r.p θ E2 (r.mq θ e2n ρ) ρ) ≤ 1 / 2 ^ r.l0
  proj : projP (2 ^ r.L) r.η r.n r.κ r.a r.t0 r.D' r.s0 r.ee (1 / 2 ^ r.lmu) (1 / 2 ^ r.lal) ≤ 1 / 2 ^ r.l1

theorem okSharp (h : r.tabs = true) (hb : ∀ b < r.nb, r.blk b = true) (hf : r.finSharp θ e2n) : r.OKSharp θ e2n := by
  obtain ⟨⟨a1, a2, a3, a4, a6, a7, a8, a9, a10, a11⟩, f1, f2⟩ := hf
  have e1 := r.ee1
  have om : r.ee / r.τ / (((2 ^ r.L : ℕ) : ℚ) ^ r.η) ^ r.D = 2 ^ r.lτ / 2 ^ (r.L * r.η * r.D) := by
    unfold τ; push_cast; rw [← pow_mul, ← pow_mul, mul_assoc]; field_simp
  have ed : 0 < r.ed := by unfold Row.ed; positivity
  have q1 : (0 : ℚ) < 2 ^ r.L - 1 := sub_pos.2 (one_lt_pow₀ (by norm_num) (by omega))
  have k : 0 ≤ r.k0 := by unfold k0; positivity
  refine ⟨⟨a2, a3, a4, fun σ u e => by unfold mm; omega, expB_quad (by positivity) ?_,
    by positivity, by positivity, ?_, div_le_self (by positivity) (one_le_pow₀ (by norm_num)), ?_⟩,
    fun Em hE E2 hE2 => le_trans ?_ f1, le_trans ?_ f2⟩
  · rw [div_le_one (by positivity)]; exact_mod_cast a6
  · unfold τ; gcongr; norm_num
  · rw [om, div_le_one (by positivity)]; gcongr; norm_num
  · unfold pinP2 epsPin2
    rw [zero_add, om]
    gcongr
    · have E := fun δ => hE δ _ (by positivity) le_rfl
      have s1 : ∀ σ : ℕ, ∑ c ∈ cls r.t0, (r.term c.1 c.2 : ℚ) * r.en (r.κ + σ + c.1) ≤
          ∑ b ∈ range r.nb, (tv r.RH b : ℚ) * r.en (r.κ + σ + (r.g * b + (r.g - 1))) := fun σ =>
        r.cls_blocks hb a9 (fun s => r.en (r.κ + σ + s)) _ (fun _ => by positivity) fun b i hi => by
          unfold en; gcongr; omega
      have s2 := r.cls_blocks hb a9 (fun σ => ∑ c ∈ cls r.t0, (r.term c.1 c.2 : ℚ) * r.en (r.κ + σ + c.1))
        (fun b => ∑ b' ∈ range r.nb, (tv r.RH b' : ℚ) * r.en (r.κ + r.g * (b + b') + 2 * (r.g - 1)))
        (fun _ => by positivity) fun b i hi => (s1 _).trans (sum_le_sum fun b' _ => by
          unfold en; gcongr ?_ * ((?_ * _ + _) ^ _ : ℕ); rw [mul_add]; omega)
      simp only [sA, sumN_eq]
      push_cast
      refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left s2 (by positivity)) ed.le)
      simp only [pairS, mul_sum, sum_div]
      refine sum_le_sum fun c hc => sum_le_sum fun c' hc' => ?_
      have t1 := r.term_spec h a1 a4 (mem_filter.1 hc).2
      have t2 := r.term_spec h a1 a4 (mem_filter.1 hc').2
      have p2 : 0 ≤ LaFitted (2 ^ r.L) r.n r.κ r.a c'.1 c'.2 (r.mm c'.1 c'.2) *
          min r.τ (wt0 r.n ((2 ^ r.L : ℕ) ^ r.η) r.ee c'.1 c'.2) := by
        refine mul_nonneg ?_ (le_min (by unfold τ; positivity) (by unfold wt0; positivity))
        unfold LaFitted; push_cast
        have : (0 : ℚ) ≤ (2 ^ r.L) ^ (2 * c'.1 + 2 - r.mm c'.1 c'.2) - 1 :=
          sub_nonneg.2 (one_le_pow₀ (by linarith))
        positivity
      have := mul_le_mul (mul_le_mul t1 t2 p2 (by positivity)) (E (r.κ + c.1 + c'.1)).2 (E _).1
        (by positivity)
      push_cast at this
      convert this using 1 <;> ring
    · simp only [splS2, sB2, sumN_eq]
      rw [sum_filter, Nat.cast_sum, mul_sum, sum_div]
      refine sum_le_sum fun ρ hρ => ?_
      have hρ := mem_range.1 hρ
      by_cases c : r.κ + ρ + 2 ≤ r.a
      swap
      · simp [c]
      simp only [c, ite_true]
      set kq := (((2 ^ r.L : ℕ) : ℚ) / ((2 ^ r.L : ℕ) - 1)) ^ (r.p + 2) with hkq
      have k1 : 1 ≤ kq := one_le_pow₀ (by push_cast; rw [one_le_div q1]; linarith)
      by_cases d : r.tSharp θ e2n ρ ≤ r.tBase ρ
      · have e : r.mq θ e2n ρ = r.m0 θ ρ := ite_eq_left d
        have nw : SplitAt r.κ r.a (r.mq θ e2n) ρ := by unfold SplitAt; rw [e, m0]; omega
        have n1 := nw.1
        have n2 := nw.2
        rw [min_eq_left d]
        simp only [sz, cnt, bd, nw, ite_true, spB, tSharp, fc_eq, cS, ← hkq]
        rw [e] at n1 n2 ⊢
        have E := hE2 (r.m0 θ ρ)
        have := mul_le_mul_of_nonneg_left (mul_le_mul (r.rt_spec h (y' := r.κ + r.m0 θ ρ) (x := r.a - ρ - 2)
          (y := r.a - r.κ - r.m0 θ ρ) (by omega) (by omega) (by omega) 1
          (r.L * max ρ (3 * ρ + θ + 1 - r.m0 θ ρ)) (r.L * r.η * ρ)) E.2 E.1 (by positivity))
          (show (0 : ℚ) ≤ (r.p + 1) * (1 + (r.m0 θ ρ + 1).choose 2) * kq by positivity)
        rw [← Nat.choose_two_right]
        convert this using 1
        · push_cast; rw [← pow_mul, ← pow_mul, ← pow_mul]; ring
        · push_cast; ring
      · have e : r.mq θ e2n ρ = 0 := ite_eq_right d
        have nw : ¬ SplitAt r.κ r.a (r.mq θ e2n) ρ := by unfold SplitAt; rw [e]; omega
        simp only [sz, cnt, bd, nw, ite_false, min_eq_right (not_le.1 d).le]
        rw [mul_div_assoc]
        refine le_trans ?_ (le_mul_of_one_le_left (by positivity) k1)
        have E := hE ρ 0 le_rfl (by positivity)
        have := mul_le_mul_of_nonneg_left (mul_le_mul (r.rt_spec h (y' := r.κ + ρ) (x := r.a - ρ) (y := r.κ)
          (by omega) (by omega) (by omega) 1 (r.L * (2 * ρ)) (r.L * r.η * ρ)) E.2 E.1 (by positivity))
          (Nat.cast_nonneg (r.n.choose 2))
        rw [tBase, ← Nat.choose_two_right]
        convert this using 1
        · push_cast; rw [← pow_mul, ← pow_mul, ← pow_mul]; ring
        · push_cast; ring
  · unfold projP
    gcongr ?_ + _
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (r.rt_spec h (by omega) (by omega) (by omega) _ _ _)
    push_cast
    rw [← pow_mul, ← pow_mul]; ring

end Row
end SampledLists
#print axioms SampledLists.Row.okSharp
