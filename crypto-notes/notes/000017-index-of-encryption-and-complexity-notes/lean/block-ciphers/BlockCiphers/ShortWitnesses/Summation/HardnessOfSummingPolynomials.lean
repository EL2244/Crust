import BlockCiphers.ShortWitnesses.Summation.SumsFromHintSolver

/-! Defines hardness of sums with exponent σ (`SumsHard`). For some quasi-polynomial bound and all large v, circuits
of size 2^⌊v^σ⌋ cannot sum, over v bits, the polynomials whose degree and size are within that bound. -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Filter Notions

/-- The quantity Δ in `Notions.SumStatement`, where a, e, u and δ are the logarithms of the key length, the size
of the encodings, the size parameter and the degree. -/
def cost (a e u δ : ℕ) : ℕ := a * (a + e) * (2 + u / a ^ 2).log2 + δ ^ 2

/-- Generators stretching l bits to l ^ 4 bits that are secure at size 2 ^ τ l and have encodings of
size 2 ^ e l. -/
def Long (τ e : ℕ → ℕ) : Prop :=
  ∀ᶠ l in atTop, ∃ G : (Fin l → F2) → Fin (l ^ 4) → F2, Indistinguishable G id (2 ^ τ l) ∧
    ∀ i, HasEncoding (fun z : Option (Fin l) → F2 => z none + G (fun j => z (some j)) i) (2 ^ e l)

/-- Whenever the key length l u gives enough security, there are infinitely many u for which sums have
circuits of size 2 ^ O(z u). -/
def Summing (τ e z : ℕ → ℕ) : Prop :=
  ∃ C, 1 ≤ C ∧ ∀ l : ℕ → ℕ, Tendsto l atTop atTop → (∀ᶠ u in atTop, C * z u ≤ τ (l u)) →
    ∃ᶠ u in atTop, ∀ v δ, C * v * cost (l u).log2 (e (l u)) u δ ≤ u ^ 2 →
      SumsEasy v (2 ^ δ) (· ^ C ≤ 2 ^ u) (2 ^ (C * z u))

/-- Summing polynomials of quasi-polynomial degree and size over v bits requires circuits of size 2 ^ v ^ σ. -/
def SumsHard (σ : ℝ) : Prop :=
  ∃ δ, Polylog δ ∧ ∀ᶠ v : ℕ in atTop, ¬SumsEasy v (2 ^ δ v) (· ≤ 2 ^ δ v) (2 ^ ⌊(v : ℝ) ^ σ⌋₊)

variable {G : Generator} {σ τ e z Z : ℕ → ℕ} {K k : ℕ}

private theorem frequently_log2 {P : ℕ → Prop} (h : ∃ᶠ n in atTop, ∃ s : ℕ, n ≤ s ∧ P s.log2) :
    ∃ᶠ u in atTop, P u :=
  frequently_atTop.2 fun a =>
    let ⟨_, hn, s, hs, h⟩ := frequently_atTop.1 h (2 ^ a)
    ⟨_, (Nat.le_log2 (by have := a.two_pow_pos; omega)).2 (hn.trans hs), h⟩

/-- Solving the planted problem infinitely often yields small circuits for sums. -/
theorem summing_of_hintSolved {c d : ℕ} (low : ∀ u, u + 1 ≤ z u) (long : Long τ e)
    (solved : ∃ᶠ n in atTop, ∃ s, n ^ 3 ≤ s ∧ s ≤ n ^ d ∧ HintSolved n s (2 ^ ((c + 1) * z s.log2))) :
    Summing τ e z := by
  obtain ⟨C, sum⟩ := sumStatement d
  refine ⟨(c + 1) * (C + 3), Nat.mul_pos c.succ_pos (by omega), fun l hl hτ => ?_⟩
  obtain ⟨u₀, good⟩ := eventually_atTop.1 (hτ.and ((hl.eventually long).and (hl.eventually_ge_atTop 2)))
  refine frequently_log2 ((solved.and_eventually (sum.and (eventually_ge_atTop (2 ^ u₀)))).mono ?_)
  rintro n ⟨⟨s, hs, hd, solved⟩, sum, hn⟩
  have hns : n ≤ s := (Nat.le_self_pow (by omega) n).trans hs
  have pos : s ≠ 0 := by have := u₀.two_pow_pos; omega
  obtain ⟨hτ, ⟨G', sec, enc⟩, two⟩ := good s.log2 ((Nat.le_log2 pos).2 (hn.trans hns))
  refine ⟨s, hns, fun v δ hv => ?_⟩
  have hsz : s ≤ 2 ^ z s.log2 := le_two_pow_of_log2_lt (low _)
  have hC : C ≤ (c + 1) * (C + 3) := by nlinarith
  refine sumsEasy_mono (sum s _ _ _ v (2 ^ δ) hs hd ?_ two G' (indistinguishable_mono sec (by positivity) ?_) enc
    (le_trans ?_ hv) solved) le_rfl (fun x hx => ?_) ?_
  · exact hsz.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ c.succ_pos))
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (le_trans (by nlinarith) hτ)
  · have : (l s.log2 * 2 ^ e (l s.log2)).log2 ≤ (l s.log2).log2 + e (l s.log2) := by
      rw [← Nat.lt_succ_iff, Nat.log2_lt (by positivity), Nat.succ_eq_add_one, add_right_comm, pow_add]
      exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by positivity)
    rw [cost, Nat.log2_two_pow]
    gcongr
  · refine le_trans ?_ (Nat.log2_self_le pos)
    rcases x with _ | x
    · exact (Nat.pow_le_pow_left zero_le_one C).trans ((one_pow C).le.trans Nat.one_le_two_pow)
    · exact (Nat.pow_le_pow_right x.succ_pos hC).trans hx
  · refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsz C)).trans ?_
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.zero_le (c * C * z s.log2)])

/-- The third factor in the cost is polylogarithmic. -/
theorem polylog_log2_div (f : ℕ → ℕ) : Polylog fun u => (2 + u / f u).log2 :=
  (((UpExp.const 2).mono zero_le_one).add (UpExp.id.of_le (.of_forall fun _ => Nat.div_le_self _ _))).polylog_log2

end Pke.Kdm
