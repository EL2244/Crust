import RingLPN.Exact.Lift
import RingLPN.Exact.Signed

/-!
# The distinguisher of Proposition 8.4

It adds a random number of monomials to each sample, and measures how much more often `D` accepts the result than a random
instance. This gap may have either sign, so it measures the square. The paper multiplies two estimates of the gap; we add
two bits whose bias is the gap, which comes to the same and takes two calls instead of four.
-/

noncomputable section
namespace RingLPN.Exact
open Complexity Cryptography

variable {n ℓ : ℕ} [NeZero n] (D : Distinguisher n ℓ)

/-! ## The gap -/

/-- The probability that `D` accepts the pairs `(a, b)` modulo `Φ`, once their secret has been made uniform. -/
def accepts (a b : Fin ℓ → R n) : ℝ := (unif (R n)).ex fun s => (D (reduce (samplesOf a s b))).pr (· = 1)

/-- `g_a(b)`: how much more often `D` accepts the right-hand sides `b` than uniform ones. -/
def gap (a b : Fin ℓ → R n) : ℝ := accepts D a b - (unif (Fin ℓ → R n)).ex (accepts D a)

/-- `g_{a,t}(b)`: the gap after `t i` random monomials have been added to the `i`-th sample. -/
def smoothGap (t : Fin ℓ → ℕ) (a b : Fin ℓ → R n) : ℝ := (monomialErrors n t).ex fun y => gap D a (b + y)

theorem abs_gap_le (a b : Fin ℓ → R n) : |gap D a b| ≤ 1 := by
  have nonneg (b) : 0 ≤ accepts D a b := Law.const_le_ex _ fun _ => Law.pr_nonneg ..
  have le_one (b) : accepts D a b ≤ 1 := Law.ex_le_const _ fun _ => Law.pr_le_one ..
  rw [gap, abs_le]
  constructor <;> linarith [nonneg b, le_one b, (unif _).const_le_ex nonneg, (unif _).ex_le_const le_one]

theorem ex_gap (a : Fin ℓ → R n) : (unif (Fin ℓ → R n)).ex (gap D a) = 0 :=
  (Law.ex_sub ..).trans (by rw [Law.ex_const, sub_self])

theorem gap_add_codeword (a b : Fin ℓ → R n) (s : R n) : gap D a (b + fun i => a i * s) = gap D a b := by
  have shift (s' : R n) : samplesOf a s' (b + fun i => a i * s) = samplesOf a (s' + s) b :=
    funext fun i => Prod.ext rfl (by simp only [samplesOf, Pi.add_apply]; ring)
  rw [gap, gap, sub_left_inj]
  simp only [accepts, shift]
  exact ex_unif_comp (law_add_right s) fun s => (D (reduce (samplesOf a s b))).pr (· = 1)

theorem gap_add_Φ (a b : Fin ℓ → R n) (c : Fin ℓ → F2) : gap D a (b + fun i => c i • Φ) = gap D a b := by
  have same (s : R n) : reduce (samplesOf a s (b + fun i => c i • Φ)) = reduce (samplesOf a s b) :=
    funext fun i => by simp only [reduce, samplesOf, Pi.add_apply, ← add_assoc, R.modΦ_add_smul]
  rw [gap, gap, sub_left_inj]
  simp only [accepts, same]

/-- The advantage, with the multipliers drawn first. -/
theorem decisionAdvantage_eq (ψ : Law (R n)) : decisionAdvantage D ψ = |(unif (Fin ℓ → R n)).ex fun a =>
    ((ψ.iid (Fin ℓ)).ex fun e => (unif (R n)).ex fun s => (D (samplesOf a s e)).pr (· = 1)) -
      (unif (Fin ℓ → R n)).ex fun e => (unif (R n)).ex fun s => (D (samplesOf a s e)).pr (· = 1)| := by
  have real (ψ : Law (R n)) : (((unif (R n)).bind (samples ℓ ψ)).bind D).pr (· = 1) = (unif (Fin ℓ → R n)).ex fun a =>
      (ψ.iid (Fin ℓ)).ex fun e => (unif (R n)).ex fun s => (D (samplesOf a s e)).pr (· = 1) := by
    simp only [Law.pr_bind, Law.ex_bind, samples, iid_sample, ex_law]
    rw [Law.ex_comm, Law.ex_comm (unif (Fin ℓ → R n))]
    exact Law.ex_congr _ fun _ => Law.ex_comm ..
  have random := real (unif (R n))
  rw [samples_unif, Law.bind_const, ← unif_fun] at random
  rw [decisionAdvantage, advantage, real, random, Law.ex_sub]

/-- The advantage modulo `Φ` is the mean gap at an error. -/
theorem advantageModΦ_eq (ψ : Law (R n)) :
    advantageModΦ D ψ = |(ψ.iid (Fin ℓ)).ex fun e => (unif (Fin ℓ → R n)).ex fun a => gap D a e| := by
  rw [advantageModΦ, decisionAdvantage_eq, Law.ex_comm (ψ.iid (Fin ℓ))]
  refine congrArg _ (Law.ex_congr _ fun a => ?_)
  simp only [gap, Law.ex_sub, Law.ex_const]
  rfl

/-! ## The distinguisher -/

/-- A bit whose bias is the gap. Either make the right-hand sides uniform and ask `D`, or add the monomials, ask `D` and
negate its answer. -/
def vote (t : Fin ℓ → ℕ) (S : Samples n ℓ) : Law F2 :=
  (unif F2).bind fun c => (if c = 0 then unif (Fin ℓ → R n) else monomialErrors n t).bind fun y =>
    (unif (R n)).bind fun s =>
      (D (reduce (samplesOf (fun i => (S i).1) s fun i => (S i).2 + y i))).map fun answer => answer + c

/-- The paper's `D'`. It chooses how many monomials to add to each sample, at least `w / 4`, and adds up two votes. -/
def squared (w : ℕ) : Distinguisher n ℓ := fun S =>
  (unif (Fin ℓ → Fin (w + 1))).bind fun u => vote D (fun i => w / 4 + u i) S ⋆ vote D (fun i => w / 4 + u i) S

/-- The mean square of the gap, over the numbers of monomials that `squared` adds. -/
def meanSquare (w : ℕ) (a b : Fin ℓ → R n) : ℝ :=
  (unif (Fin ℓ → Fin (w + 1))).ex fun u => smoothGap D (fun i => w / 4 + u i) a b ^ 2

theorem bias_vote (t : Fin ℓ → ℕ) (a : Fin ℓ → R n) (s : R n) (e : Fin ℓ → R n) :
    (vote D t (samplesOf a s e)).ex bitSign = smoothGap D t a e := by
  set b := e + fun i => a i * s
  have ask (y : Fin ℓ → R n) (c : F2) : ((unif (R n)).ex fun s' =>
      (D (reduce (samplesOf (fun i => (samplesOf a s e i).1) s' fun i => (samplesOf a s e i).2 + y i))).ex
        fun answer => bitSign (answer + c)) = (1 - 2 * accepts D a (b + y)) * bitSign c := by
    have same : (fun i => (samplesOf a s e i).2 + y i) = b + y := funext fun i => congrArg (· + y i) (add_comm ..)
    simp only [bitSign_add, Law.ex_mul_const, Law.ex_bitSign _ fun answer => answer, Law.ex_sub, Law.ex_const,
      Law.ex_const_mul, same]
    rfl
  have secret (y : Fin ℓ → R n) : gap D a (e + y) = gap D a (b + y) := by rw [add_right_comm, gap_add_codeword]
  simp only [smoothGap, secret]
  simp only [vote, Law.ex_bind, Law.ex_map, ask, ex_unif_F2, ite_true, one_ne_zero, ite_false, gap, Law.ex_mul_const,
    Law.ex_sub, Law.ex_const, Law.ex_const_mul, ex_unif_comp (law_add_left b) (accepts D a), bitSign_zero, bitSign_one]
  ring

theorem pr_squared (w : ℕ) (a : Fin ℓ → R n) (s : R n) (e : Fin ℓ → R n) :
    (squared D w (samplesOf a s e)).pr (· = 1) = (1 - meanSquare D w a e) / 2 := by
  have bias : ((squared D w (samplesOf a s e)).ex fun answer => bitSign answer) = meanSquare D w a e := by
    simp only [squared, meanSquare, Law.ex_bind, ex_conv, bitSign_add, Law.ex_const_mul, Law.ex_mul_const, bias_vote, sq]
  linarith [(squared D w (samplesOf a s e)).ex_bitSign fun answer => answer]

/-- The advantage of `D'` is at least half of what the mean square of the gap gains on a real instance. -/
theorem le_advantage_squared (w : ℕ) (ψ : Law (R n)) :
    (((unif (Fin ℓ → R n)).ex fun a => (ψ.iid (Fin ℓ)).ex (meanSquare D w a)) -
      (unif (Fin ℓ → R n)).ex fun a => (unif (Fin ℓ → R n)).ex (meanSquare D w a)) / 2 ≤
        decisionAdvantage (squared D w) ψ := by
  rw [decisionAdvantage_eq]
  refine le_trans (le_of_eq ?_) (neg_le_abs _)
  simp only [pr_squared, Law.ex_const, Law.ex_div_const, Law.ex_sub]
  ring

end RingLPN.Exact
