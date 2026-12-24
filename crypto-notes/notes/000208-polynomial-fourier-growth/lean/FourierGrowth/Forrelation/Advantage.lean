import FourierGrowth.Forrelation.Chain
/-!
# A test of small Fourier growth does not notice the start of the chain

We bound how fast the mean of a test can change with the vector `y` that starts the chain. The derivative in `y a` is
the mean of X_a times a Fourier coefficient in the first string. That coefficient depends on X_a only through the echo,
of which X_a moves each entry at the rate 1/√N. But the echo is the vector that starts the rest of the chain, so
integration by parts leads to the same question for a shorter chain. Each link contributes a factor O(1/√N), and each
string one more variable to the Fourier coefficient.
-/
noncomputable section
namespace FourierGrowth.Forrelation
open Finset Function
open Complexity (Restriction)

variable {α : Type} [Fintype α] {H : α → α → ℝ} {η δ : ℝ} {y y' : α → ℝ} {k : ℕ}

theorem coeffOne_ex {Ω : Type} (μ : Law Ω) (g : (α → Bool) → Ω → ℝ) (r : Restriction α) (a : α) :
    coeffOne (fun z => μ.ex (g z)) r a = μ.ex fun ω => coeffOne (g · ω) r a := by
  simp only [coeffOne, ← Law.ex_mul_const]
  exact Law.ex_comm _ _ _

variable [DecidableEq α]

/-! ## The coefficients that matter -/

/-- The sum of the absolute Fourier coefficients of a restriction of `f`, at the sets with one variable in each
string. -/
def weight (f : (Fin k → α → Bool) → ℝ) (fixed : Fin k → Restriction α) : ℝ :=
  ∑ a : Fin k → α,
    |(unif (Fin k → α → Bool)).ex fun x => f (fun j => (fixed j).fill (x j)) * ∏ j, bitSign (x j (a j))|

/-- A Fourier coefficient of `f` in its first string, as a function of the other strings. -/
def firstCoeff (f : (Fin (k + 1) → α → Bool) → ℝ) (r : Restriction α) (a : α) (rest : Fin k → α → Bool) : ℝ :=
  coeffOne (fun z => f (Fin.cons z rest)) r a

theorem weight_nonneg (f : (Fin k → α → Bool) → ℝ) (fixed : Fin k → Restriction α) : 0 ≤ weight f fixed :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem weight_nil (f : (Fin 0 → α → Bool) → ℝ) (fixed : Fin 0 → Restriction α) : weight f fixed = |f Fin.elim0| := by
  have (x : Fin 0 → α → Bool) : (fun j => (fixed j).fill (x j)) = Fin.elim0 := Subsingleton.elim _ _
  simp [weight, this]

theorem weight_cons (f : (Fin (k + 1) → α → Bool) → ℝ) (r : Restriction α) (fixed : Fin k → Restriction α) :
    weight f (Fin.cons r fixed) = ∑ a, weight (firstCoeff f r a) fixed := by
  rw [weight, ← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun as _ => congrArg abs ?_
  rw [unif_pi, Law.pi_finCons, ← unif_pi]
  simp only [Law.ex_bind, Law.ex_map, firstCoeff, coeffOne, ← Law.ex_mul_const]
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun xs => Law.ex_congr _ fun x => ?_
  rw [Fin.prod_univ_succ, mul_assoc (f _)]
  exact congrArg (f · * _) (funext (Fin.cases rfl fun _ => rfl))

/-! ## One link

Here `g X` is the mean of the test over the later strings, when the first signal is `X`, and `G` bounds how fast the
coefficient of `g X` at `a` changes with X_a. -/

section Link
variable {g : Source α → (α → Bool) → ℝ} {G : α → Source α → Restriction α → ℝ} (nonneg : ∀ a X r, 0 ≤ G a X r)
  (slow : ∀ a X r j, |point j - signal X a| ≤ 1 / fine α →
    |coeffOne (g (update X a j)) r a - coeffOne (g X) r a| ≤ 1 / fine α * G a X r)
include nonneg slow

/-- Integration by parts in X_a. -/
theorem abs_ex_signal_mul_slope_le (hy : InBox y) (a : α) :
    |(unif (Source α)).ex fun X => signal X a * slope (g X) a (y * signal X)| ≤
      2001 * (unif (Source α)).ex fun X => (restriction (y * signal X)).ex (G a X) := by
  have step (X : Source α) (j) (near : |point j - signal X a| ≤ 1 / fine α) :
      |slope (g (update X a j)) a (y * signal (update X a j)) - slope (g X) a (y * signal X)| ≤
        1 / fine α * (restriction (y * signal X)).ex (G a X) := by
    have : y * signal (update X a j) = update (y * signal X) a ((y * signal (update X a j)) a) :=
      funext fun b => by by_cases h : b = a <;> simp [h, signal]
    rw [this, slope_update (hy.mul (inBox_signal X)) (hy.mul (inBox_signal _) a), ← Law.ex_const_mul]
    exact Law.abs_ex_sub_le _ fun r => slow a X r j near
  rw [← Law.ex_const_mul, unif_pi, Law.ex_pi_update _ a, Law.ex_pi_update _ a fun X => 2001 * _]
  refine (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun X => ?_)
  have value (j) : signal (update X a j) a = point j := by simp [signal]
  simp only [value, Law.ex_const_mul]
  refine abs_ex_point_mul_le (fine_pos a) (fun j => Law.ex_nonneg _ _ (nonneg a _)) fun i j near => ?_
  simpa only [update_idem] using step (update X a i) j (by rwa [value])

/-- The effect of a small step of `y`, across one link. -/
theorem Step.link (h : Step δ y y') :
    |((unif (Source α)).ex fun X => (rounding (y' * signal X)).ex (g X)) -
        (unif (Source α)).ex fun X => (rounding (y * signal X)).ex (g X)| ≤
      δ * ∑ a, 16000000 * (unif (Source α)).ex fun X => (restriction (y * signal X)).ex (G a X) := by
  refine h.abs_sub_le (Φ := fun y => (unif (Source α)).ex fun X => (rounding (y * signal X)).ex (g X))
    fun v a t hv ht => ⟨1998 * (unif (Source α)).ex fun X => signal X a * slope (g X) a (v * signal X), ?_, ?_⟩
  · rw [← Law.ex_sub, ← Law.ex_const_mul, ← Law.ex_const_mul]
    refine Law.ex_congr _ fun X => ?_
    have : update v a t * signal X = update (v * signal X) a (t * signal X a) :=
      funext fun b => by by_cases h : b = a <;> simp [h]
    rw [this, ex_rounding_update (t := t * signal X a) (hv.target.mul (inBox_signal X))
      (InBox.mul (fun _ => ht) (inBox_signal X) a), Pi.mul_apply]
    ring
  · have := (unif (Source α)).ex_mono fun X => (hv.mul (inBox_signal X)).ex_restriction_le (nonneg a X)
    have parts := abs_ex_signal_mul_slope_le nonneg slow hv.target a
    rw [Law.ex_const_mul] at this
    rw [abs_mul, abs_of_pos (by norm_num)]
    linarith [(abs_nonneg _).trans parts]

end Link

/-! ## The whole chain -/

/-- The effect of a small step of `y` on the mean of a test, by induction on the number of links. -/
theorem Step.abs_ex_chain_sub_le (hH : ∀ a b, |H a b| = η) (pos : 0 < η) (hη : η ≤ 1) (h : Step δ y y')
    (f : (Fin (k + 1) → α → Bool) → ℝ) :
    |(chain H rounding k y').ex f - (chain H rounding k y).ex f| ≤
      δ * (6000 * (16000000 * η) ^ k * (chain H restriction k y).ex (weight f)) := by
  induction k generalizing δ y y' with
  | zero =>
    let g (z : α → Bool) := f (Fin.cons z Fin.elim0)
    refine (h.abs_sub_le (Φ := fun y => (rounding y).ex g)
      (L := fun a => 6000 * (restriction y).ex fun r => |coeffOne g r a|)
      fun v a t hv ht => ⟨_, ex_rounding_update hv.target ht g a, ?_⟩).trans_eq ?_
    · have : |slope g a v| ≤ _ := (Law.abs_ex_le _ _).trans (hv.ex_restriction_le fun r => abs_nonneg (coeffOne g r a))
      rw [abs_mul, abs_of_pos (by norm_num)]
      linarith [abs_nonneg (slope g a v)]
    simp only [chain, Law.ex_map, weight_cons, weight_nil, Law.ex_sum, ← mul_sum, pow_zero, mul_one, firstCoeff, g]
  | succ k ih =>
    let g (X : Source α) (z : α → Bool) := (chain H rounding k (echo H X)).ex fun rest => f (Fin.cons z rest)
    let G (a : α) (X : Source α) (r : Restriction α) :=
      η * (6000 * (16000000 * η) ^ k * (chain H restriction k (echo H X)).ex (weight (firstCoeff f r a)))
    refine (h.link (g := g) (G := G) (fun a X r => ?_) fun a X r j near => ?_).trans_eq ?_
    · exact mul_nonneg pos.le (mul_nonneg (by positivity) (Law.ex_nonneg _ _ (weight_nonneg _)))
    · rw [coeffOne_ex, coeffOne_ex]
      exact (ih (step_echo hH hη X a j near) (firstCoeff f r a)).trans_eq (mul_assoc _ _ _)
    · simp only [G, chain, Law.ex_bind, Law.ex_map, weight_cons, Law.ex_sum, Law.ex_const_mul, ← mul_sum]
      ring

/-- **The advantage of a test** between the chains that start at 1 and at 0, which are 2000 N small steps apart. -/
theorem advantage_le [Nonempty α] (hH : ∀ a b, |H a b| = η) (pos : 0 < η) (hη : η ≤ 1)
    {f : (Fin (k + 1) → α → Bool) → ℝ} {B : ℝ} (growth : ∀ fixed, weight f fixed ≤ B) :
    |(chain H rounding k 1).ex f - (chain H rounding k 0).ex f| ≤ 6000 * (16000000 * η) ^ k * B := by
  have hN : (0 : ℝ) < fine α := Nat.cast_pos.2 (fine_pos (Classical.choice ‹Nonempty α›))
  have mesh := (one_div_pos.2 hN).le
  let y (i : ℕ) (_ : α) : ℝ := i / fine α
  have box (i) (hi : i ≤ fine α) : InBox (y i) := fun _ => by
    rwa [abs_div, Nat.abs_cast, Nat.abs_cast, div_le_one hN, Nat.cast_le]
  have step (i) (hi : i < fine α) : Step (1 / fine α) (y i) (y (i + 1)) :=
    ⟨box i hi.le, box _ hi, mesh, (mul_one_div_cancel hN.ne').le, fun _ => by simp [y, add_div]⟩
  have first : 0 = y 0 := funext fun _ => by simp [y]
  have last : 1 = y (fine α) := funext fun _ => (div_self hN.ne').symm
  rw [first, last, ← sum_range_sub fun i => (chain H rounding k (y i)).ex f]
  calc _ ≤ ∑ _ ∈ range (fine α), 1 / fine α * (6000 * (16000000 * η) ^ k * B) :=
        (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i hi =>
          ((step i (mem_range.1 hi)).abs_ex_chain_sub_le hH pos hη f).trans <|
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Law.ex_le_const _ growth) (by positivity)) mesh
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hN.ne', one_mul]

end FourierGrowth.Forrelation
