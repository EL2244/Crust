import CoinFlipping.ManyValues.ForcingTime
import Shared.Probability.Fourier.EfronStein

/-!
# Removing the small sets that matter

Steps 1 and 2 of the proof of Theorem 10.1. We watch `Ψ`, a smoothed count of the values that the random coalition can
force, and fix the messages of any set of players that can lower it noticeably. After that no small set can raise it
noticeably either, since the random coalition sometimes contains that set anyway.
-/

noncomputable section

namespace CoinFlipping.Joining

open EfronStein Finset

variable {n : ℕ} {α V : Type}

/-- `f` with the messages of the players in `H` fixed to those in `z`. -/
def fixMessages (H : Finset (Fin n)) (z : Fin n → α) (f : (Fin n → α) → V) (x : Fin n → α) : V := f (H.piecewise z x)

variable {L : ℕ} {ρ ξ p : ℝ} {f : (Fin n → α) → V} {b : V} {π : Law (α × ℕ)} {S : Finset (Fin n)}

/-- A coalition that contains `H` can have it send the fixed messages. -/
theorem canForce_of_fixMessages {H R : Finset (Fin n)} {z x : Fin n → α} (h : CanForce R (fixMessages H z f) b x) :
    CanForce (H ∪ R) f b x := by
  obtain ⟨w, hw, hb⟩ := h
  refine ⟨_, fun i hi => ?_, hb⟩
  rw [mem_union, not_or] at hi
  exact (ite_eq_right hi.1).trans (hw i hi.2)

/-- Forbidding the players in `S` to change their messages can only delay the coalition. -/
theorem forcingTime_le_fixMessages (y w : Fin n → α × ℕ) :
    forcingTime L f b (S.piecewise y w) ≤ forcingTime L (fixMessages S (fun i => (y i).1) f) b w := by
  refine forcingTime_le_iff.2 ((forcingTime_le_iff.1 le_rfl).imp_right fun ⟨z, hz, hb⟩ => ⟨_, fun i hi => ?_, hb⟩)
  by_cases h : i ∈ S
  · simp [h]
  · simpa [h] using hz i (by simpa [joined, h] using hi)

variable [Fintype V]

/-- `Ψ(f)`, when each player's message and time have the law `π`. -/
def options (π : Law (α × ℕ)) (ρ : ℝ) (L : ℕ) (f : (Fin n → α) → V) : ℝ :=
  (π.iid (Fin n)).ex fun y => ∑ b, earliness ρ L f b y

/-- Fixing messages lowers `Ψ` by at most `ξ` for each player. -/
def Stable (π : Law (α × ℕ)) (ρ : ℝ) (L : ℕ) (ξ : ℝ) (f : (Fin n → α) → V) : Prop :=
  ∀ S z, options π ρ L f - ξ * #S ≤ options π ρ L (fixMessages S z f)

/-- **Step 1.** As `Ψ` lies between 0 and the number of values, fixing a few messages makes a function stable. We
choose them to minimize `Ψ + ξ |H|`. -/
theorem exists_stable [Finite α] [Nonempty α] (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (ξ0 : 0 < ξ) (π : Law (α × ℕ)) (L : ℕ)
    (f : (Fin n → α) → V) : ∃ H z, #H ≤ Fintype.card V / ξ ∧ Stable π ρ L ξ (fixMessages H z f) := by
  obtain ⟨⟨H, z⟩, least⟩ :=
    Finite.exists_min fun c : Finset (Fin n) × (Fin n → α) => options π ρ L (fixMessages c.1 c.2 f) + ξ * #c.1
  refine ⟨H, z, (le_div_iff₀ ξ0).2 ?_, fun S w => ?_⟩
  · have lower : 0 ≤ options π ρ L (fixMessages H z f) :=
      Law.ex_nonneg _ _ fun _ => sum_nonneg fun _ _ => pow_nonneg ρ0 _
    have upper : options π ρ L (fixMessages ∅ z f) ≤ Fintype.card V :=
      Law.ex_le_const _ fun _ => (sum_le_sum fun _ _ => pow_le_one₀ ρ0 ρ1).trans (by simp)
    have := least (∅, z)
    simp only [card_empty, Nat.cast_zero] at this
    linarith
  · have both : fixMessages S w (fixMessages H z f) = fixMessages (H ∪ S) (H.piecewise z w) f :=
      funext fun x => congrArg f (funext fun i => by by_cases h : i ∈ H <;> simp [Finset.piecewise, h])
    have size : (#(H ∪ S) : ℝ) ≤ #H + #S := by exact_mod_cast card_union_le H S
    rw [both]
    linarith [least (H ∪ S, H.piecewise z w), mul_le_mul_of_nonneg_left size ξ0.le]

/-- **Step 2**, equation (10.1). If each player joins at time 0 with probability at least `p`, then for a stable
function, a set of at most `s` players gains little by joining at once, whatever its messages and times were. -/
theorem Stable.condEx_gain_le (stable : Stable π ρ L ξ f) (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (ξ0 : 0 ≤ ξ) (p0 : 0 < p)
    (hp : p ≤ π.pr (·.2 = 0)) {s : ℕ} (hS : #S ≤ s) (y : Fin n → α × ℕ) :
    condEx (fun _ => π) (gain ρ L f b S) S y ≤ ξ * s / p ^ s := by
  let G (y : Fin n → α × ℕ) := ∑ b, earliness ρ L f b y
  let Z (y : Fin n → α × ℕ) := condEx (fun _ => π) G S y - options π ρ L f + ξ * s
  let Z₀ := ((π.iid (Fin n)).ex fun w => G (joinAt 0 S w)) - options π ρ L f + ξ * s
  have nonneg (y) : 0 ≤ Z y := by
    have : options π ρ L (fixMessages S (fun i => (y i).1) f) ≤ condEx (fun _ => π) G S y :=
      Law.ex_mono _ fun w => sum_le_sum fun b _ => pow_le_pow_of_le_one ρ0 ρ1 (forcingTime_le_fixMessages y w)
    dsimp only [Z]
    linarith [stable S fun i => (y i).1, mul_le_mul_of_nonneg_left (Nat.cast_le.2 hS) ξ0]
  have mean : (π.iid (Fin n)).ex Z = ξ * s := by
    simp only [Z, Law.ex_add, Law.ex_sub, Law.ex_const, ex_condEx]
    exact add_eq_right.2 (sub_self _)
  have forget (y w) : G (joinAt 0 S (S.piecewise y w)) = G (joinAt 0 S w) :=
    sum_congr rfl fun b _ => congrArg (ρ ^ ·) (forcingTime_joinAt_congr fun i hi => ite_eq_right hi)
  -- With probability at least `p ^ s` all of `S` joins at once, and then `Z = Z₀`.
  have at_once (y) (h : ∀ i ∈ S, (y i).2 = 0) : Z y = Z₀ := by
    refine congrArg (· - _ + _) (Law.ex_congr _ fun w => Eq.trans (congrArg G (funext fun i => ?_)) (forget y w))
    by_cases hi : i ∈ S <;> simp [joinAt, hi, Prod.ext_iff, h]
  have often : p ^ s ≤ (π.iid (Fin n)).pr fun y => ∀ i ∈ S, (y i).2 = 0 := by
    rw [Law.pr_pi_forall_mem _ S fun _ (c : α × ℕ) => c.2 = 0, prod_const]
    exact (pow_le_pow_of_le_one p0.le (hp.trans (π.pr_le_one _)) hS).trans (pow_le_pow_left₀ p0.le hp _)
  have small : Z₀ ≤ ξ * s / p ^ s := by
    rcases le_or_gt Z₀ 0 with h | h
    · exact h.trans (by positivity)
    rw [le_div_iff₀' (pow_pos p0 s), ← le_div_iff₀ h, ← mean]
    exact often.trans ((Law.pr_mono _ fun y hy => (at_once y hy).ge).trans (Law.pr_ge_le _ nonneg h))
  calc _ ≤ (π.iid (Fin n)).ex fun w => G (joinAt 0 S w) - G (S.piecewise y w) := Law.ex_mono _ fun w => by
        rw [← forget y, ← sum_sub_distrib]
        exact single_le_sum (f := fun b => gain ρ L f b S _) (fun _ _ => gain_nonneg ρ0 ρ1) (mem_univ b)
    _ = Z₀ - Z y := by simp only [Z, Z₀, condEx, Law.ex_sub]; ring
    _ ≤ _ := by linarith [nonneg y]

/-- So the gain of each player satisfies the hypothesis of Lemma 10.2. -/
theorem Stable.condEx_gain_singleton_le (stable : Stable π ρ L ξ f) (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (ξ0 : 0 ≤ ξ) (p0 : 0 < p)
    (hp : p ≤ π.pr (·.2 = 0)) {s : ℕ} (i : Fin n) {J : Finset (Fin n)} (hJ : #J < s) (y : Fin n → α × ℕ) :
    condEx (fun _ => π) (gain ρ L f b {i}) J y ≤ ξ * s / p ^ s := by
  rw [← inter_eq_left.2 (subset_insert i J), ← condEx_condEx]
  exact Law.ex_le_const _ fun w => (Law.ex_mono _ fun _ => gain_mono ρ0 ρ1 (by simp)).trans <|
    stable.condEx_gain_le ρ0 ρ1 ξ0 p0 hp ((card_insert_le i J).trans hJ) _

end CoinFlipping.Joining
