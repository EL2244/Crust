import FeistelBeyondBirthday.Degree.Bias
import FeistelBeyondBirthday.Degree.Polynomials
import Shared.Probability.Basic

/-! # Ciphers that are close to exact independence (Remark 8.4)

The theorems express closeness by a pointwise bound on the probabilities of permutations. This file relates such a bound to
statistical distance, and both to security. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

variable {Key V : Type} {D D' : ℕ} {μ ν : Law (Perm V)} {δ : ℝ}

theorem close_andThen {μ' ν' : Law (Perm V)} {δ' : ℝ} (h : Close δ μ ν) (h' : Close δ' μ' ν') :
    Close (δ + δ') (andThen μ μ') (andThen ν ν') := h.bind_bind fun _ => h'.map _

variable [Fintype V]

theorem WiseIndependent.mono (h : WiseIndependent D ν) (hD : D' ≤ D) : WiseIndependent D' ν := fun j hj => h j (hj.trans hD)

/-- Further rounds preserve exact independence. -/
theorem WiseIndependent.andThen (h : WiseIndependent D ν) (μ : Law (Perm V)) : WiseIndependent D (andThen ν μ) :=
  fun j hj x y hx hy => by
    refine (ν.ex_comm μ _).trans ((μ.ex_congr fun σ => ?_).trans (μ.ex_const _))
    exact (ν.pr_congr fun π => forall_congr' fun i => σ.eq_symm_apply.symm).trans (h j hj x _ hx (σ.symm.injective.comp hy))

/-- An independent cipher is unlikely to agree with a given permutation on many plaintexts. -/
theorem WiseIndependent.pr_agree_le (h : WiseIndependent D ν) (σ : Perm V) {T : Finset V} (hD : #T ≤ D)
    (half : 2 * #T ≤ Fintype.card V) : (ν.pr fun π => ∀ x ∈ T, π x = σ x) ≤ (2 / Fintype.card V) ^ #T := by
  obtain rfl | hT := T.eq_empty_or_nonempty
  · simp
  have hN : 0 < Fintype.card V := by have := hT.card_pos; omega
  have distinct := Subtype.val_injective.comp T.equivFin.symm.injective
  have choices : (Fintype.card V / 2 : ℝ) ^ #T ≤ (Fintype.card V).descFactorial #T :=
    calc (Fintype.card V / 2 : ℝ) ^ #T ≤ ((Fintype.card V + 1 - #T : ℕ) : ℝ) ^ #T := by
          gcongr
          rw [div_le_iff₀ two_pos]
          norm_cast
          omega
      _ ≤ _ := by exact_mod_cast Nat.pow_sub_le_descFactorial _ _
  calc (ν.pr fun π => ∀ x ∈ T, π x = σ x) ≤ 1 / (Fintype.card V).descFactorial #T :=
        le_of_le_of_eq (ν.pr_mono fun π agree i => agree _ (T.equivFin.symm i).2) (h _ hD _ _ distinct (σ.injective.comp distinct))
    _ ≤ 1 / (Fintype.card V / 2 : ℝ) ^ #T := by gcongr
    _ = _ := by rw [← one_div_pow, one_div_div]

variable [DecidableEq V]

/-- A uniformly random permutation is `D`-wise independent for every `D`. -/
theorem wiseIndependent_unif (D : ℕ) : WiseIndependent D (unif (Perm V)) := wiseIndependent_iff.2 fun _ _ => rfl

/-- A pointwise bound implies statistical closeness. -/
theorem close_of_mass_le {a : ℝ} (h : ∀ π, μ.mass π ≤ (1 + a) * ν.mass π) : Close a μ ν := by
  classical
  have events (E : Perm V → Prop) : μ.pr E ≤ (1 + a) * ν.pr E := by
    rw [μ.pr_eq_sum, ν.pr_eq_sum, mul_sum]
    exact sum_le_sum fun π _ => h π
  have ha : 0 ≤ a := by simpa using events fun _ => True
  exact close_of_pr_le fun E => by linarith [events E, mul_le_of_le_one_right ha (ν.pr_le_one E)]

/-- Conversely, closeness gives a pointwise bound once the keys of the permutations that are too likely are discarded. -/
theorem nearlyIndependent_of_close {keys : Law Key} {cipher : Key → Perm V} {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (h : Close (a ^ 2 / 12) (keys.map cipher) ν) (hν : WiseIndependent D ν) : NearlyIndependent keys cipher D a a := by
  classical
  set μ := keys.map cipher
  let typical (π : Perm V) : Prop := μ.mass π ≤ (1 + a / 3) * ν.mass π
  have likely : 1 - a / 3 ≤ μ.pr typical := by
    have excess : (1 + a / 3) * ν.pr (¬typical ·) ≤ μ.pr (¬typical ·) := by
      rw [μ.pr_eq_sum, ν.pr_eq_sum, mul_sum]
      exact sum_le_sum fun π hπ => (not_le.1 (mem_filter.1 hπ).2).le
    have close := h.pr_le (¬typical ·)
    have rare : ν.pr (¬typical ·) ≤ a / 4 := le_of_mul_le_mul_left (by linarith) ha
    nlinarith [μ.pr_not typical]
  have pos : 0 < μ.pr typical := by linarith
  refine ⟨fun key => typical (cipher key), ν, le_trans (by linarith) likely, hν, fun π => ?_⟩
  have hπ := ν.mass_nonneg π
  rw [← Law.cond_map, Law.mass_cond pos]
  split_ifs with typ
  · rw [div_le_iff₀ pos, mul_right_comm]
    exact typ.trans (mul_le_mul_of_nonneg_right (by nlinarith) hπ)
  · positivity

variable [AddCommGroup V] {Q Q' a a' : ℝ}

theorem Resists.mono (h : Resists μ Q a) (hQ : Q' ≤ Q) (ha : a ≤ a') : Resists μ Q' a' :=
  fun A hA => (h A (hA.trans hQ)).trans ha

/-- The probability of the discarded keys is added to the advantage only once. -/
theorem Resists.of_close (h : Resists ν Q a) (hc : Close δ μ ν) : Resists μ Q (δ + a) := fun A hA =>
  (abs_sub_le _ (accepts A ν) _).trans (add_le_add
    (hc.abs_ex_sub_le (fun _ => A.prob_nonneg _ _) fun _ => A.prob_le_one (Shared.Quantum.isUnitary_standardOracle _) _) (h A hA))

/-- Against an exactly `D`-wise independent cipher, `D / 2` quantum queries have no advantage at all. -/
theorem WiseIndependent.resists (h : WiseIndependent D ν) : Resists ν (D / 2) 0 :=
  Fools.resists (fun P hP => by simp [wiseIndependent_iff.1 h P hP]) le_rfl

end FeistelBeyondBirthday
