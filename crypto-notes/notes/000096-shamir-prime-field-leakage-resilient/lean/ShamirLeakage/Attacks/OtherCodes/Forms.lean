import Shared.LinearAlgebra.Binomial
import Shared.Probability.Basic

/-!
# Random sparse forms are independent (Theorem A.1, Step 1)

A party's share is the secret plus an alternating sum of four hidden values. If the four are chosen at random, then any
few parties use more than two values apiece between them. Some value is then used only once, so the shares can be
prescribed one after another.
-/

namespace ShamirLeakage.OtherCodes

open Finset Real

variable {n r t : ℕ}

/-- The paper's `g_i(y)`: the alternating sum of the four hidden values that `a` selects. -/
def alternating {G : Type*} [AddCommGroup G] (a : Fin 4 → Fin r) (y : Fin r → G) : G :=
  y (a 0) - y (a 1) + y (a 2) - y (a 3)

/-- Any `u` parties, for `1 ≤ u ≤ t`, use more than `2 u` of the hidden values. -/
def Expands (a : Fin n → Fin 4 → Fin r) (t : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → #S ≤ t → 2 * #S < #((S ×ˢ univ).image fun u => a u.1 u.2)

variable {a : Fin n → Fin 4 → Fin r}

theorem Expands.exists_used_once (h : Expands a t) {S : Finset (Fin n)} (hS : S.Nonempty) (ht : #S ≤ t) :
    ∃ i ∈ S, ∃ k, ∀ j ∈ S, ∀ l, a j l = a i k ↔ j = i ∧ l = k := by
  obtain ⟨v, hv, once⟩ : ∃ v ∈ (S ×ˢ univ).image fun u => a u.1 u.2, #{u ∈ S ×ˢ univ | a u.1 u.2 = v} < 2 := by
    by_contra! twice
    have few := mul_card_image_le_card _ 2 twice
    rw [card_product, card_univ, Fintype.card_fin] at few
    have many := h S hS ht
    omega
  obtain ⟨⟨i, k⟩, hi, rfl⟩ := mem_image.1 hv
  refine ⟨i, (mem_product.1 hi).1, k, fun j hj l => ⟨fun same => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩⟩
  exact Prod.mk.inj <| card_le_one.1 (Nat.le_of_lt_succ once) (j, l) (by simp [hj, same]) _ (mem_filter.2 ⟨hi, rfl⟩)

/-- The alternating sums of any `t` parties can be prescribed. -/
theorem Expands.exists_alternating_eq {F : Type} [Field F] (h : Expands a t) (target : Fin n → F) (S : Finset (Fin n))
    (ht : #S ≤ t) : ∃ y : Fin r → F, ∀ i ∈ S, alternating (a i) y = target i := by
  induction S using Finset.strongInduction with | H S ih => ?_
  obtain rfl | hS := S.eq_empty_or_nonempty
  · exact ⟨0, by simp⟩
  obtain ⟨i, hi, k, once⟩ := h.exists_used_once hS ht
  obtain ⟨y, hy⟩ := ih _ (erase_ssubset hi) (card_erase_le.trans ht)
  refine ⟨fun v => y v + if v = a i k then (-1) ^ k.val * (target i - alternating (a i) y) else 0, fun j hj => ?_⟩
  simp only [alternating, once j hj] at hy ⊢
  by_cases hji : j = i
  · fin_cases k <;> simp [hji] <;> ring
  · simpa [hji] using hy j (mem_erase.2 ⟨hji, hj⟩)

/-- The union bound over `u` parties and `2 u` hidden values. -/
theorem choose_mul_choose_mul_le {u : ℕ} (hu : 0 < u) (hr : 0 < r) (h : 432 * n * u ≤ r ^ 2) :
    n.choose u * (r.choose (2 * u) * ((2 * u / r : ℝ) ^ 4) ^ u) ≤ (1 / 4) ^ u := by
  have choose_le (m k : ℕ) : (m.choose k : ℝ) ≤ (3 * m / k) ^ k :=
    (Nat.choose_le_exp_mul_div_pow m k).trans (by gcongr; exact exp_one_lt_three.le)
  calc _ ≤ (3 * n / u : ℝ) ^ u * ((3 * r / (2 * u : ℕ) : ℝ) ^ (2 * u) * ((2 * u / r : ℝ) ^ 4) ^ u) := by
        gcongr <;> apply choose_le
    _ = (108 * n * u / r ^ 2) ^ u := by
        rw [pow_mul, ← mul_pow, ← mul_pow]
        congr 1
        push_cast
        field_simp
        ring
    _ ≤ _ := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [div_le_iff₀ (by positivity)]
        linarith [show (432 * n * u : ℝ) ≤ r ^ 2 by exact_mod_cast h]

/-- **Step 1.** A random choice of hidden values expands with probability at least `2 / 3`. -/
theorem pr_not_expands_le [NeZero r] (ht : 2 * t ≤ r) (h : 432 * n * t ≤ r ^ 2) :
    ((unif (Fin n → Fin 4 → Fin r)).pr fun a => ¬Expands a t) ≤ 1 / 3 := by
  have confined (S : Finset (Fin n)) (V : Finset (Fin r)) :
      ((unif (Fin n → Fin 4 → Fin r)).pr fun a => ∀ i ∈ S, ∀ k, a i k ∈ V) = ((#V / r : ℝ) ^ 4) ^ #S := by
    rw [unif_fun, Law.pr_pi_forall_mem _ S fun _ (b : Fin 4 → Fin r) => ∀ k, b k ∈ V, prod_const,
      pr_unif_forall (· ∈ V), pr_unif_mem, Fintype.card_fin, Fintype.card_fin]
  calc _ ≤ (unif (Fin n → Fin 4 → Fin r)).pr fun a => ∃ u ∈ Ico 1 (t + 1), ∃ S ∈ powersetCard u univ,
          ∃ V ∈ powersetCard (2 * u) univ, ∀ i ∈ S, ∀ k, a i k ∈ V := Law.pr_mono _ fun a ha => by
        simp only [Expands, not_forall, not_lt] at ha
        obtain ⟨S, hS, hSt, few⟩ := ha
        obtain ⟨V, used, -, hV⟩ := exists_subsuperset_card_eq (subset_univ _) few (by simp; omega)
        exact ⟨#S, mem_Ico.2 ⟨hS.card_pos, by omega⟩, S, by simp, V, by simp [hV],
          fun i hi k => used (mem_image.2 ⟨(i, k), by simp [hi], rfl⟩)⟩
    _ ≤ ∑ u ∈ Ico 1 (t + 1), (1 / 4 : ℝ) ^ u := (Law.pr_exists_mem_le _ _ _).trans <| sum_le_sum fun u hu => by
        obtain ⟨pos, le⟩ := mem_Ico.1 hu
        refine (Law.pr_exists_mem_le_card_mul _ _ fun S hS => Law.pr_exists_mem_le_card_mul
          (p := ((2 * u / r : ℝ) ^ 4) ^ u) _ _ fun V hV => ?_).trans ?_
        · simp [confined, (mem_powersetCard.1 hS).2, (mem_powersetCard.1 hV).2]
        · simp only [card_powersetCard, card_univ, Fintype.card_fin]
          exact choose_mul_choose_mul_le pos (NeZero.pos r) (h.trans' (by gcongr; omega))
    _ ≤ _ := (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (by norm_num)

end ShamirLeakage.OtherCodes
