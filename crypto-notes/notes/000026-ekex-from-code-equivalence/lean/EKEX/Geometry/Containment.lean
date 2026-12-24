import EKEX.Geometry.RandomCodes
import EKEX.Geometry.Counting

/-! # The chance that a random code, or its dual, contains given vectors

An isometry that fixes the vectors before it moves the next vector to a uniform point of its orbit, and both the orbit and
its part in the dual of a code can be counted. -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode
variable {p : ℕ} [Modulus p] {I : Type} [Fintype I] {h j : ℕ} {W X : Code p I} {x : I → ZMod p}

@[elab_as_elim] theorem induction_on_lines {P : Code p I → Prop} (W : Code p I) (bot : P ⊥)
    (step : ∀ W x, x ∉ W → P W → P (W ⊔ line x)) : P W := by
  induction d : W.dim generalizing W with
  | zero => exact eq_bot_of_dim d ▸ bot
  | succ k ih =>
    obtain ⟨U, -, le, e⟩ := exists_dim_eq (h := k) (bot_le : ⊥ ≤ W) (by rw [dim_bot]; omega) (by omega)
    obtain ⟨x, m, n⟩ := exists_of_dim_lt (X := U) (Y := W) (by omega)
    exact eq_of_dim_le (sup_le le (line_le.2 m)) (by rw [dim_sup_line n]; omega) ▸ step U x n (ih U e)

theorem pr_smul_vector (n : x ∉ W) (E : (I → ZMod p) → Prop) :
    ((fixing W).pr fun g => E (g • x)) = (num fun z => Like W x z ∧ E z) / num (Like W x) := by
  rw [← pr_uniformOn ⟨x, by simp, rfl, n⟩, ← fixing_smul_vector n, Law.pr_map]

theorem abs_num_like_le (long : 2 * W.dim + 130 ≤ Fintype.card I) (x : I → ZMod p) :
    |num (Like W x) - p ^ W.dual.dim / p| ≤ 2 * tiny * (p ^ W.dual.dim / p) := abs_num_norm_outside_le le_rfl long x _

theorem pr_smul_mem_le (n : x ∉ W) (long : 2 * W.dim + 130 ≤ Fintype.card I) (X : Code p I) :
    ((fixing W).pr fun g => g • x ∈ X) ≤ 1.01 * (p ^ (X.dim + W.dim + 1) / p ^ Fintype.card I) := by
  have q := p_pos (p := p)
  have M : (0 : ℝ) < p ^ W.dual.dim / p := by positivity
  have lo : (p : ℝ) ^ W.dual.dim / p / 1.01 ≤ num (Like W x) := by
    have := (abs_le.1 (abs_num_like_le long x)).1
    rw [div_le_iff₀ (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right tiny_le M.le]
  rw [pr_smul_vector n (· ∈ X)]
  refine (div_le_div₀ (by positivity) ((num_mono fun _ k => k.2).trans (num_mem X).le) (by positivity) lo).trans_eq ?_
  rw [← dim_add_dim_dual W]; simp only [pow_add]; field_simp

/-- To add a vector to `W`, we may as well add a uniform vector of its orbit. -/
theorem ex_sup_line (F : Code p I → Code p I → ℝ) (kept : ∀ (g : Isom p I) W X, F (g • W) (g • X) = F W X) :
    (randomCode p I h).ex (F (W ⊔ line x)) =
      (randomCode p I h).ex fun X => (fixing W).ex fun g => F (W ⊔ line (g • x)) X := by
  refine ((Law.ex_comm ..).trans ((fixing_congr fun g a => ?_).trans (Law.ex_const _ _))).symm
  rw [← ex_randomCode_smul g]
  exact Law.ex_congr _ fun X => by rw [← kept g (W ⊔ line x), smul_sup, smul_line, a.smul_of_le le_rfl]

/-- A random code contains a given space of dimension at most `j` with probability about `p ^ (h + j - n)` for each dimension, or less. -/
theorem pr_le_randomCode (d : 2 * h ≤ Fintype.card I) (long : 2 * j + 130 ≤ Fintype.card I + 2) (W : Code p I)
    (small : W.dim ≤ j) :
    ((randomCode p I h).pr fun X => W ≤ X) ≤ (1.01 * ((p : ℝ) ^ (h + j) / p ^ Fintype.card I)) ^ W.dim := by
  classical
  have q := p_pos (p := p)
  induction W using induction_on_lines with
  | bot => rw [dim_bot, pow_zero]; exact Law.pr_le_one ..
  | step W x n ih =>
    rw [dim_sup_line n] at small ⊢
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans_eq (pow_succ ..).symm)
    rw [Law.pr_eq, Law.pr_eq, ← Law.ex_mul_const, ex_sup_line (fun W X => if W ≤ X then 1 else 0) (by simp)]
    refine Law.ex_mono_support _ fun X m => ?_
    have s := ((mem_support_randomCode d).1 m).2
    by_cases le : W ≤ X
    · simp only [sup_le_iff, le, true_and, line_le, ite_true, one_mul, ← Law.pr_eq]
      refine (pr_smul_mem_le n (by omega) X).trans ?_
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (p_pow_le (by omega)) (by positivity)) (by norm_num)
    · simp [le]

theorem pr_mem_orbit (n : x ≠ 0) (long : 130 ≤ Fintype.card I) (X : Code p I) :
    ((fixing (⊥ : Code p I)).pr fun g => x ∈ g • X) ≤ 1.01 * (p ^ (X.dim + 1) / p ^ Fintype.card I) := by
  have := pr_smul_mem_le (W := ⊥) (x := x) (by simpa using n) (by rw [dim_bot]; omega) X
  rw [dim_bot, Law.pr, ← fixing_inv] at this
  exact (Law.pr_congr _ fun _ => mem_smul).trans_le this

theorem pr_mem_randomCode (d : 2 * h ≤ Fintype.card I) (long : 130 ≤ Fintype.card I) (n : x ≠ 0) :
    ((randomCode p I h).pr fun X => x ∈ X) ≤ 1.01 * (p ^ (h + 1) / p ^ Fintype.card I) := by
  obtain ⟨X, s⟩ := exists_selfOrthogonal (p := p) d
  rw [randomCode_eq_orbit s, Law.pr_map, ← s.2]; exact pr_mem_orbit n long X

theorem pr_mem_dual_randomCode (d : 2 * h ≤ Fintype.card I) (long : 130 ≤ Fintype.card I) (n : x ≠ 0) :
    ((randomCode p I h).pr fun X => x ∈ X.dual) ≤ 1.01 * (p / p ^ h) := by
  obtain ⟨X, s⟩ := exists_selfOrthogonal (p := p) d
  have q := p_pos (p := p)
  simp only [randomCode_eq_orbit s, Law.pr_map, ← smul_dual]
  refine (pr_mem_orbit n long X.dual).trans_eq ?_
  rw [← dim_add_dim_dual X, s.2]; simp only [pow_add]; field_simp

/-- A random code detects every nonzero vector of a small space. -/
theorem pr_not_detects (d : 2 * h ≤ Fintype.card I) (long : 130 ≤ Fintype.card I) (W : Code p I) :
    ((randomCode p I h).pr fun X => ¬Detects X W) ≤ 1.05 * (p ^ W.dim / p ^ h) := by
  classical
  have q := p_large (p := p)
  let s : Finset (I → ZMod p) := {x | x ∈ W ∧ x ≠ 0}
  -- One such vector brings its `p - 1` multiples with it.
  have many : ((randomCode p I h).pr fun X => ¬Detects X W) ≤
      (randomCode p I h).pr fun X => (p : ℝ) - 1 ≤ #{x ∈ s | x ∈ X.dual} := Law.pr_mono _ fun X n => by
    simp only [detects_iff, not_forall] at n
    obtain ⟨w, m, k, ne⟩ := n
    have := card_le_card_of_injOn (s := univ.erase (0 : ZMod p)) (t := {x ∈ s | x ∈ X.dual}) (· • w)
      (fun c hc => by simpa [s, ne, W.smul_mem c m, X.dual.smul_mem c k, -mem_dual] using hc)
      fun a _ b _ e => smul_left_injective _ ne e
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at this
    rw [sub_le_iff_le_add]; exact_mod_cast Nat.le_add_of_sub_le this
  have size : (#s : ℝ) ≤ p ^ W.dim := by
    rw [← num_mem]; exact le_trans (by simp [s, num_eq_sum]) (num_mono (P := fun x => x ∈ W ∧ x ≠ 0) fun _ k => k.1)
  refine (many.trans (Law.pr_ge_le _ (fun _ => Nat.cast_nonneg _) (by linarith))).trans ?_
  rw [Law.ex_card_filter _ s fun x (X : Code p I) => x ∈ X.dual, div_le_iff₀ (by linarith)]
  refine (sum_le_sum fun x m => pr_mem_dual_randomCode d long (mem_filter.1 m).2.2).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right size (by positivity)).trans ?_
  have : (0 : ℝ) < p ^ W.dim / p ^ h := by positivity
  rw [show (p : ℝ) ^ W.dim * (1.01 * (p / p ^ h)) = 1.01 * p * (p ^ W.dim / p ^ h) by ring]
  nlinarith

theorem pr_not_detects_le (d : 2 * h ≤ Fintype.card I) (small : W.dim + 65 ≤ h) :
    ((randomCode p I h).pr fun X => ¬Detects X W) ≤ tiny :=
  (pr_not_detects d (by omega) W).trans <| (mul_le_mul_of_nonneg_left (p_pow_div_le small) (by norm_num)).trans <| by
    unfold tiny negligible; norm_num

theorem exists_detects (d : 2 * h ≤ Fintype.card I) (small : W.dim + 65 ≤ h) :
    ∃ X : Code p I, SelfOrthogonal h X ∧ Detects X W := by
  obtain ⟨X, m, k⟩ := Law.exists_not_of_pr_lt_one _ (((pr_not_detects_le d small).trans tiny_le).trans_lt (by norm_num))
  exact ⟨X, (mem_support_randomCode d).1 m, not_not.1 k⟩

theorem close_detects (d : 2 * h ≤ Fintype.card I) (small : W.dim + 65 ≤ h) :
    Close tiny (randomCode p I h) (uniformOn fun X => SelfOrthogonal h X ∧ Detects X W) := by
  rw [← cond_uniformOn (exists_detects d small)]
  exact (close_cond _ _).mono (pr_not_detects_le d small)

end EKEX.Geometry
