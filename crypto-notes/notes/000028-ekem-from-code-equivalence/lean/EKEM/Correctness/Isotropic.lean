import EKEM.Background.Forms
import Shared.Probability.Basic

/-! # Counting isotropic vectors in a coset

A quadratic polynomial of large rank takes each value about equally often. Two of its values differ by an affine
function, so they collide with probability about `1 / 37`, and that bounds the probability of any one value. -/

noncomputable section
namespace EKEM.Isotropic
open Module Finset Submodule

variable {V : Type} [AddCommGroup V] [Module F V] [QuadraticSpace F V] [Module.Finite F V] {U W : Submodule F V}

theorem finrank_inf_ortho (h : U ⊓ W.ortho = ⊥) : finrank F ↥(W ⊓ U.ortho) + finrank F U = finrank F W := by
  have count := (W ⊓ U.ortho).finrank_add_finrank_ortho
  rw [ortho_inf, ortho_ortho, finrank_sup_of_disjoint (disjoint_iff.2 h).symm] at count
  have := W.finrank_add_finrank_ortho
  omega

omit [QuadraticSpace F V] in
theorem card_eq (W : Submodule F V) : (Nat.card W : ℝ) = 37 ^ finrank F W := by
  rw [natCard_eq_pow_finrank (K := F), Nat.card_zmod]
  norm_num

variable [Finite V]

theorem sq_pr_sub_le (W : Submodule F V) (c : V) :
    (((unif W).pr fun v => form (c + v) (c + v) = 0) - 1 / 37) ^ 2 ≤
      37 ^ finrank F ↥(W ⊓ W.ortho) / 37 ^ finrank F W := by
  classical
  let Q (v : W) : F := form (c + v) (c + v)
  let π (t : F) := (unif W).pr (Q · = t)
  have radical : ((unif W).pr fun a => a.1 ∈ W.ortho) = 37 ^ finrank F ↥(W ⊓ W.ortho) / 37 ^ finrank F W := by
    rw [pr_unif', ← card_eq, ← card_eq, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ W) (· ∈ W.ortho))]
    rfl
  have affine (a : W) (ha : a.1 ∉ W.ortho) : ((unif W).pr fun v => Q (v + a) = Q v) = 1 / 37 := by
    obtain ⟨b, hb, ne⟩ : ∃ b ∈ W, form a.1 b ≠ 0 := by simpa [mem_ortho'] using ha
    have onto : Function.Surjective (form a.1 ∘ₗ W.subtype).toAddMonoidHom := fun t =>
      ⟨(t / form a.1 b) • ⟨b, hb⟩, by simp [ne]⟩
    refine (Law.pr_congr _ fun v => ?_).trans ((pr_eq_of_unif (law_of_surjective _ onto)
      ((-2 * form a.1 c - form a.1 a.1) / 2)).trans (by rw [card_F]; rfl))
    change _ ↔ form a.1 v.1 = _
    simp only [Q, Submodule.coe_add, map_add, LinearMap.add_apply, form_comm c a.1, form_comm v.1 a.1]
    rw [eq_div_iff (by decide)]
    constructor <;> intro h <;> linear_combination h
  have collision : ∑ t, π t * π t ≤ 1 / 37 + (unif W).pr fun a => a.1 ∈ W.ortho :=
    calc _ = (unif W).ex fun v => π (Q v) := ((law Q).ex_eq_sum π).symm
      _ = (unif W).ex fun v => (unif W).pr fun a => Q (v + a) = Q v :=
        Law.ex_congr _ fun v => (pr_unif_comp (law_add_left v) (Q · = Q v)).symm
      _ = (unif W).ex fun a => (unif W).pr fun v => Q (v + a) = Q v := Law.ex_comm ..
      _ ≤ _ := Law.ex_le_add_pr _ (by norm_num) (fun _ => Law.pr_le_one ..) fun a ha => (affine a ha).le
  have total : ∑ t, π t = 1 := (law Q).sum_pr
  have variance : ∑ t, (π t - 1 / 37) ^ 2 = ∑ t, π t * π t - 1 / 37 := by
    simp only [show ∀ x : ℝ, (x - 1 / 37) ^ 2 = x * x - 2 / 37 * x + 1 / 37 ^ 2 from fun x => by ring]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, total, sum_const, card_univ, card_F, nsmul_eq_mul]
    push_cast
    ring
  have one := single_le_sum (f := fun t => (π t - 1 / 37) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 0)
  exact one.trans (by linarith)

/-- In a coset of a large non-degenerate space, being isotropic and being orthogonal to `U` are almost independent
conditions. -/
theorem card_le (hW : W ⊓ W.ortho = ⊥) (hU : U ⊓ W.ortho = ⊥) (large : 2 * finrank F U + 6 ≤ finrank F W) (c : V) :
    (Nat.card {v // v - c ∈ W ∧ v ∈ U.ortho ∧ form v v = 0} : ℝ) ≤
      1.001 * 37 ^ finrank F W / 37 ^ (finrank F U + 1) := by
  rcases isEmpty_or_nonempty {v // v - c ∈ W ∧ v ∈ U.ortho ∧ form v v = 0} with _ | ⟨⟨d, hd⟩⟩
  · rw [Nat.card_of_isEmpty, Nat.cast_zero]; positivity
  have dim := finrank_inf_ortho hU
  have le : W ⊓ U.ortho ≤ W := inf_le_left
  have count : Nat.card {v // v - c ∈ W ∧ v ∈ U.ortho ∧ form v v = 0} ≤
      Nat.card {v : ↥(W ⊓ U.ortho) // form (d + v) (d + v) = 0} :=
    Nat.card_le_card_of_injective
      (fun v => ⟨⟨v - d, sub_sub_sub_cancel_right v.1 d c ▸ W.sub_mem v.2.1 hd.1, U.ortho.sub_mem v.2.2.1 hd.2.1⟩,
        by rw [add_sub_cancel]; exact v.2.2.2⟩)
      fun _ _ h => Subtype.ext (sub_left_injective (congrArg (·.1.1) h))
  generalize W ⊓ U.ortho = W' at dim le count
  have radical : finrank F ↥(W' ⊓ W'.ortho) + 6 ≤ finrank F W' := by
    have := finrank_inf_ortho (le_bot_iff.1 ((inf_le_inf_right _ le).trans hW.le))
    have := finrank_mono (inf_le_inf_right W'.ortho le)
    omega
  have small : (37 : ℝ) ^ finrank F ↥(W' ⊓ W'.ortho) / 37 ^ finrank F W' ≤ 1 / 37 ^ 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
    exact pow_le_pow_right₀ (by norm_num) radical
  have fraction : ((unif W').pr fun v => form (d + v) (d + v) = 0) ≤ 1.001 / 37 := by
    have := (sq_pr_sub_le W' d).trans small
    generalize Law.pr _ _ = x at this ⊢
    nlinarith
  rw [pr_unif', card_eq, div_le_iff₀ (by positivity)] at fraction
  refine (Nat.cast_le.2 count).trans (fraction.trans (le_of_eq ?_))
  rw [← dim, pow_add, pow_succ]
  field_simp

end EKEM.Isotropic
