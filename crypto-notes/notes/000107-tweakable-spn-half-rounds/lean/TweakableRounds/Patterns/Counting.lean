import TweakableRounds.Patterns.AllRounds

/-!
# Listing the patterns

A pattern is chosen in three stages: the partners, then the type with `d` and `e`, and last the places where runs restart.
The sum of the bounds is computed stage by stage.
-/

noncomputable section
namespace TweakableRounds
open Finset Setting

theorem PatternType.sum_eq (g : PatternType → ℝ) :
    ∑ type, g type = g .collides + g (.falls false) + g (.falls true) + g (.bridges false) + g (.bridges true) := by
  rw [show (univ : Finset PatternType) = {.collides, .falls false, .falls true, .bridges false, .bridges true} by decide]
  simp [add_assoc]

variable {τ : Setting}

namespace Pattern

instance : DecidableEq (Pattern τ) := Classical.decEq _

/-- The sum of the bounds of a set of patterns. -/
def total (s : Finset (Pattern τ)) : ℝ := ∑ P ∈ s, P.bound

theorem total_biUnion_le {α : Type} {s : Finset α} {part : α → Finset (Pattern τ)} {g : α → ℝ}
    (h : ∀ a ∈ s, total (part a) ≤ g a) : total (s.biUnion part) ≤ ∑ a ∈ s, g a := by
  rw [← sup_eq_biUnion]
  refine (apply_sup_le_sum (f := total) sum_empty ?_ s).trans (sum_le_sum h)
  exact (le_add_of_nonneg_right (sum_nonneg fun P _ => P.bound_nonneg)).trans_eq sum_union_inter

/-! ## Where runs restart -/

/-- The patterns that differ from `P` only in `I` and `Λ`. -/
def withRestarts (P : Pattern τ) : Finset (Pattern τ) :=
  (Icc P.c τ.r).powerset.biUnion fun I => (P.J.erase P.j).powerset.biUnion fun Λ => {{ P with I, Λ }}

theorem total_withRestarts_le (P : Pattern τ) : total P.withRestarts ≤ 8 * 4 ^ (τ.r - P.c) * P.bound := by
  have same (I Λ) : total {{ P with I, Λ }} ≤ P.bound := by simp only [total, sum_singleton, bound, le_refl]
  rw [withRestarts]
  refine (total_biUnion_le fun I _ => total_biUnion_le fun Λ _ => same I Λ).trans ?_
  simp only [sum_const, card_powerset, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ P.bound_nonneg
  have rounds : #(Icc P.c τ.r) ≤ τ.r - P.c + 1 := by rw [Nat.card_Icc]; omega
  have queries : #(P.J.erase P.j) ≤ τ.r - P.c + 2 := by have := P.card_J_le; rw [card_erase_of_mem j_mem_J]; omega
  have := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos rounds) (Nat.pow_le_pow_right two_pos queries)
  exact_mod_cast this.trans_eq (by rw [show 4 = 2 * 2 from rfl, mul_pow]; ring)

/-! ## Round `c` -/

/-- The pairs `(d, e)` that each type allows. -/
def links (J₀ : Finset τ.ι) : PatternType → Finset (τ.ι × τ.ι)
  | .collides => J₀ ×ˢ univ
  | .falls _ => univ ×ˢ J₀
  | .bridges _ => univ ×ˢ univ

theorem sum_linkBound_le (j : τ.ι) {J₀ : Finset τ.ι} (few : #J₀ ≤ τ.r) :
    ∑ type, ∑ z ∈ links J₀ type, τ.linkBound j z.2 type ≤ 16 / 5 * τ.r * τ.ε := by
  have nonneg : 0 ≤ τ.q * (τ.w ^ 2 * τ.δ) := mul_nonneg (Nat.cast_nonneg _) τ.share_nonneg
  have others : τ.q * (τ.w ^ 2 * τ.δ) ≤ τ.ε := by
    have : 0 ≤ τ.w * τ.p * τ.δ := mul_nonneg (by positivity) τ.δ_pos.le
    rw [ε]
    linarith
  have collides : #J₀ * τ.ε ≤ τ.r * τ.ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 few) τ.ε_nonneg
  have falls := mul_le_mul_of_nonneg_left others (Nat.cast_nonneg #J₀)
  have bridges := mul_le_mul (others.trans τ.ε_le) others nonneg (by norm_num)
  have : τ.ε ≤ τ.r * τ.ε := le_mul_of_one_le_left τ.ε_nonneg (Nat.one_le_cast.2 τ.one_le_r)
  have card : Fintype.card τ.ι = τ.q := rfl
  simp only [PatternType.sum_eq, links, linkBound, sum_product, sum_pairBound]
  simp only [sum_const, card_univ, card, nsmul_eq_mul]
  linarith [τ.ε_nonneg]

/-- The patterns with given partners. -/
def withPartners (j : τ.ι) (c : ℕ) (partner : ℕ → τ.ι) : Finset (Pattern τ) :=
  univ.biUnion fun type => (links (insert j ((Ioc c τ.r).image partner)) type).biUnion fun z =>
    withRestarts ⟨j, c, partner, type, z.1, z.2, ∅, ∅⟩

theorem total_withPartners_le (j : τ.ι) {c : ℕ} (hc : c ∈ Icc 1 τ.r) (partner : ℕ → τ.ι) :
    total (withPartners j c partner) ≤ 128 / 5 * τ.r * 4 ^ (τ.r - c) * τ.ε ^ c * ∏ i ∈ Ioc c τ.r, τ.pairBound j (partner i) := by
  rw [mem_Icc] at hc
  have few : #(insert j ((Ioc c τ.r).image partner)) ≤ τ.r :=
    (card_J₀_le (P := ⟨j, c, partner, .collides, j, j, ∅, ∅⟩)).trans (by dsimp only; omega)
  refine (total_biUnion_le fun _ _ => total_biUnion_le fun _ _ => total_withRestarts_le _).trans ?_
  simp only [bound, ← mul_sum, ← sum_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sum_linkBound_le j few)
    (mul_nonneg (prod_nonneg fun _ _ => pairBound_nonneg ..) (pow_nonneg τ.ε_nonneg _))) (by positivity)).trans_eq ?_
  rw [show τ.ε ^ c = τ.ε ^ (c - 1) * τ.ε by rw [← pow_succ, Nat.sub_add_cancel hc.1]]
  ring

/-! ## The partners -/

/-- The patterns for `j` with a given round `c`. -/
def withRound (j : τ.ι) (c : ℕ) : Finset (Pattern τ) :=
  univ.biUnion fun π : Ioc c τ.r → τ.ι => withPartners j c fun i => if h : i ∈ Ioc c τ.r then π ⟨i, h⟩ else j

/-- The sum over the partners gives a factor `ε` for each round above `c`. -/
theorem total_withRound_le (j : τ.ι) {c : ℕ} (hc : c ∈ Icc 1 τ.r) :
    total (withRound j c) ≤ 128 / 5 * τ.r * τ.ε ^ τ.r * 4 ^ (τ.r - c) := by
  have partners : ∑ π : Ioc c τ.r → τ.ι, ∏ i ∈ Ioc c τ.r, τ.pairBound j (if h : i ∈ Ioc c τ.r then π ⟨i, h⟩ else j) =
      τ.ε ^ (τ.r - c) := calc
    _ = ∑ π : Ioc c τ.r → τ.ι, ∏ i, τ.pairBound j (π i) :=
      sum_congr rfl fun π _ => by rw [← prod_coe_sort]; exact prod_congr rfl fun i _ => by rw [dite_eq_left i.2]
    _ = ∏ _i : Ioc c τ.r, ∑ ℓ, τ.pairBound j ℓ := (Fintype.prod_sum _).symm
    _ = τ.ε ^ (τ.r - c) := by simp [sum_pairBound]
  refine (total_biUnion_le fun _ _ => total_withPartners_le j hc _).trans_eq ?_
  rw [← mul_sum, partners, mul_assoc, ← pow_add, Nat.add_sub_cancel' (mem_Icc.1 hc).2]
  ring

/-- No pattern has been left out. -/
theorem Valid.mem_withRound {P : Pattern τ} (valid : P.Valid) : P ∈ univ.biUnion fun j => (Icc 1 τ.r).biUnion (withRound j) := by
  have partner : (fun i => if _ : i ∈ Ioc P.c τ.r then P.partner i else P.j) = P.partner :=
    funext fun i => by split_ifs with h; exacts [rfl, (valid.partner_eq i h).symm]
  have link : (P.d, P.e) ∈ links P.J₀ P.type := by
    have := valid.restriction
    cases type : P.type <;> simp_all [Restriction, links]
  refine mem_biUnion.2 ⟨P.j, mem_univ _, mem_biUnion.2 ⟨P.c, mem_Icc.2 ⟨valid.one_le_c, valid.c_le⟩,
    mem_biUnion.2 ⟨fun i => P.partner i, mem_univ _, ?_⟩⟩⟩
  simp only [partner, withPartners, withRestarts, mem_biUnion, mem_powerset, mem_singleton]
  exact ⟨P.type, mem_univ _, (P.d, P.e), link, P.I, valid.I_subset, P.Λ, valid.Λ_subset, rfl⟩

end Pattern
end TweakableRounds
