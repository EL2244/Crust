import RandomizedEncodings.Stacking.LinearMask
import RandomizedEncodings.Junk.Polynomials
import RandomizedEncodings.Calls.Rules
import RandomizedEncodings.Labels.FromCalls
import RandomizedEncodings.Labels.Statements

/-!
# Keys for long sums (Proposition 8.3)

A label of a sum is a polynomial call of degree 1. We turn it into lookups, stack their tables with half of the runs
opened, and shift by swaps. The rate is a constant times the dimension `p` of the cube. Then we mask the state.
-/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset

namespace Stacking

variable {Y Ω N : Type} [Fintype Ω] [Fintype N] {q : Ω → Y → F2} {v : N → Y → F2} {n r k p : ℕ}

omit [Fintype Ω] in
theorem label_subset_polynomial {ψ : Y → F2} (hψ : ψ ∈ Submodule.span F2 (Set.range v)) : label ψ ⊆ polynomial v 1 := by
  have linear : HasDegreeLEIn (fun y i => v i y) ψ 1 :=
    (Submodule.span_le (p := lowDegreeIn (fun y i => v i y) 1)).2
      (Set.range_subset_iff.2 fun i => HasDegreeLEIn.coord (v := fun y i => v i y) i) hψ
  exact fun f hf => ((linear.const_mul _).add (.const _)).congr fun y => (label_eq hf y).symm

section
variable (hq : IsFamily q n r v) (hn : 1 ≤ n) (hr : 1 ≤ r) (hk : 1 ≤ k) (hN : Fintype.card N ≤ 2 ^ k)
  (hp : p = 4096 * r ^ 4 * k ^ 2)

include hq hn hr hk hN hp

/-- **Proposition 8.3 (a).** -/
theorem linear_key : ∃ (B m' : ℕ) (symbol : Fin m' → Ω), Fintype.card Ω ≤ 2 * B ∧ B ≤ 2 ^ (5 * (n * p)) ∧
    m' ≤ 30 * p * B ∧ ∀ ψ ∈ Submodule.span F2 (Set.range v),
      LinearlyEncodes q (key (Fin B) ψ) (calls fun j => label (q (symbol j))) (20 * (n * p)) := by
  have := hq.nonempty
  have hΩ : Nat.card Ω ≤ 2 ^ n := Nat.card_eq_fintype_card.trans_le hq.card_le
  obtain ⟨m, hm, ρ, _, E, dec, hE, linear, hT⟩ :=
    polynomials_from_lookups (d := 1) hq hn hr le_rfl hk hN Nat.one_le_two_pow le_rfl
  have cube : 4 * (1 * (32 * r ^ 2 * k)) ^ 2 ≤ p := le_of_eq (by rw [hp]; ring)
  have hb : 1 < 1 * (32 * r ^ 2 * k) := by
    have := Nat.mul_pos (Nat.pow_pos (n := 2) hr) hk
    rw [mul_assoc]
    omega
  generalize 1 * (32 * r ^ 2 * k) = b at *
  clear hp
  have b_le : 4 * b ≤ p := by have := Nat.le_self_pow two_ne_zero b; omega
  have nb_le : 4 * (n * b) ≤ n * p := Nat.mul_left_comm n 4 b ▸ Nat.mul_le_mul_left n b_le
  have p_le : p ≤ n * p := Nat.le_mul_of_pos_left p hn
  have n_le : n ≤ n * p := Nat.le_mul_of_pos_right n (by omega)
  -- One run has at most twice as many lookups as its key has bits.
  have lookups : Nat.card (Unit × (Fin b → Ω)) = Fintype.card Ω ^ b := by simp
  have lookups_le : Fintype.card Ω ^ b ≤ 2 ^ (n * b) := pow_mul 2 n b ▸ Nat.pow_le_pow_left hq.card_le b
  have coins : Nat.card (Fin m) + Nat.card ρ = Nat.card (Unit × (Fin b → Ω)) := hE.card_coins.trans (by simp)
  have half : Fintype.card Ω ^ b ≤ 2 * m := by
    have small : (1 / 2 ^ k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (le_self_pow₀ one_le_two (by omega))
    have : (Fintype.card Ω ^ b : ℝ) ≤ 2 * m := by
      linarith [mul_le_mul_of_nonneg_right small (by positivity : (0 : ℝ) ≤ Fintype.card Ω ^ b)]
    exact_mod_cast this
  obtain ⟨L⟩ := nonempty_layout hb
  obtain ⟨m', symbol, hm', swaps⟩ := L.shiftCalls_from_labels (ν := 2 ^ p) q cube (card_input_le coins)
  rw [lookups] at hm'
  refine ⟨L.openedRuns (2 ^ p) Ω * m, m', symbol, ?_, ?_, ?_, fun ψ hψ => ?_⟩
  · have := Nat.le_self_pow (by omega : b ≠ 0) (Fintype.card Ω)
    have := Nat.le_mul_of_pos_left m ((Nat.two_pow_pos p).trans_le (L.le_openedRuns (Ω := Ω)))
    omega
  · rw [Nat.card_fin, lookups] at coins
    refine (Nat.mul_le_mul (L.openedRuns_le hΩ cube) ((Nat.le.intro coins).trans lookups_le)).trans ?_
    rw [← pow_add, add_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
  · exact hm'.trans ((Nat.mul_le_mul (by omega : 12 * p + 3 ≤ 15 * p) (Nat.mul_le_mul_left _ half)).trans_eq (by ring))
  · obtain ⟨_, _, -, -, forms⟩ := exists_linear_family hq
    obtain ⟨f, -, hf⟩ := forms ψ hψ
    have degree_one {a} (ha : a ∈ key (Fin m) ψ) : a ∈ calls fun _ => polynomial v 1 :=
      fun i => label_subset_polynomial hψ (ha i)
    have stack := L.linearlyEncodes_by_shifts (K := Unit) (q := q) (E := fun a r y j => E a r y j.2)
      (dec := linearOfAdd (fun w => dec fun ω => w ((), ω)) fun _ _ => dec.map_add _ _) cube hΩ f hf
      ⟨coins, fun a ha r j => hE.mem a (degree_one ha) r j.2, fun a ha => hE.correct a (degree_one ha),
        fun a ha y r r' e => hE.injective a (degree_one ha) y r r' (funext fun ω => congrFun e ((), ω))⟩
      (fun a a' r r' => congrArg (fun F y (j : Unit × _) => F y j.2) (linear.map_add (a, r) (a', r')))
      (fun y j => hT y j.2) (.of_linear _ (lookups.trans_le lookups_le))
    have e : L.Label (2 ^ p) Ω (Fin m) ≃ Fin (L.openedRuns (2 ^ p) Ω * m) :=
      Finite.equivFinOfCardEq (by rw [L.card_label]; simp)
    exact (((LinearlyEncodes.rename e fun _ => label ψ).trans stack).trans swaps).mono (by rw [mul_assoc 4]; omega)

/-- **Proposition 8.3 (b).** -/
theorem hidden_key : ∃ B, 1 ≤ B ∧ B ≤ 2 ^ (5 * (n * p)) ∧ ∀ ψ ∈ Submodule.span F2 (Set.range v),
    EncodedBy (key (Fin B) ψ) (labelsOf (Set.range q)) (32 * p * B) (21 * (n * p)) (21 * (n * p)) := by
  obtain ⟨q', v', hq', agree, forms⟩ := exists_linear_family hq
  obtain ⟨B, m', symbol, hΩ, hB, hm', linear⟩ := linear_key hq' hn hr hk hN hp
  have := @Fintype.card_pos Ω _ hq.nonempty
  have p_pos : 0 < p := by rw [hp]; positivity
  clear hp
  have := Nat.le_mul_of_pos_left p hn
  have := Nat.le_mul_of_pos_right n p_pos
  have := Nat.le_mul_of_pos_left B p_pos
  have size : Nat.card (Fin m') ≤ 2 ^ (5 + p + 5 * (n * p)) := by
    rw [Nat.card_fin, pow_add, pow_add]
    exact hm'.trans (Nat.mul_le_mul (Nat.mul_le_mul (by omega) p.lt_two_pow_self.le) hB)
  refine ⟨B, by omega, hB, fun ψ hψ => ?_⟩
  obtain ⟨f, hf, hψ⟩ := forms ψ hψ
  refine ((linear f hf).mask agree hψ (Nat.card_eq_fintype_card.trans_le hq.card_le) size).mono ?_ (by omega) (by omega)
  rw [mul_assoc] at hm' ⊢
  rw [Nat.card_fin, Nat.card_eq_fintype_card]
  omega

end

omit [Fintype Ω] in
/-- A linear encoding of labels by labels, written with pairs and with the decoder's matrix. -/
theorem LinearlyEncodes.toPairs {B m' D : ℕ} {ψ : Fin B → Y → F2} {φ : Fin m' → Y → F2}
    (h : LinearlyEncodes q (calls fun i => label (ψ i)) (calls fun j => label (φ j)) D) :
    ∃ (E : LabelEncoding ψ φ) (M : Y → Matrix (Fin B) (Fin m') F2), IsLinearMap F2 E.encoder ∧
      (∀ y, E.decoder y = (M y).mulVec) ∧ ∀ i j, HasDepth (Set.range q) D fun y => M y i j := by
  obtain ⟨ρ, _, E, d, h, hE, hd, depth⟩ := h
  have coin : ρ ≃ Fin (m' - B) := Finite.equivFinOfCardEq (Nat.eq_sub_of_add_eq' (by simpa using h.card_coins))
  refine ⟨h.toPairs (Equiv.refl _) coin, fun y => LinearMap.toMatrix' (linearOfAdd _ (hd (q · y))),
    (linearOfAdd _ fun x x' => ?_).isLinear, fun y => funext fun w => ?_, fun i j => ?_⟩
  · have sum : E (labels ψ (x + x').1) (fun c => (x + x').2 (coin c)) =
        E (labels ψ x.1) (fun c => x.2 (coin c)) + E (labels ψ x'.1) fun c => x'.2 (coin c) := by
      rw [← hE]
      refine congrArg (E · _) (funext fun y => funext fun i => ?_)
      simp only [labels, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring
    funext j
    simp only [IsEncoding.toPairs]
    rw [sum]
    simp only [slope, Pi.add_apply, table_add, Prod.mk_add_mk]
    rw [add_add_add_comm]
  · exact (LinearMap.toMatrix'_mulVec (linearOfAdd _ (hd (q · y))) w).symm
  · simp only [LinearMap.toMatrix'_apply]
    refine (depth.apply (e := 0) (a := fun y => Sum.elim (q · y) (Pi.single j 1)) ?_ i).mono (by omega)
    rintro (ω | j)
    exacts [.input ⟨ω, rfl⟩, .const _]

end Stacking

/-- Proposition 8.3 (b), as a link. -/
theorem link_of_mem_span : ∃ C : ℕ, ∀ (Y Ω N : Type) [Fintype Ω] [Fintype N] (n r k : ℕ) (q : Ω → Y → F2)
    (v : N → Y → F2), 1 ≤ n → 1 ≤ r → 1 ≤ k → IsFamily q n r v → Fintype.card N ≤ 2 ^ k →
    ∀ ψ ∈ Submodule.span F2 (Set.range v), Link (n * (C * r ^ 4 * k ^ 2)) (C * r ^ 4 * k ^ 2) ψ (Set.range q) := by
  refine ⟨32 * 4096, fun Y Ω N _ _ n r k q v hn hr hk hq hN ψ hψ => ?_⟩
  obtain ⟨B, hB, B_le, h⟩ := Stacking.hidden_key hq hn hr hk hN rfl
  rw [show 32 * 4096 * r ^ 4 * k ^ 2 = 32 * (4096 * r ^ 4 * k ^ 2) by ring, Nat.mul_left_comm n]
  exact ⟨B, hB, B_le.trans (Nat.pow_le_pow_right two_pos (by omega)), (h ψ hψ).mono le_rfl (by omega) (by omega)⟩

/-- **Proposition 8.3.** -/
theorem long_sums : LongSums := by
  refine ⟨32 * 4096, fun Y Ω _ n r N q v hn hr hN hq => ?_⟩
  have hlog := Nat.lt_pow_succ_log_self one_lt_two (2 * N)
  generalize Nat.log 2 (2 * N) = k at hlog ⊢
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hN : Fintype.card (Fin N) ≤ 2 ^ k := by rw [Fintype.card_fin]; omega
  obtain ⟨B, m', symbol, hΩ, B_le, hm', linear⟩ := Stacking.linear_key hq hn hr hk hN rfl
  obtain ⟨B', hB', B_le', hidden⟩ := Stacking.hidden_key hq hn hr hk hN rfl
  have := @Fintype.card_pos Ω _ hq.nonempty
  have : 0 < n * (4096 * r ^ 4 * k ^ 2) := by positivity
  rw [show 32 * 4096 * r ^ 4 * k ^ 2 = 32 * (4096 * r ^ 4 * k ^ 2) by ring]
  generalize 4096 * r ^ 4 * k ^ 2 = p at *
  simp only [Nat.mul_left_comm n 32]
  have batch : 2 ^ (5 * (n * p)) ≤ 2 ^ (32 * (n * p)) := Nat.pow_le_pow_right two_pos (by omega)
  exact ⟨⟨B, by omega, B_le.trans batch, m', hm'.trans (Nat.mul_le_mul_right _ (by omega)), symbol,
      fun ψ hψ => ((linear ψ hψ).mono (by omega)).toPairs⟩,
    B', hB', B_le'.trans batch, fun ψ hψ =>
      Nat.sub_add_cancel (by omega : 2 ≤ 32 * (n * p)) ▸ ((hidden ψ hψ).mono le_rfl (by omega) (by omega)).replaceable⟩

end RandomizedEncodings
