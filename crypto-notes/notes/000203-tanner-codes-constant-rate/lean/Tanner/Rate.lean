import Tanner.Series
import Tanner.Rate.Root
import Tanner.Rate.Box
import Tanner.Rate.Fixed
import Tanner.Rate.Offsets

/-!
# The rate (Section 3)

1. Any chosen values are the constant terms of a Taylor expansion (`Series.lean`).
2. The root of that expansion is a codeword on the cover with those values over the origin (`Rate/Root.lean`).
3. Lagrange polynomials extend this from the origin to a box (`Rate/Box.lean`).
4. The code on `Ω` is the part of the code on the cover that translations fix, and in characteristic `p` that part is
   large (`Rate/Fixed.lean`).
-/

namespace Tanner
open Finset Hypergraph LinearCode

variable {F Ω : Type} [Field F] {s : ℕ}

theorem TakesAllValues.dim_restrict {C : LinearCode F Ω} {S : Finset Ω} (h : TakesAllValues C S) :
    (C.restrict (Subtype.val : S → Ω)).dim = #S := by
  have : C.restrict (Subtype.val : S → Ω) = ⊤ := top_unique fun y _ => by
    obtain ⟨f, hf, agree⟩ := h (Function.extend Subtype.val y 0)
    exact mem_restrict.2 ⟨f, hf, funext fun ω => (agree ω ω.2).trans (Subtype.val_injective.extend_apply ..)⟩
  rw [dim, this, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem TakesAllValues.card_le_dim [Finite Ω] {C : LinearCode F Ω} {S : Finset Ω} (h : TakesAllValues C S) :
    #S ≤ C.dim :=
  h.dim_restrict ▸ Submodule.finrank_map_le ..

variable [Fintype F]

/-- A function that has a Taylor expansion extends to a codeword on the cover. -/
theorem HasTaylor.exists_codeword {H : Hypergraph F s Ω} {b : Fin s → Fin s → ℕ} {φ : Ω → F} (h : HasTaylor H b φ) :
    ∃ f ∈ H.cover.code fun i => ∑ j ∈ univ.erase i, b i j, ∀ ω, f (ω, 0) = φ ω :=
  let ⟨D, _, expansion, values⟩ := h
  ⟨_, expansion.root_mem_code (k := D) rfl (Nat.lt_pow_self Fintype.one_lt_card),
    fun ω => (rootAt_zero (Nat.pow_pos Fintype.card_pos) _).trans (values ω)⟩

/-- **Proposition 3.4.** -/
theorem codewords_on_cover : CodewordsOnCover := by
  intro F G Ω _ _ _ _ _ s U h hU hq A nonempty
  have degree (i : Fin s) : #(A i) + offset h i - 1 = #(A i) - 1 + offset h i := by
    have := (nonempty i).card_pos
    omega
  simp only [degree]
  exact takesAllValues_box (fun φ => (hU.hasTaylor hq φ).exists_codeword) A

/-- The rate on a hypergraph is at least the rate on its cover. -/
theorem dim_cover_code_le [Finite Ω] (H : Hypergraph F s Ω) (d : Fin s → ℕ) :
    (H.cover.code d).dim ≤ Fintype.card F ^ s * (H.code d).dim := by
  obtain ⟨C, le, fixed, large⟩ := exists_fixed_subspace
    ⟨translate (F := F) (Ω := Ω) (s := s), LinearMap.ext fun f => funext fun e => by simp,
      fun τ τ' => LinearMap.ext fun f => funext fun e => by simp [add_assoc]⟩
    (H.cover.code d) fun τ _ hf => translate_mem_code hf τ
  -- A word that all translations fix comes from a word on Ω.
  have descends : C ≤ (H.code d).restrict Prod.fst := fun f hf => by
    have constant (ω : Ω) (a : Fin s → F) : f (ω, a) = f (ω, 0) := by simpa using congrFun (fixed a f hf) (ω, 0)
    refine mem_restrict.2 ⟨fun ω => f (ω, 0), mem_code.2 fun i ω => ?_, funext fun e => (constant e.1 e.2).symm⟩
    simpa only [cover_line, fun t => constant (H.line i ω t) (0 + Pi.single i t)] using mem_code.1 (le hf) i (ω, 0)
  rw [Fintype.card_fun, Fintype.card_fin] at large
  exact large.trans (Nat.mul_le_mul_left _ ((Submodule.finrank_mono descends).trans (Submodule.finrank_map_le ..)))

/-- **Theorem 3.2.** -/
theorem rate_bound : RateBound := by
  intro F G Ω _ _ _ _ _ _ s U h hU hq l hl
  choose A _ size using fun i => exists_subset_card_eq (s := (univ : Finset F)) (hl i).2
  have box := codewords_on_cover F G Ω s U h hU hq A fun i => card_pos.1 (size i ▸ (hl i).1)
  have dimension := (TakesAllValues.card_le_dim (S := univ ×ˢ Fintype.piFinset A)
    fun φ => (box φ).imp fun f hf => ⟨hf.1, fun e he => hf.2 e (by simpa using he)⟩).trans (dim_cover_code_le _ _)
  rw [card_product, Fintype.card_piFinset, card_univ, funext size,
    funext fun i => congrArg (· + offset h i - 1) (size i)] at dimension
  have q_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  rw [rate, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    div_le_div_iff₀ (pow_pos q_pos s) (Nat.cast_pos.2 Fintype.card_pos), mul_comm, mul_comm _ (_ ^ s)]
  exact_mod_cast dimension

variable {G : Type} [Group G] [MulAction Gᵐᵒᵖ Ω] [Fintype Ω] [Nonempty Ω]

/-- In terms of the local rate `ρ`: if the offsets are at most `η q`, then the rate is at least `(ρ - η) ^ s`. -/
theorem rate_bound_of_offset_le {U : Fin s → F → G} (hU : IsSquareZero U) {h : Fin s → ℕ}
    (hq : ∏ i, h i = Fintype.card F) {η ρ : ℝ} {d : ℕ} (small : ∀ i, offset h i ≤ η * Fintype.card F) (hη : η < ρ)
    (hρ : ρ ≤ 1) (hd : ρ * Fintype.card F = d + 1) :
    (ρ - η) ^ s ≤ ((ofAction (twisted h U) Ω).code fun _ => d).rate := by
  have q_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have room (i : Fin s) : offset h i < d + 1 := by
    exact_mod_cast hd ▸ (small i).trans_lt (mul_lt_mul_of_pos_right hη q_pos)
  have fits : d + 1 ≤ Fintype.card F := by exact_mod_cast hd ▸ mul_le_of_le_one_left q_pos.le hρ
  have bound := rate_bound F G Ω s U h hU hq (fun i => d + 1 - offset h i) fun i => by have := room i; omega
  rw [show (fun i => d + 1 - offset h i + offset h i - 1) = fun _ => d from
    funext fun i => by have := room i; omega] at bound
  refine le_trans ?_ bound
  calc (ρ - η) ^ s = ∏ _i : Fin s, (ρ - η) := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ => sub_nonneg.2 hη.le) fun i _ => by
      rw [le_div_iff₀ q_pos, Nat.cast_sub (room i).le]
      push_cast
      linarith [small i]

theorem rate_bound_equal_factors : RateBoundEqualFactors := by
  intro F G Ω _ _ _ _ _ _ s U h hU hq ρ d
  have one_lt : 1 < h := not_le.1 fun le =>
    (Fintype.one_lt_card (α := F)).not_ge (hq ▸ (Nat.pow_le_pow_left le s).trans_eq (one_pow s))
  refine rate_bound_of_offset_le hU (by simp [hq]) fun i => ?_
  rw [hq, Nat.cast_pow]
  exact offset_const_le one_lt i

/-- For a graph with `q = h²`, both offsets are `2 h`. -/
theorem rate_bound_two_parts {U : Fin 2 → F → G} (hU : IsSquareZero U) {h : ℕ} (hq : Fintype.card F = h ^ 2) {ρ : ℝ}
    {d : ℕ} (hη : 2 / h < ρ) (hρ : ρ ≤ 1) (hd : ρ * Fintype.card F = d + 1) :
    (ρ - 2 / h) ^ 2 ≤ ((ofAction (twisted (fun _ => h) U) Ω).code fun _ => d).rate := by
  have ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun zero => Fintype.card_ne_zero (α := F) (by simp [hq, zero])
  refine rate_bound_of_offset_le hU (by simp [hq]) (fun i => le_of_eq ?_) hη hρ hd
  rw [offset_const, hq, Nat.Ico_succ_singleton, sum_singleton]
  push_cast
  field_simp

end Tanner
