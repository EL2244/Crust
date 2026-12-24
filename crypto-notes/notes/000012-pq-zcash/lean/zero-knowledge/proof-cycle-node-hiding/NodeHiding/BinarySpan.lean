import MaskedHiding.MultilinearRank
/-! spanning over 𝔽₂ with eqSpan -/
open Finset Classical Module
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding

section a
variable {k F : Type} [Field k] [Field F] [Algebra k F] [Finite k] [Finite F]
theorem span_step_three {n d d' : ℕ} {p a b c : ℝ} (hp : 0 ≤ p) (h : ∀ U : Submodule k F, d ≤ finrank k U →
    ((unif F).Pr fun r => finrank k (U ⊔ scale r U : Submodule k F) < d') ≤ p)
    (hx : PS k F n d ≤ a ∧ PS k F (n + 1) d ≤ b ∧ PS k F (n + 1 + 1) d ≤ c) :
    PS k F (n + 1) d' ≤ a + p ∧ PS k F (n + 1 + 1) d' ≤ b + p * (a + p) ∧
      PS k F (n + 1 + 1 + 1) d' ≤ c + p * (b + p * (a + p)) := by
  have h0 := PS_one hp h hx.1
  have h1 := (PS_step hp h).trans (add_le_add hx.2.1 (mul_le_mul_of_nonneg_left h0 hp))
  exact ⟨h0, h1, (PS_step hp h).trans (add_le_add hx.2.2 (mul_le_mul_of_nonneg_left h1 hp))⟩
end a

section two
variable {F : Type} [Field F] [Finite F] [Algebra (ZMod 2) F]
theorem rk192 (hF : Nat.card F = 2 ^ 192) : finrank (ZMod 2) F = 192 :=
  rank_of_card (a := 1) one_pos (by simp) (by simpa using hF)

theorem sA' (hF : Nat.card F = 2 ^ 192) (e : ℕ) (U : Submodule (ZMod 2) F) (h : e ≤ finrank (ZMod 2) U) :
    ((unif F).Pr fun r => finrank (ZMod 2) (U ⊔ scale r U : Submodule (ZMod 2) F) < 2 * e)
      ≤ 2 ^ (2 * e) / 2 ^ 192 := by
  refine (stepA U (rk192 hF) h).trans ?_
  simp only [Nat.card_zmod, Nat.cast_ofNat]
  rw [two_mul, pow_add, mul_div_assoc ((2:ℝ) ^ e), show (2:ℝ) - 1 = 1 by norm_num, div_one]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem sB' (hF : Nat.card F = 2 ^ 192) (U : Submodule (ZMod 2) F) (h : 2 * 64 ≤ finrank (ZMod 2) U) :
    ((unif F).Pr fun r => finrank (ZMod 2) (U ⊔ scale r U : Submodule (ZMod 2) F) < 192) ≤ 1 / 2 ^ 64 := by
  refine (stepB U U (rk192 hF) h h le_rfl).trans ?_
  simp only [Nat.card_zmod, Nat.cast_ofNat]; norm_num

theorem span10 (hF : Nat.card F = 2 ^ 192) :
    ((unif (Fin 10 → F)).Pr fun r => eqSpan (ZMod 2) r ≠ ⊤) ≤ 4.01 / 2 ^ 192 := by
  have z := (PS_zero (k := ZMod 2) (K := F)).le
  have h1 := span_step_three (by positivity) (sA' hF 1) ⟨z, PS_mono.trans z, PS_mono.trans (PS_mono.trans z)⟩
  have h2 := span_step_three (by positivity) (sA' hF 2) h1
  have h3 := span_step_three (by positivity) (sA' hF 4) h2
  have h4 := span_step_three (by positivity) (sA' hF 8) h3
  have h5 := span_step_three (by positivity) (sA' hF 16) h4
  have h6 := span_step_three (by positivity) (sA' hF 32) h5
  have h7 := span_step_three (by positivity) (sA' hF 64) h6
  have h8 := (span_step_three (by positivity) (sB' hF) h7).2.2
  refine (Pr_le _ fun r hr => ?_).trans (h8.trans (by norm_num))
  by_contra n; exact hr (top_of_rank (by rwa [rk192 hF]))
end two

section b
variable {K F : Type} [Field K] [Field F] [Algebra K F]
theorem stab (h3 : finrank K F = 3) (U : Submodule K F) (h0 : U ≠ ⊥) {y : F}
    (hy : y ∉ Set.range (algebraMap K F)) (h : scale y U ≤ U) : U = ⊤ := by
  let A : Subalgebra K F :=
    { carrier := {r | ∀ u ∈ U, r * u ∈ U}
      mul_mem' := fun a b u hu => by rw [mul_assoc]; exact a _ (b u hu)
      add_mem' := fun a b u hu => by rw [add_mul]; exact add_mem (a u hu) (b u hu)
      algebraMap_mem' := fun r u hu => by rw [← Algebra.smul_def]; exact U.smul_mem r hu }
  have := Subalgebra.isSimpleOrder_of_finrank_prime K F (by rw [h3]; norm_num)
  have m : y ∈ A := fun u hu => h (Submodule.mem_map_of_mem hu)
  rcases eq_bot_or_eq_top A with e | e
  · rw [e] at m; exact (hy (Algebra.mem_bot.mp m)).elim
  · obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff U).mp h0
    refine eq_top_iff.mpr fun v _ => ?_
    have : v * u⁻¹ ∈ A := e ▸ Algebra.mem_top
    simpa [u0] using this u hu

variable (K) in
def out (y : F) : ℕ := if y ∉ Set.range (algebraMap K F) then 1 else 0

theorem rank_cnt (h3 : finrank K F = 3) : ∀ (n : ℕ) (r : Fin n → F),
    finrank K (eqSpan K r) = min 3 (1 + ∑ e, out K (r e))
  | 0, r => by
    have : eqSpan K r = Submodule.span K {1} := by
      unfold eqSpan; congr 1; ext v
      exact ⟨fun ⟨b, h⟩ => by simpa [eqv] using h.symm, fun h => ⟨fun _ => false, by simpa [eqv] using h.symm⟩⟩
    rw [this, finrank_span_singleton one_ne_zero]; simp
  | n + 1, r => by
    have : FiniteDimensional K F := FiniteDimensional.of_finrank_pos (by omega)
    have ih := rank_cnt h3 n (Fin.tail r)
    rw [Fin.sum_univ_succ]
    conv_lhs => rw [← Fin.cons_self_tail r, eqSpan_cons]
    generalize eqSpan K (Fin.tail r) = U at *
    simp only [Fin.tail] at ih
    generalize ∑ e : Fin n, out K (r e.succ) = m at *
    by_cases c : r 0 ∈ Set.range (algebraMap K F)
    · obtain ⟨a, ha⟩ := c
      have : scale (r 0) U ≤ U := by
        rintro _ ⟨u, hu, rfl⟩
        simpa [← ha, ← Algebra.smul_def] using U.smul_mem a hu
      rw [sup_eq_left.mpr this, ih, out, if_neg (not_not.mpr ⟨a, ha⟩), zero_add]
    · rw [out, if_pos c]
      have a := Submodule.finrank_add_le_finrank_add_finrank U (scale (r 0) U)
      have b : finrank K (scale (r 0) U) ≤ finrank K U := Submodule.finrank_map_le _ _
      have d := (U ⊔ scale (r 0) U).finrank_le
      have e := Submodule.finrank_mono (le_sup_left (a := U) (b := scale (r 0) U))
      by_cases t : U = ⊤
      · have : finrank K U = 3 := by rw [t, finrank_top, h3]
        omega
      · have u0 : U ≠ ⊥ := fun e => by rw [e, finrank_bot] at ih; omega
        have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (le_sup_left (a := U) (b := scale (r 0) U))
          fun e => t (stab h3 U u0 c (le_sup_right.trans e.ge)))
        omega

theorem span_iff (h3 : finrank K F = 3) {n : ℕ} (r : Fin n → F) : eqSpan K r = ⊤ ↔
    ∃ e e', e ≠ e' ∧ r e ∉ Set.range (algebraMap K F) ∧ r e' ∉ Set.range (algebraMap K F) := by
  have : FiniteDimensional K F := FiniteDimensional.of_finrank_pos (by omega)
  have a := rank_cnt h3 n r
  have b : eqSpan K r = ⊤ ↔ finrank K (eqSpan K r) = 3 :=
    ⟨fun e => by rw [e, finrank_top, h3], fun e => Submodule.eq_top_of_finrank_eq (by rw [e, h3])⟩
  have c := Finset.one_lt_card (s := univ.filter fun e => r e ∉ Set.range (algebraMap K F))
  rw [card_filter] at c
  simp only [mem_filter, mem_univ, true_and] at c
  have d : 1 < ∑ e, out K (r e) ↔ _ := c
  rw [b, a]
  generalize ∑ e, out K (r e) = m at *
  constructor
  · intro h; obtain ⟨e, x, e', y, z⟩ := d.mp (by omega); exact ⟨e, e', z, x, y⟩
  · rintro ⟨e, e', z, x, y⟩; have := d.mpr ⟨e, x, e', y, z⟩; clear c d; omega
end b
end NodeHiding
