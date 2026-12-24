import Proof.Weil.Divisor
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! # Norms of functions, and a non-square value of a binary form -/
namespace HashToGroup.Proof.Weil
open NistP Polynomial
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [DecidableEq K]

theorem van_exists_form (hp : p ≠ 2) {γ : K} (hγ : γ ^ p = γ) (h0 : γ ≠ 0) :
    ∃ u v : K, u ^ p = u ∧ v ^ p = v ∧ chi p (u ^ 2 - γ * v ^ 2) = -1 := by
  let ι : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hfix : ∀ a : ZMod p, ι a ^ p = ι a := fun a => by rw [← map_pow, ZMod.pow_card]
  obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p K).1 ((Subfield.mem_bot_iff_pow_eq_self K p).2 hγ)
  have hg : ι (n : ZMod p) = γ := by rw [map_intCast, hn]
  have hg0 : (n : ZMod p) ≠ 0 := fun h => h0 (by rw [← hg, h, map_zero])
  obtain ⟨ν, hν⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  have hν0 : ν ≠ 0 := fun h => hν (by rw [h]; exact IsSquare.zero)
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]; exact (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp
  obtain ⟨u, v, huv⟩ := FiniteField.exists_root_sum_quadratic (R := ZMod p) (f := X ^ 2 - C ν)
    (g := C (-(n : ZMod p)) * X ^ 2) (degree_X_pow_sub_C (by norm_num) _)
    (degree_C_mul_X_pow 2 (neg_ne_zero.2 hg0)) hodd
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_mul] at huv
  refine ⟨ι u, ι v, hfix u, hfix v, ?_⟩
  have e : ι u ^ 2 - γ * ι v ^ 2 = ι ν := by
    rw [← hg, ← map_pow, ← map_pow, ← map_mul, ← map_sub]; congr 1; linear_combination huv
  rw [e, chi, if_neg ((map_ne_zero ι).2 hν0), if_neg]
  intro h
  apply hν
  rw [ZMod.euler_criterion p hν0]
  apply ι.injective
  rw [map_pow, h, map_one]

theorem van_chi_ne_zero {z : K} (h : z ≠ 0) : chi p z ≠ 0 := by
  unfold chi; rw [if_neg h]; split_ifs <;> norm_num

theorem van_ne_zero_of_chi {z : K} (h : chi p z = -1) : z ≠ 0 := by
  rintro rfl; simp [chi] at h

namespace Data
variable [IsAlgClosed K] (d : Data K p)

theorem van_g_monic : d.g.Monic := by unfold g; monicity!

theorem van_g_natDegree : d.g.natDegree = 3 := by unfold g; compute_degree!

theorem van_g_map : d.g.map (frobenius K p) = d.g := by
  simp [g, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, frobenius_def, d.ha, d.hb]

theorem van_norm_cases {U V : K[X]} (h : U ≠ 0 ∨ V ≠ 0) :
    (U ≠ 0 ∧ (V = 0 ∨ 2 * V.natDegree + 3 < 2 * U.natDegree) ∧ (U ^ 2 - d.g * V ^ 2).natDegree = 2 * U.natDegree ∧
      (U ^ 2 - d.g * V ^ 2).leadingCoeff = U.leadingCoeff ^ 2) ∨
    (V ≠ 0 ∧ 2 * U.natDegree < 2 * V.natDegree + 3 ∧ (U ^ 2 - d.g * V ^ 2).natDegree = 2 * V.natDegree + 3 ∧
      (U ^ 2 - d.g * V ^ 2).leadingCoeff = -V.leadingCoeff ^ 2) := by
  by_cases hV : V = 0
  · left
    subst hV
    refine ⟨h.resolve_right (by simp), Or.inl rfl, ?_, ?_⟩ <;> simp
  have hd : (d.g * V ^ 2).natDegree = 2 * V.natDegree + 3 := by
    rw [natDegree_mul d.van_g_monic.ne_zero (pow_ne_zero _ hV), van_g_natDegree, natDegree_pow]; ring
  have hl : (d.g * V ^ 2).leadingCoeff = V.leadingCoeff ^ 2 := by
    rw [leadingCoeff_mul, d.van_g_monic.leadingCoeff, leadingCoeff_pow, one_mul]
  have hu : (U ^ 2).natDegree = 2 * U.natDegree := natDegree_pow _ _
  rcases lt_or_gt_of_ne (show 2 * U.natDegree ≠ 2 * V.natDegree + 3 by omega) with hlt | hlt
  · right
    have hlt' : (U ^ 2).natDegree < (d.g * V ^ 2).natDegree := by rw [hu, hd]; exact hlt
    refine ⟨hV, hlt, ?_, ?_⟩
    · rw [natDegree_sub_eq_right_of_natDegree_lt hlt', hd]
    · rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree hlt'), hl]
  · left
    have hlt' : (d.g * V ^ 2).natDegree < (U ^ 2).natDegree := by rw [hu, hd]; exact hlt
    refine ⟨?_, Or.inr hlt, ?_, ?_⟩
    · rintro rfl; simp at hlt
    · rw [natDegree_sub_eq_left_of_natDegree_lt hlt', hu]
    · rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt'), leadingCoeff_pow]

theorem van_norm_le_iff {U V : K[X]} (h : U ≠ 0 ∨ V ≠ 0) {m : ℕ} (hm : 3 ≤ m) :
    (U ^ 2 - d.g * V ^ 2).natDegree ≤ m ↔ 2 * U.natDegree ≤ m ∧ 2 * V.natDegree + 3 ≤ m := by
  rcases d.van_norm_cases h with ⟨-, h1 | h1, h2, -⟩ | ⟨-, h1, h2, -⟩
  · rw [h2, h1]; simp; omega
  · omega
  · omega

omit [IsAlgClosed K] [DecidableEq K] in
theorem van_lc_fixed {U : K[X]} (h : U.map (frobenius K p) = U) : U.leadingCoeff ^ p = U.leadingCoeff := by
  have := congrArg (fun q => q.coeff U.natDegree) h
  simpa [coeff_map, frobenius_def] using this

omit [IsAlgClosed K] [DecidableEq K] in
theorem van_eval_fixed {U : K[X]} (h : U.map (frobenius K p) = U) {x : K} (hx : x ^ p = x) :
    U.eval x ^ p = U.eval x := by
  have : U.eval x = (U.map (frobenius K p)).eval (frobenius K p x) := by rw [h, frobenius_def, hx]
  conv_rhs => rw [this, eval_map, eval₂_at_apply, frobenius_def]

theorem van_norm_lc {U V : K[X]} (h : U ≠ 0 ∨ V ≠ 0) (hU : U.map (frobenius K p) = U)
    (hV : V.map (frobenius K p) = V) : ∃ s : K, s ≠ 0 ∧ s ^ p = s ∧
      (U ^ 2 - d.g * V ^ 2).leadingCoeff * (-1) ^ (U ^ 2 - d.g * V ^ 2).natDegree = s ^ 2 := by
  rcases d.van_norm_cases h with ⟨h0, -, h2, h3⟩ | ⟨h0, -, h2, h3⟩
  · exact ⟨_, leadingCoeff_ne_zero.2 h0, van_lc_fixed hU, by rw [h2, h3, pow_mul]; simp⟩
  · exact ⟨_, leadingCoeff_ne_zero.2 h0, van_lc_fixed hV, by rw [h2, h3, pow_add, pow_mul]; ring⟩

theorem van_norm_natDegree {U V : K[X]} {D : Multiset d.P} (hD0 : 0 ∉ D) (hD : d.IsDiv U V D) :
    (U ^ 2 - d.g * V ^ 2).natDegree = D.card := by
  have h := d.isDiv_ne_zero hD0 hD
  have hl : (U ^ 2 - d.g * V ^ 2).leadingCoeff ≠ 0 := by
    rcases d.van_norm_cases h with ⟨h0, -, -, h3⟩ | ⟨h0, -, -, h3⟩
    · rw [h3]; exact pow_ne_zero _ (leadingCoeff_ne_zero.2 h0)
    · rw [h3]; exact neg_ne_zero.2 (pow_ne_zero _ (leadingCoeff_ne_zero.2 h0))
  rw [d.isDiv_norm hD0 hD, natDegree_C_mul hl]
  have := natDegree_multiset_prod_X_sub_C_eq_card (D.map d.xc)
  rwa [Multiset.map_map, Multiset.card_map] at this

theorem van_eval_prod {D : Multiset d.P} (hD0 : 0 ∉ D) :
    ((D.map (fun P => X - C (d.xc P))).prod).eval d.c = (-1) ^ D.card * (D.map d.xf).prod := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons P D ih =>
    rw [Multiset.mem_cons, not_or] at hD0
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, ih hD0.2, Multiset.map_cons, Multiset.prod_cons,
      Multiset.card_cons, pow_succ]
    cases P with
    | zero => exact absurd rfl hD0.1
    | some x y h => simp [xc, xf]; ring

/-- A stable divisor of sum zero is cut out by a function over the prime field. -/
theorem van_exists_fun_fixed {D : Multiset d.P} (hD0 : 0 ∉ D) (hs : D.sum = 0) (hst : D.map d.fr = D) :
    ∃ U V, U.map (frobenius K p) = U ∧ V.map (frobenius K p) = V ∧ d.IsDiv U V D := by
  obtain ⟨U, V, h⟩ := d.exists_fun hD0 hs
  have h' := d.isDiv_fr hD0 h
  rw [hst] at h'
  obtain ⟨l, hl, hU, hV⟩ := d.isDiv_scalar hD0 h h'
  obtain ⟨γ, hγ, hγl⟩ : ∃ γ : K, γ ≠ 0 ∧ γ ^ p = l * γ := by
    rcases d.isDiv_ne_zero hD0 h with h0 | h0
    · refine ⟨U.leadingCoeff, leadingCoeff_ne_zero.2 h0, ?_⟩
      simpa [coeff_map, frobenius_def] using congrArg (fun q => q.coeff U.natDegree) hU
    · refine ⟨V.leadingCoeff, leadingCoeff_ne_zero.2 h0, ?_⟩
      simpa [coeff_map, frobenius_def] using congrArg (fun q => q.coeff V.natDegree) hV
  have key : ∀ W : K[X], W.map (frobenius K p) = C l * W →
      (C γ⁻¹ * W).map (frobenius K p) = C γ⁻¹ * W := by
    intro W hW
    rw [Polynomial.map_mul, map_C, hW, ← mul_assoc, ← C_mul, frobenius_def, inv_pow, hγl]
    congr 2; field_simp
  exact ⟨_, _, key U hU, key V hV, d.isDiv_smul h (inv_ne_zero hγ)⟩

end Data
end HashToGroup.Proof.Weil
