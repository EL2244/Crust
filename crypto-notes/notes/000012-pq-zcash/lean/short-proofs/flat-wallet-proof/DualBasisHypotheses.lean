import MaskingLemmaPolynomials

/-! The dual basis, the degree of ze, and the flat proof's M and la0 meet the hypotheses of the soundness theorems. -/
open Polynomial Finset Module
namespace SampledLists.FlatHiding
open PinProtocolCounts Fold
variable {F K : Type} [Field F] [Field K] [Algebra F K]

noncomputable def sb (F : Type) [Field F] : ℕ → F[X]
  | 0 => X
  | n + 1 => sb F n ^ 2 + sb F n
noncomputable def Xn (F : Type) [Field F] (m c : ℕ) : F[X] := ∏ b ∈ range m, if c.testBit b then sb F b else 1
noncomputable def Xd (F : Type) [Field F] (m c : ℕ) : F[X] := ∏ b ∈ range m, if c.testBit b then 1 else 1 + sb F b
local notation "Y" => (X ^ 2 + X : F[X])
lemma Ym : (Y).Monic ∧ (Y).natDegree = 2 := ⟨by monicity!, by compute_degree!⟩
lemma sb_comp : ∀ n, sb F (n + 1) = (sb F n).comp Y
  | 0 => by simp [sb]
  | n + 1 => by
    conv_rhs => rw [sb, add_comp, pow_comp, ← sb_comp n]
    rfl
lemma sb_blk : ∀ n, Blk (sb F n) (2 ^ n)
  | 0 => ⟨monic_X, natDegree_X, le_rfl⟩
  | n + 1 => by
    rw [sb_comp]
    exact ⟨(sb_blk n).mon.comp Ym.1 (by simp [Ym.2]), by rw [natDegree_comp, (sb_blk n).deg, Ym.2, pow_succ],
      Nat.one_le_two_pow⟩
lemma Xn_succ (m c) : Xn F (m + 1) c = (Xn F m (c / 2)).comp Y * if c % 2 = 1 then X else 1 := by
  simp only [Xn, prod_range_succ', Polynomial.prod_comp, Nat.testBit_succ, sb_comp, apply_ite (comp · Y), one_comp]
  simp [sb]
lemma Xd_succ (m c) : Xd F (m + 1) c = (Xd F m (c / 2)).comp Y * if c % 2 = 1 then 1 else 1 + X := by
  simp only [Xd, prod_range_succ', Polynomial.prod_comp, Nat.testBit_succ, sb_comp, apply_ite (comp · Y), one_comp,
    add_comp]
  simp [sb]
lemma Xn_deg : ∀ m c, c < 2 ^ m → (Xn F m c).Monic ∧ (Xn F m c).natDegree = c
  | 0, c, h => by simp [Xn]; omega
  | m + 1, c, h => by
    obtain ⟨a, b⟩ := Xn_deg m (c / 2) (by omega)
    have k := a.comp Ym.1 (by simp [Ym.2])
    rw [Xn_succ]
    split_ifs
    · exact ⟨k.mul monic_X, by rw [natDegree_mul_X k.ne_zero, natDegree_comp, b, Ym.2]; omega⟩
    · exact ⟨by simpa, by rw [mul_one, natDegree_comp, b, Ym.2]; omega⟩
lemma Xd_deg : ∀ m c, (Xd F m c).natDegree < 2 ^ m
  | 0, c => by simp [Xd]
  | m + 1, c => by
    have := Xd_deg m (c / 2)
    have k : (if c % 2 = 1 then 1 else 1 + X : F[X]).natDegree ≤ 1 := by split_ifs <;> compute_degree!
    rw [Xd_succ]
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_comp, Ym.2]; omega
lemma top_step (m : ℕ) (a b : F[X]) : ((a.comp Y + b.comp Y * X) %ₘ sb F (m + 1)).coeff (2 ^ (m + 1) - 1) =
    (b %ₘ sb F m).coeff (2 ^ m - 1) := by
  have B := sb_blk (F := F) m
  have p := B.pos
  have d : ∀ f : F[X], (f %ₘ sb F m).natDegree < 2 ^ m := fun f => B.deg ▸ natDegree_modByMonic_lt f B.mon
    fun e => by have := B.deg; rw [e, natDegree_one] at this; omega
  have d' : ∀ f : F[X], ((f %ₘ sb F m).comp Y).natDegree ≤ 2 ^ (m + 1) - 2 := fun f => by
    have := d f; rw [natDegree_comp, Ym.2]; omega
  rw [(div_modByMonic_unique ((a /ₘ sb F m).comp Y + (b /ₘ sb F m).comp Y * X)
    ((a %ₘ sb F m).comp Y + (b %ₘ sb F m).comp Y * X) (sb_blk (m + 1)).mon ⟨?_, degree_lt_degree ?_⟩).2,
    coeff_add, coeff_eq_zero_of_natDegree_lt ((d' a).trans_lt (by omega)), zero_add,
    show 2 ^ (m + 1) - 1 = (2 ^ m - 1) * 2 + 1 by omega, coeff_mul_X]
  · rcases (Nat.le_sub_one_of_lt (d b)).eq_or_lt with e | e
    · have := coeff_comp_degree_mul_degree (p := b %ₘ sb F m) (q := Y) (by simp [Ym.2])
      rw [Ym.2, Ym.1.leadingCoeff, one_pow, mul_one, leadingCoeff] at this
      rwa [← e]
    · rw [coeff_eq_zero_of_natDegree_lt e, coeff_eq_zero_of_natDegree_lt]
      rw [natDegree_comp, Ym.2]; omega
  · conv_rhs => rw [← modByMonic_add_div a (sb F m), ← modByMonic_add_div b (sb F m)]
    simp only [sb_comp, add_comp, mul_comp]; ring
  · rw [(sb_blk (m + 1)).deg]
    refine (natDegree_add_le _ _).trans_lt (max_lt ((d' a).trans_lt (by omega)) (natDegree_mul_le.trans_lt ?_))
    have := d' b; rw [natDegree_X]; omega
lemma gram : ∀ m c c', c < 2 ^ m → c' < 2 ^ m →
    ((Xd F m c * Xn F m c') %ₘ sb F m).coeff (2 ^ m - 1) = if c = c' then 1 else 0
  | 0, c, c', h, h' => by
    rw [ite_eq_left (by omega)]; simp [Xd, Xn, sb, modByMonic_X]
  | m + 1, c, c', h, h' => by
    have ih := gram m (c / 2) (c' / 2) (by omega) (by omega)
    rw [Xd_succ, Xn_succ, mul_mul_mul_comm, ← mul_comp]
    generalize Xd F m (c / 2) * Xn F m (c' / 2) = f at ih
    by_cases a : c % 2 = 1 <;> by_cases b : c' % 2 = 1 <;> simp only [a, b, ite_true, ite_false]
    · rw [show f.comp Y * (1 * X) = comp 0 Y + f.comp Y * X by simp, top_step, ih]
      exact if_congr (by omega) rfl rfl
    · rw [show f.comp Y * (1 * 1) = f.comp Y + comp 0 Y * X by simp, top_step, ite_eq_right (by omega)]; simp
    · rw [show f.comp Y * ((1 + X) * X) = (f * X).comp Y + comp 0 Y * X by
        simp only [mul_comp, X_comp, zero_comp]; ring, top_step, ite_eq_right (by omega)]; simp
    · rw [show f.comp Y * ((1 + X) * 1) = f.comp Y + f.comp Y * X by ring, top_step, ih]
      exact if_congr (by omega) rfl rfl
/-- X*_c = Π (1 + s_b)^(1-c_b) is dual to X_c under the top coefficient (any characteristic) -/
theorem spec_dual (m : ℕ) : (∀ c : Fin (2 ^ m), (Xn F m c).degree = (c : ℕ)) ∧
    DualB (sb_blk m) (fun c => Xn F m c) fun c => Xd F m c :=
  ⟨fun c => by rw [degree_eq_natDegree (Xn_deg m c c.2).1.ne_zero, (Xn_deg m c c.2).2], fun S _ _ _ ζ c c' => by
    rw [← map_mul, co_free _ _ _ (by
      have := natDegree_mul_le (p := Xd F m c) (q := Xn F m c')
      have := Xd_deg (F := F) m c; have := (Xn_deg (F := F) m c' c'.2).2; have := c'.2; beta_reduce; omega),
      gram m c c' c.2 c'.2]
    simp [Fin.val_inj]⟩

open IntermediateField in
/-- [K:F] = 4 and ze^(Q²) ≠ ze give degree 4 -/
theorem gen_four [Fintype F] [Finite K] (h : finrank F K = 4) {ζ : K} (hz : ζ ^ Fintype.card F ^ 2 ≠ ζ) :
    Gen F ζ 4 := by
  have : Module.Finite F K := Module.Finite.of_finite
  refine gen_of_minpoly (by_contra fun n => hz ?_)
  have := Fintype.ofFinite F⟮ζ⟯
  have d := minpoly.degree_dvd (IsIntegral.of_finite F ζ)
  have c := Module.card_eq_pow_finrank (K := F) (V := F⟮ζ⟯)
  rw [adjoin.finrank (.of_finite F ζ)] at c
  rw [h] at d
  have k := fun n => congrArg Subtype.val (FiniteField.pow_card_pow n (AdjoinSimple.gen F ζ))
  generalize (minpoly F ζ).natDegree = t at *
  have n := not_le.1 n
  interval_cases t
  · simp at d
  · simpa [c] using k 2
  · simpa [c] using k 1
  · omega

/-- M = m_et(sg), la0 f = top coefficient of f in K[Y]/(sg - et), E = D n -/
theorem spec_M [FiniteDimensional F K] {sg : F[X]} {n : ℕ} (h : Blk sg n) {et : K} (D2 : 2 ≤ finrank F K)
    (he : Gen F et (finrank F K)) :
    ((minpoly F et).comp sg).natDegree ≤ finrank F K * n ∧ (∀ u, ((minpoly F et).comp sg).eval u ≠ 0) ∧
    (∀ f, Fold.co h et (n - 1) (aeval (th sg et) ((minpoly F et).comp sg * f)) = 0) ∧
    ∀ k, ∃ f ∈ degreeLT F (2 * (finrank F K * n)), Fold.co h et (n - 1) (aeval (th sg et) f) = k := by
  have irr := minpoly.irreducible (A := F) (x := et) (.of_finite F _)
  have p := h.pos
  refine ⟨by rw [natDegree_comp, h.deg]; exact Nat.mul_le_mul_right _ (minpoly.natDegree_le _),
    fun u z => ?_, fun f => by rw [map_mul, aeval_cmp]; simp, fun k => ?_⟩
  · rw [eval_comp] at z
    have : (minpoly F et).natDegree = 1 :=
      natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root irr z)
    exact (he _ irr.ne_zero (this ▸ D2)).ne_zero (minpoly.aeval _ _)
  · obtain ⟨a, a1, a2⟩ := lift he k
    refine ⟨a.comp sg * X ^ (n - 1), lt_mul (a := finrank F K * n) (n := n) (by
      rw [natDegree_comp, h.deg]; exact Nat.mul_le_mul_right _ ((nat_le a1).trans (by omega)))
      (lt_nat (by simp; omega)) (by nlinarith), ?_⟩
    rw [map_mul, aeval_cmp, a2, ← Algebra.smul_def, map_smul, map_pow, aeval_X, Fold.co_pow h et _ _ (by omega)]
    simp
end SampledLists.FlatHiding
#print axioms SampledLists.FlatHiding.spec_dual
#print axioms SampledLists.FlatHiding.gen_four
#print axioms SampledLists.FlatHiding.spec_M
