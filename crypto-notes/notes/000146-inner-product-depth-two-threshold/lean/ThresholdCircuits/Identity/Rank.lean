import ThresholdCircuits.Identity.Factorization
import ThresholdCircuits.Identity.Partitions.Basic
import ThresholdCircuits.Identity.Polynomials

/-!
# The rank across the cut

Let `h₁, h₂, …` be the coefficients of the one series that crosses the cut. Each `hₖ` comes with a factor `y ^ k`. So in
the coefficient of `y ^ j`, one side of the cut contributes only products `h_μ` over partitions `μ` of size at most `j`.
-/

noncomputable section

namespace ThresholdCircuits.Identity

open Finset

section Expansion
variable {R : Type} [CommRing R] {n D : ℕ} {y : R} {h : ℕ → R} {B : Subring R}

/-- The element is a sum of terms `y ^ |μ| h_μ b`, where `μ` is a partition and `b` lies in `B`. -/
inductive Expansion (y : R) (h : ℕ → R) (B : Subring R) : R → Prop
  | term {s : ℕ} (μ : s.Partition) {b} : b ∈ B → Expansion y h B (y ^ s * (μ.parts.map h).prod * b)
  | add {f g} : Expansion y h B f → Expansion y h B g → Expansion y h B (f + g)

theorem Expansion.of_mem {b : R} (hb : b ∈ B) : Expansion y h B b := by
  simpa using Expansion.term (y := y) (h := h) (s := 0) default hb

theorem Expansion.mul {f g : R} (hf : Expansion y h B f) (hg : Expansion y h B g) : Expansion y h B (f * g) := by
  induction hf with
  | add _ _ i j => rw [add_mul]; exact .add i j
  | @term s μ b hb =>
    induction hg with
    | add _ _ i j => rw [mul_add]; exact .add i j
    | @term t ν c hc =>
      let union : (s + t).Partition := ⟨μ.parts + ν.parts,
        fun hv => (Multiset.mem_add.1 hv).elim μ.parts_pos ν.parts_pos, by simp [μ.parts_sum, ν.parts_sum]⟩
      refine (congrArg _ ?_).mp (Expansion.term (y := y) (h := h) union (mul_mem hb hc))
      simp only [union, Multiset.map_add, Multiset.prod_add, pow_add]
      ring

/-- These elements form a ring. -/
def expansions (y : R) (h : ℕ → R) (B : Subring R) : Subring R where
  carrier := {f | Expansion y h B f}
  zero_mem' := Expansion.of_mem (zero_mem B)
  one_mem' := Expansion.of_mem (one_mem B)
  add_mem' := Expansion.add
  mul_mem' := Expansion.mul
  neg_mem' hf := by simpa using (Expansion.of_mem (neg_mem (one_mem B))).mul hf

/-- Modulo `y ^ D`, the factors across the cut have such an expansion. -/
theorem middle_expansion (hD : 0 < D) (q : Bool) (u : Point → Fin n → R) (By : y ∈ B) (hb : ∀ i, u 1 i ∈ B)
    (hc : ∀ i, u 2 i ∈ B) : ∃ f t, Expansion y (series D q y (u 0) (u 3)).coeff B f ∧
      middle D q u (fun r i => y * u r i) = f + y ^ D * t := by
  let E := expansions y (series D q y (u 0) (u 3)).coeff B
  have values (t) (ht : t ∈ E) : H D q true y (u 0) (u 3) (y * t) ∈ E := by
    rw [← eval_series, Polynomial.eval_eq_sum_range]
    refine sum_mem fun k _ => ?_
    rcases k.eq_zero_or_pos with rfl | hk
    · rw [coeff_series_zero hD, pow_zero, mul_one]; exact one_mem E
    rw [mul_pow, ← mul_assoc, mul_comm _ (y ^ k)]
    refine mul_mem (show Expansion _ _ _ _ from ?_) (pow_mem ht k)
    simpa [hk.ne'] using Expansion.term (y := y) (h := (series D q y (u 0) (u 3)).coeff) (.indiscrete k) (one_mem B)
  let π := Ideal.Quotient.mk (Ideal.span {y ^ D})
  have hy : π y ^ D = 0 := by
    rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 dvd_rfl)
  have image {b} (hb : b ∈ B) : π b ∈ E.map π := Subring.mem_map.2 ⟨b, Expansion.of_mem hb, rfl⟩
  obtain ⟨f, hf, e⟩ := Subring.mem_map.1 <| middle_mem (q := q) (u := fun r i => π (u r i)) hy hD (image By)
    (fun i => image (hb i)) (fun i => image (hc i)) fun _ mem => by
      obtain ⟨t, ht, rfl⟩ := Subring.mem_map.1 mem
      exact Subring.mem_map.2 ⟨_, values t ht, by rw [map_H, map_mul]⟩
  have : π (middle D q u fun r i => y * u r i) = π f := by
    simp only [e, middle, side, sideTerm, wire, map_prod, map_factor, map_geom, map_mul, map_sub, map_neg, map_one]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 this)
  exact ⟨f, t, hf, by rw [← ht]; ring⟩

end Expansion

/-- A partition of size at most `j`, and an exponent that is at most `j`. -/
abbrev RankIndex (j : ℕ) : Type := Σ s : Fin (j + 1), Nat.Partition s × Fin (j + 1)

theorem card_rankIndex (j : ℕ) : Fintype.card (RankIndex j) ≤ (j + 1) ^ 2 * p j := by
  rw [Fintype.card_sigma]
  refine (sum_le_card_nsmul _ _ (p j * (j + 1)) fun i _ => ?_).trans_eq ?_
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (p_mono (Nat.le_of_lt_succ i.2))
  · rw [card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- Modulo a high power of `y`, the generating polynomial is the side `ad` times an expansion whose series `h` is on the
same side of the cut. -/
theorem generating_expansion (n : ℕ) (q : Bool) {σ : Point → Point} {A : Point → Prop}
    (hA : A (σ 0) ∧ ¬A (σ 1) ∧ ¬A (σ 2) ∧ A (σ 3)) :
    ∃ (K : Poly n) (h : ℕ → Poly n) (f t : Poly n), K ∈ ringAt A ∧ (∀ k, h k ∈ ringAt A) ∧
      Expansion Y h (ringAt (¬A ·)) f ∧ generating n q σ = K * f + Y ^ (2 * n + 1) * t := by
  obtain ⟨ha, hb, hc, hd⟩ := hA
  let u (r : Point) (i : Fin n) : Poly n := MvPolynomial.X (σ r, i)
  let sideAt (r s : Point) := side (2 * n + 1) (!q) (u r) (u s) fun i => Y * u s i
  have mem {A : Point → Prop} {r s} (hr : A (σ r)) (hs : A (σ s)) : sideAt r s ∈ ringAt A :=
    side_mem (X_mem hr) (X_mem hs) fun i => mul_mem Y_mem (X_mem hs i)
  obtain ⟨f, t, hf, e⟩ := middle_expansion (D := 2 * n + 1) (y := Y) (B := ringAt (¬A ·)) (by omega) q u Y_mem
    (X_mem hb) (X_mem hc)
  refine ⟨sideAt 0 3, _, _, sideAt 0 3 * sideAt 2 1 * t, mem ha hd, ?_, (Expansion.of_mem (mem hc hb)).mul hf, ?_⟩
  · exact coeff_series_mem (A := ringAt A) Y_mem (X_mem ha) (X_mem hd)
  · show sideAt 0 3 * (sideAt 2 1 * middle _ q u fun r i => Y * u r i) = _
    rw [e]; ring

/-- **The coefficient of `y ^ j` has rank at most `(j + 1)² p(j)`** between the points `σ 0, σ 3` and the other two. -/
theorem rank_generating {n j : ℕ} (hj : j ≤ 2 * n) (q : Bool) (σ : Point → Point) (A : Point → Prop)
    (hA : A (σ 0) ∧ ¬A (σ 1) ∧ ¬A (σ 2) ∧ A (σ 3)) {ι ι' : Type} [Fintype ι'] (α : ι → Monomial n) (β : ι' → Monomial n)
    (hα : ∀ x, α x ∈ monomialsAt A) (hβ : ∀ x, β x ∈ monomialsAt (¬A ·)) :
    (Matrix.of fun x x' => ((generating n q σ).coeff (α x + β x')).coeff j).rank ≤ (j + 1) ^ 2 * p j := by
  obtain ⟨K, h, f, t, hK, hh, hf, e⟩ := generating_expansion n q hA
  have shift (s m) (g : Poly n) : ((Y ^ s * g).coeff m).coeff j = if s ≤ j then (g.coeff m).coeff (j - s) else 0 := by
    rw [Y, ← map_pow, MvPolynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  -- Every column is a combination of these vectors.
  let left (t : RankIndex j) (x : ι) : ℤ := ((K * (t.2.1.parts.map h).prod).coeff (α x)).coeff t.2.2
  have column (x') : (fun x => ((K * f).coeff (α x + β x')).coeff j) ∈ Submodule.span ℤ (Set.range left) := by
    clear e
    induction hf with
    | add _ _ i k => simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add]; exact add_mem i k
    | @term s μ b hb =>
      have hμ : (μ.parts.map h).prod ∈ ringAt A := multiset_prod_mem _ fun _ m => by
        obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 m; exact hh k
      rw [show K * (Y ^ s * (μ.parts.map h).prod * b) = Y ^ s * (K * (μ.parts.map h).prod * b) by ring]
      simp only [shift, coeff_mul_disjoint (mul_mem hK hμ) hb (hα _) (hβ _), Polynomial.coeff_mul]
      by_cases hs : s ≤ j
      · have := Submodule.sum_mem (Submodule.span ℤ (Set.range left)) (t := antidiagonal (j - s))
          (f := fun e => (b.coeff (β x')).coeff e.2 • fun x => ((K * (μ.parts.map h).prod).coeff (α x)).coeff e.1)
          fun e he => Submodule.smul_mem _ _ <| Submodule.subset_span
            ⟨⟨⟨s, by omega⟩, μ, e.1, by have := mem_antidiagonal.1 he; omega⟩, rfl⟩
        exact (congrArg _ (funext fun x => by simp [hs, mul_comm])).mp this
      · simp only [ite_eq_right hs]; exact zero_mem _
  choose c hc using fun x' => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (column x')
  calc _ = (Matrix.of (fun x t => left t x) * Matrix.of fun t x' => c x' t).rank := by
        refine congrArg Matrix.rank (Matrix.ext fun x x' => ?_)
        rw [Matrix.of_apply, e, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, shift, ite_eq_right (by omega), add_zero,
          ← congrFun (hc x') x]
        simp [Matrix.mul_apply, mul_comm]
    _ ≤ Fintype.card (RankIndex j) := (Matrix.rank_mul_le_left ..).trans (Matrix.rank_le_card_width _)
    _ ≤ _ := card_rankIndex j

end ThresholdCircuits.Identity
