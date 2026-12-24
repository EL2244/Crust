import FlatLedger.ColumnKnowledge
/-! For the reach property: the rows Q reach every (P_1, P_2, P_3, v_0) that the homogeneous checks allow. -/
open Finset BigOperators Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace FlatLedger.PaymentProof
open TapeTheorems

theorem sum_blocks {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ j ∈ range (5 * n), f j = ∑ d ∈ range n, ∑ e ∈ range 5, f (5 * d + e) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ n]

/-- pi = sum Z^(5d) chi_d with chi_d of degree 5 and any values at r that fit pi(r). -/
theorem split {K : Type} [Field K] {n : ℕ} (n0 : 0 < n) {π : K[X]} (hd : π.natDegree ≤ 5 * n) (r : K) (v : ℕ → K)
    (h : π.eval r = ∑ d ∈ range n, r ^ (5 * d) * v d) :
    ∃ χ : ℕ → K[X], (∀ d, (χ d).natDegree ≤ 5 ∧ (χ d).eval r = v d) ∧
      ∀ a, ∑ d ∈ range n, a ^ (5 * d) * (χ d).eval a = π.eval a := by
  obtain ⟨ρ, hρ⟩ : X - C r ∣ π - ∑ d ∈ range n, C (v d) * X ^ (5 * d) := dvd_iff_isRoot.2 (by
    rw [IsRoot, eval_sub, h, eval_finset_sum, sub_eq_zero]
    exact sum_congr rfl fun d _ => by rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm])
  have dρ : ρ.natDegree < 5 * n := by
    by_cases z : ρ = 0
    · rw [z, natDegree_zero]; omega
    · have : (π - ∑ d ∈ range n, C (v d) * X ^ (5 * d)).natDegree ≤ 5 * n := (natDegree_sub_le _ _).trans (max_le hd
        (natDegree_sum_le_of_forall_le _ _ fun d hd => (natDegree_C_mul_X_pow_le _ _).trans (by
          have := mem_range.1 hd; omega)))
      rw [hρ, natDegree_mul (X_sub_C_ne_zero r) z, natDegree_X_sub_C] at this
      omega
  refine ⟨fun d => C (v d) + (X - C r) * ∑ e ∈ range 5, C (ρ.coeff (5 * d + e)) * X ^ e, fun d => ⟨?_, by simp⟩, fun a => ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
    have : (∑ e ∈ range 5, C (ρ.coeff (5 * d + e)) * X ^ e).natDegree ≤ 4 :=
      natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 he; omega)
    rw [natDegree_X_sub_C]; omega
  · have := congrArg (eval a) hρ
    rw [eval_mul, eval_eq_sum_range' dρ, sum_blocks, eval_sub, sub_eq_iff_eq_add', eval_finset_sum, mul_sum,
      ← sum_add_distrib] at this
    rw [this]
    refine sum_congr rfl fun d _ => ?_
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finset_sum, mul_add, mul_sum, pow_add]
    congr 1
    · ring
    · exact sum_congr rfl fun _ _ => by ring

namespace Par
variable {k B K F Inst : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] (P : Par k B K F Inst)

/-- The ranges (i, d), d < m_i - 1, partition [0, Delta): entry j < Delta is (ax j, ix j). -/
structure Ranges where
  ax : Fin P.k0 → Fin 3
  ix : Fin P.k0 → ℕ
  into : ∀ i d, d < #(P.D i) - 1 → (P.rg i d : ℕ) < P.Δ ∧ ax (P.rg i d) = i ∧ ix (P.rg i d) = d
  onto : ∀ j : Fin P.k0, (j : ℕ) < P.Δ → P.rg (ax j) (ix j) = j

noncomputable def w0Q (Q : Option (Fin 3 × Fin 5) → Fin P.k0 → K) (z : Pt K) (j : Fin P.k0) : K :=
  Q none j + ∑ e : Fin 3 × Fin 5, z e.1 ^ ((e.2 : ℕ) + 1) * Q (some e) j
theorem w0_eq (W : P.Tab) : P.w0 W = P.w0Q fun e => P.wide fun b => W (.inr (e, b)) := rfl

theorem L_sum (i) : ∑ b ∈ P.D i, P.L i (P.o i) b = 1 := by
  rw [sum_congr rfl fun b hb => P.L_grid (P.ho i) hb]; simp [P.ho i]
theorem L_ne {i} {a r : K} (hr : r ∉ P.D i) : P.L i a r ≠ 0 := by
  rw [L, Lagrange.basis, eval_prod]
  refine prod_ne_zero_iff.2 fun b hb => ?_
  have h1 : a - b ≠ 0 := sub_ne_zero.2 (ne_of_mem_erase hb).symm
  have h2 : r - b ≠ 0 := sub_ne_zero.2 fun e => hr (e ▸ mem_of_mem_erase hb)
  simp [Lagrange.basisDivisor, h1, h2]
theorem Λ_sum (z : Pt K) (g : Fin 3 → K) : ∑ i, P.Λ i z * g i =
    P.L 1 (P.o 1) (z 1) * P.L 2 (P.o 2) (z 2) * g 0 + P.L 0 (P.o 0) (z 0) * P.L 2 (P.o 2) (z 2) * g 1 +
      P.L 0 (P.o 0) (z 0) * P.L 1 (P.o 1) (z 1) * g 2 := by
  have e0 : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have e1 : (univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have e2 : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  simp [Fin.sum_univ_three, Λ, e0, e1, e2]

theorem masks (G : P.Ranges) {r : Pt K} (hr : ∀ i, r i ∉ P.D i) (p : Fin 3 → K → K) (dp : ∀ i, PD (P.d i) (p i))
    (v0 : Fin P.k0 → K) (dv : ∀ j : Fin P.k0, P.Δ ≤ j → v0 j = 0)
    (c2 : ∑ a ∈ P.D 1, p 1 a = p 0 (r 0)) (c2' : ∑ a ∈ P.D 2, p 2 a = p 1 (r 1)) (c3 : p 2 (r 2) = P.Ψ r v0) :
    ∃ Q : Option (Fin 3 × Fin 5) → Fin P.k0 → K, (∀ j : Fin P.k0, P.Δ ≤ j → Q none j = 0) ∧
      (∀ e (j : Fin P.k0), ¬ ((j : ℕ) < P.Δ ∧ G.ax j = e.1) → Q (some e) j = 0) ∧ P.w0Q Q r = v0 ∧
      (∀ a, ∑ b ∈ P.D 1, ∑ c ∈ P.D 2, P.Ψ ![a, b, c] (P.w0Q Q ![a, b, c]) = p 0 a) ∧
      (∀ b, ∑ c ∈ P.D 2, P.Ψ ![r 0, b, c] (P.w0Q Q ![r 0, b, c]) = p 1 b) ∧
      ∀ c, P.Ψ ![r 0, r 1, c] (P.w0Q Q ![r 0, r 1, c]) = p 2 c := by
  obtain ⟨l, hl⟩ : ∃ l : Fin 3 → K → K, ∀ i, P.L i (P.o i) = l i := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin 3 → K, ∀ i, ∑ e ∈ range (#(P.D i) - 1), r i ^ (5 * e) * v0 (P.rg i e) = s i := ⟨_, fun _ => rfl⟩
  have ne : ∀ i, l i (r i) ≠ 0 := fun i => hl i ▸ P.L_ne (hr i)
  have one : ∀ i, ∑ b ∈ P.D i, l i b = 1 := fun i => hl i ▸ P.L_sum i
  have dl : ∀ i, PD (P.d i) (l i) := fun i => hl i ▸ (P.L_pd (P.ho i)).mono (by unfold d; omega)
  have n0 := ne 0
  have n1 := ne 1
  rw [Ψ, Λ_sum] at c3
  simp only [hl, hs] at c3
  let σ2 : K := (p 1 (r 1) - (l 1 (r 1) * s 0 + l 0 (r 0) * s 1)) / (l 0 (r 0) * l 1 (r 1))
  let σ1 : K := (p 0 (r 0) - (s 0 + l 0 (r 0) * σ2)) / l 0 (r 0)
  let π : Fin 3 → K → K := ![fun a => p 0 a + -(σ1 + σ2) * l 0 a,
    fun b => (l 0 (r 0))⁻¹ * (p 1 b + -(s 0 + l 0 (r 0) * σ2) * l 1 b),
    fun c => (l 0 (r 0) * l 1 (r 1))⁻¹ * (p 2 c + -(l 1 (r 1) * s 0 + l 0 (r 0) * s 1) * l 2 c)]
  have dπ : ∀ i, PD (P.d i) (π i) := fun i => by
    fin_cases i
    exacts [(dp 0).add ((dl 0).cmul _), ((dp 1).add ((dl 1).cmul _)).cmul _, ((dp 2).add ((dl 2).cmul _)).cmul _]
  have r0 : π 0 (r 0) = s 0 := by simp only [π, σ1, Matrix.cons_val_zero]; field_simp; ring
  have r1 : π 1 (r 1) = s 1 := by simp only [π, σ2, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp; ring
  have r2 : π 2 (r 2) = s 2 := by simp only [π, Matrix.cons_val, c3]; field_simp; ring
  have s2 : ∑ c ∈ P.D 2, π 2 c = σ2 := by
    simp only [π, σ2, Matrix.cons_val, ← mul_sum, sum_add_distrib, one, c2']; field_simp; ring
  have s1 : ∑ b ∈ P.D 1, π 1 b = σ1 := by
    simp only [π, σ1, Matrix.cons_val_one, Matrix.cons_val_zero, ← mul_sum, sum_add_distrib, one, c2]; field_simp; ring
  have rr : ∀ i, π i (r i) = s i := fun i => by fin_cases i; exacts [r0, r1, r2]
  choose π' dπ' eπ' using dπ
  choose χ hχ eχ using fun i => split (n := #(P.D i) - 1) (by have := P.D3 i; omega) (dπ' i) (r i) (fun e => v0 (P.rg i e))
    (by rw [eπ', rr, hs])
  let Q : Option (Fin 3 × Fin 5) → Fin P.k0 → K := fun e j => match e with
    | none => if (j : ℕ) < P.Δ then (χ (G.ax j) (G.ix j)).coeff 0 else 0
    | some e => if (j : ℕ) < P.Δ ∧ G.ax j = e.1 then (χ (G.ax j) (G.ix j)).coeff (e.2 + 1) else 0
  have wq : ∀ (z : Pt K) (j : Fin P.k0), (j : ℕ) < P.Δ → P.w0Q Q z j = (χ (G.ax j) (G.ix j)).eval (z (G.ax j)) := fun z j hj => by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hχ _ _).1), sum_range_succ', add_comm, ← Fin.sum_univ_eq_sum_range
      fun e => (χ (G.ax j) (G.ix j)).coeff (e + 1) * z (G.ax j) ^ (e + 1)]
    simp only [w0Q, Q, hj, if_true, true_and, Fintype.sum_prod_type, mul_ite, mul_zero, pow_zero, mul_one]
    rw [sum_comm]
    simp [mul_comm]
  have form : ∀ z : Pt K, P.Ψ z (P.w0Q Q z) = l 1 (z 1) * l 2 (z 2) * π 0 (z 0) + l 0 (z 0) * l 2 (z 2) * π 1 (z 1) +
      l 0 (z 0) * l 1 (z 1) * π 2 (z 2) := fun z => by
    rw [← hl, ← hl, ← hl, ← P.Λ_sum z fun i => π i (z i)]
    refine sum_congr rfl fun i _ => ?_
    rw [← eπ', ← eχ]
    refine congrArg _ (sum_congr rfl fun e he => ?_)
    obtain ⟨a, b, c⟩ := G.into i e (mem_range.1 he)
    rw [wq z _ a, b, c]
  have t1 : ∀ a b, ∑ c ∈ P.D 2, P.Ψ ![a, b, c] (P.w0Q Q ![a, b, c]) = π 0 a * l 1 b + l 0 a * π 1 b + l 0 a * σ2 * l 1 b :=
    fun a b => by
      simp only [form, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sum_add_distrib, ← mul_sum, ← sum_mul, one, s2]
      ring
  refine ⟨Q, fun j hj => if_neg (not_lt.2 hj), fun e j h => if_neg h, funext fun j => ?_, fun a => ?_, fun b => ?_, fun c => ?_⟩
  · by_cases hj : (j : ℕ) < P.Δ
    · rw [wq r j hj, (hχ _ _).2, G.onto j hj]
    · simp [w0Q, Q, hj, dv j (not_lt.1 hj)]
  · simp only [t1, sum_add_distrib, ← mul_sum, one, s1]
    simp only [π, Matrix.cons_val_zero]; ring
  · rw [t1, r0]
    simp only [π, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp; ring
  · rw [form]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, r0, r1]
    simp only [π, Matrix.cons_val]; field_simp; ring
end Par
end FlatLedger.PaymentProof
