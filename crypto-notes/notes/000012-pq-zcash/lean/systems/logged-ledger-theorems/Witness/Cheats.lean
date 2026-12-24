import Join.EightRoundNode
import Join.LaidKnowledgeHiding
import Join.KitBuilt
/-! Provers that beat a verifier with one test dropped; the set of accepted views is not affine; S10's first errors to one decimal. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger.Witness
section
open ApprovalProof
variable {L S : Type} [Field L] [Fintype L] [Fintype S] (o : S ↪ L) (e f v : S → L)
/-- Without T2, any parts pass: the degree test and T1 hold at all coins, whether or not v = e f. -/
theorem no_T2 : ∃ tl : Tail L S, ∀ z : S ⊕ S ⊕ S → L, tl.2.2.natDegree ≤ 2 * Fintype.card S - 2 ∧ ∑ p, z p * brk o e f v tl p = 0 := by
  refine ⟨(e, f, Lagrange.interpolate univ o v), fun z => ⟨?_, sum_eq_zero fun p _ => mul_eq_zero_of_right _ ?_⟩⟩
  · have : (Lagrange.interpolate univ o v).natDegree ≤ Fintype.card S - 1 :=
      natDegree_le_iff_degree_le.2 (Lagrange.degree_interpolate_le v o.injective.injOn)
    dsimp only; omega
  rcases p with σ | σ | σ
  exacts [sub_self _, sub_self _, sub_eq_zero.2 (Lagrange.eval_interpolate_at_node _ o.injective.injOn (mem_univ σ))]
end
section
open ApprovalProof
variable {B L D I S J Je G0 Gp Wc Qc : Type} {m : ℕ} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L] [Fintype D]
  [Fintype I] [Fintype S] [Fintype J] [Fintype Je] [Fintype G0] [Fintype Gp] [Fintype Wc] [Fintype Qc]
  (Y : ApprovalProof.Lay B L D I S J Je G0 Gp Wc Qc m)
/-- The parts of accepted views (the test inside Views) are no affine set: three pass and y1 - y2 + y3 fails. -/
theorem test_not_affine (r) (σ : S) (j : Je) : ∃ y1 y2 y3, Y.inner.test r y1 ∧ Y.inner.test r y2 ∧ Y.inner.test r y3 ∧
    ¬ Y.inner.test r (y1 - y2 + y3) := by
  let y : L → L → Cl Je J × S → L := fun a b z => Sum.elim (fun i => if i = j then (Y.τ.ψ (Y.je j)).symm a else 0)
    (Sum.elim (fun i => if i = Y.τ.o then b else 0) fun i => if i = Y.τ.o then
      (Y.gates.e r 0 z.2 + a) * (Y.gates.f r 0 z.2 + b) - Y.gates.v r 0 z.2 else 0) z.1
  have t : ∀ a b, Y.inner.test r (y a b) := fun a b s => by
    simp [y, ApprovalProof.Lay.gates, apply_ite (Y.τ.ψ _), Y.τ.ψo]
  refine ⟨y 1 0, y 0 0, y 0 1, t _ _, t _ _, t _ _, fun h => ?_⟩
  have a := h σ; have b := t 1 0 σ; have c := t 0 0 σ; have d := t 0 1 σ
  simp only [ApprovalProof.Lay.gates, Pi.add_apply, Pi.sub_apply, map_add, map_sub, sum_add_distrib, sum_sub_distrib] at a b c d
  simp [y, apply_ite (Y.τ.ψ _), Y.τ.ψo] at a b c d
  exact one_ne_zero (α := L) (by linear_combination -a + b - c + d)
end
section
open TapeTheorems.NodeRounds TapeTheorems.NodeRounds.Sys
variable {F B K' K J I A1 A2 T2 E σ Q : Type} [Field F] [Field B] [Field K'] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K'] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E] [Fintype σ]
  [Fintype Q] {S : Sys F B K J I A1 A2 T2 E σ Q} {nf : ℕ} {X : Wide S nf} {I' : Type} [Fintype I'] {P : Pack F B I J I' S.k S.Dom}
theorem one_sum {A : Type} [Fintype A] {p : A → K} (i : Function.Injective p) (a0 : A) (n : ℕ) :
    ∃ u : K[X], u.natDegree ≤ (n + 1) * (Fintype.card A - 1) ∧ ∑ a, u.eval (p a) = 1 :=
  ⟨Lagrange.basis univ p a0, by rw [Lagrange.natDegree_basis i.injOn (mem_univ _), card_univ]; nlinarith [Nat.zero_le (n * (Fintype.card A - 1))],
    by rw [sum_eq_single a0 (fun b _ n => Lagrange.eval_basis_of_ne n.symm (mem_univ _)) (by simp)]
       exact Lagrange.eval_basis_self i.injOn (mem_univ _)⟩
/-- On ANY rows, solving slot c or not, a prover passes every test of slot c but J(ξ4) = nv J'(z_c), at all challenges. So the
statement is false without that test, and false for a native value that the prover may choose. -/
theorem no_c4 (h : X.OK) (a0 : A1) (b0 : A2) (hP : P.OK S) (W : S.Rows) (f : I' → B[X]) (pd : ∀ i, (f i).natDegree ≤ P.μ * S.k - 1)
    (pc : ∀ i j, P.y.cmp (f i) j = vp (W (P.rw (i, j)))) (ψ : I' → K'[X]) (hψ : ∀ i, (ψ i).natDegree ≤ S.r) (c y ρ2) :
    ∃ P1 P' ω, ∀ x1, ∃ P2 P2', ∀ x2, ∃ Jp, ∀ x4, ∃ J' J'', ∀ x5, ∃ v, ∀ θ, ∃ g', ∀ ρ8 nv, Jp.eval x4 = nv * J'.eval (X.z c) →
      X.Accept P c y nv (fun i p => (f i).eval p.1) ψ (∑ i, ψ i * (f i).map (algebraMap B K')) ρ2 x1 x2 x4 x5 θ ρ8
        ⟨P1, P', P2, P2', Jp, J', J'', ω, v, g'⟩ := by
  obtain ⟨u1, d1, s1⟩ := one_sum h.ok.i1 a0 S.d
  obtain ⟨u2, d2, s2⟩ := one_sum h.ok.i2 b0 S.d
  obtain ⟨P', a2, b2⟩ := Wide.pf1b h W ρ2.2.2
  refine ⟨C (∑ e, S.la ρ2.1 e * y e) * u1, P', ∑ a, ρ2.2.1 a * P'.eval (S.p1 a), fun x1 => ?_⟩
  obtain ⟨P2', a4, b4⟩ := Wide.pf2b h W ρ2.2.2 x1
  refine ⟨C ((C (∑ e, S.la ρ2.1 e * y e) * u1).eval x1) * u2, P2', fun x2 =>
    ⟨monomial (S.m + nf - 1) ((C ((C (∑ e, S.la ρ2.1 e * y e) * u1).eval x1) * u2).eval x2), fun x4 => ?_⟩⟩
  obtain ⟨J', a5, b5⟩ := Wide.pfJ' h W ρ2.1 x1 x2 x4
  obtain ⟨J'', a6, b6⟩ := Wide.pfJ'' h W ρ2.2.2 x1 x2
  exact ⟨J', J'', fun x5 => ⟨_, fun θ => ⟨_, fun ρ8 nv e => ⟨(natDegree_C_mul_le _ _).trans d1, a2, (natDegree_C_mul_le _ _).trans d2, a4,
    (natDegree_monomial_le _).trans (by omega), a5, a6, by simp only [eval_mul, eval_C, ← mul_sum, s1, mul_one],
    by simp only [eval_mul, eval_C, ← mul_sum, s2, mul_one], coeff_monomial_same _ _, e, b5 _, rfl, by simp only [b2, b4],
    by simp only [b4, b6, Wide.sumJ'' h], b6 _, Pack.complete hP W f pd pc ψ hψ _ θ ρ8⟩⟩⟩⟩
end
set_option exponentiation.threshold 200000 in
/-- The first errors of the merge proofs are below 2^-143.8 and 2^-152.5. -/
theorem first_errors : (65536).choose (2 * 1640 + 2 * 696 + 1) ^ 5 * 2 ^ 719 ≤
      ((2 * 1640 + 3 * 696 - 1 - 696).choose (2 * 1640 + 696) * (2 ^ 31) ^ (696 + 1)) ^ 5 ∧
    (65536).choose (1 * 1640 + 2 * 194 + 1) ^ 2 * 2 ^ 305 ≤ ((1 * 1640 + 3 * 194 - 1 - 194).choose (1 * 1640 + 194) * (2 ^ 63) ^ (194 + 1)) ^ 2 := by
  simp only [← ClaimLayer.LayerProofs.ch_eq]; decide +kernel
/-- built_ok's constants are above four of S10's entries: 143.8, 152.5, 133.2 and the group's 119.7. -/
theorem built_above : 2 ^ (143 * 5) < 2 ^ 719 ∧ 2 ^ (152 * 2) < 2 ^ 305 ∧ 2 ^ (133 * 5) < 2 ^ 666 ∧ 2 ^ 1280 < 316 ^ 10 * 2 ^ 1197 := by
  decide +kernel
end LoggedLedger.Witness
