import BlockCiphers.SecretSBoxes.Notions
import ThreeXors.Background.Circuits.GaussianEliminationCircuit
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys
import ThreeXors.ThreeObjects.InvertingToDistinguishing.VotingForKeyBits

/-! Random samples hit every large set; circuits that select a marked entry and that solve linear systems. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke KeySearch SampleTests Finset Classical Pke.Keys

theorem hittingStep : HittingStep := fun W X I _ _ _ _ P n D B n0 hW hI lo => by
  have each (w : W) : ((unif (I → X)).pr fun xs => (∃ x, P w x) ∧ ∀ i, ¬P w (xs i)) ≤ (1 / 2) ^ (D + B) := by
    by_cases h : ∃ x, P w x
    · refine le_trans (Law.pr_mono _ fun xs hx => hx.2) ?_
      rw [pr_unif_forall (fun x => ¬P w x), Law.pr_not]
      refine Prediction.vt_pow (Law.pr_le_one _ _) ?_
      have c : (n : ℝ) * ((D + B : ℕ) : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hI
      have p : (0 : ℝ) < n := by exact_mod_cast n0
      generalize ((D + B : ℕ) : ℝ) = Y at c ⊢
      calc Y = n * Y * (1 / n) := by field_simp
        _ ≤ _ := mul_le_mul c (lo w h) (by positivity) (Nat.cast_nonneg _)
    · have zero : ((unif (I → X)).pr fun _ => False) = 0 := by simp [Law.pr_eq]
      exact le_trans (Law.pr_mono _ fun xs hx => h hx.1) (zero.le.trans (by positivity))
  refine (Law.pr_exists_le_card_mul_const _ each).trans ?_
  rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : Fintype.card W * 2 ^ B ≤ 1 * 2 ^ (D + B) := (pbm hW le_rfl).trans (le_of_eq (one_mul _).symm)
  exact_mod_cast this

theorem selectionStep : SelectionStep := fun I O _ _ _ => by
  have main (l : List I) : ∃ pk : (I → F2) × (I → O) → O, HasCirc pk (l.length * (3 * len O + 3)) ∧
      ∀ t o, (∃ i ∈ l, t i = 1) → ∃ i, t i = 1 ∧ pk (t, o) = o i := by
    induction l with
    | nil => exact ⟨fun _ => Classical.arbitrary O, (IsProj.const _).hasCirc, fun t o ⟨i, h, _⟩ => nomatch h⟩
    | cons a l ih =>
      obtain ⟨pk, c, ok⟩ := ih
      have p1 : IsProj fun y : (I → F2) × (I → O) => y.1 a := by fun_prop
      have p2 : IsProj fun y : (I → F2) × (I → O) => y.2 a := by fun_prop
      refine ⟨_, ((p1.hasCirc (s := 0)).ite (p2.hasCirc (s := 0)) c).mono (by rw [List.length_cons, add_mul l.length 1]; omega), fun t o ⟨i, h, e⟩ => ?_⟩
      by_cases z : t a = 1
      · exact ⟨a, z, ite_eq_left z⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact absurd e z
        · obtain ⟨j, e1, e2⟩ := ok t o ⟨i, h, e⟩
          exact ⟨j, e1, (ite_eq_right z).trans e2⟩
  obtain ⟨pk, c, ok⟩ := main (univ : Finset I).toList
  rw [Finset.length_toList, card_univ] at c
  exact ⟨pk, c, fun t o ⟨i, e⟩ => ok t o ⟨i, Finset.mem_toList.2 (mem_univ i), e⟩⟩

def bsU {D : Type} (d : D) : D → F2 := fun d' => if d' = d then 1 else 0
theorem bs_lin {D R : Type} [Fintype D] {f : (D → F2) → R → F2} (h : ∀ w w', f (w + w') = f w + f w') (w : D → F2) :
    f w = ∑ d, w d • f (bsU d) := by
  have f0 : f 0 = 0 := by
    have e := h 0 0
    rw [add_zero] at e
    exact (add_left_cancel (a := f 0) (by rw [add_zero]; exact e)).symm
  have sm (S : Finset D) : f (∑ d ∈ S, w d • bsU d) = ∑ d ∈ S, w d • f (bsU d) := by
    induction S using Finset.cons_induction with
    | empty => exact f0
    | cons a S ha ih =>
      rw [sum_cons, sum_cons, h, ih]
      rcases F2.eq_zero_or_one (w a) with z | z
      · rw [z, zero_smul, zero_smul, f0]
      · rw [z, one_smul, one_smul]
  rw [← sm]
  refine congrArg f (funext fun d' => ?_)
  rw [Finset.sum_apply]
  have e (d : D) : (w d • bsU d) d' = if d' = d then w d else 0 := by
    show w d * (if d' = d then 1 else 0) = _
    by_cases z : d' = d
    · rw [ite_eq_left z, ite_eq_left z, mul_one]
    · rw [ite_eq_right z, ite_eq_right z, mul_zero]
  rw [sum_congr rfl fun d _ => e d, sum_ite_eq, ite_eq_left (mem_univ _)]

theorem linearSystemStep : LinearSystemStep := ⟨12, fun α D R _ _ _ Λ y s τ hD hR add cΛ cy => by
  obtain ⟨M, cM, ok⟩ := Pke.Keys.W.exists_solver D R
  have cv := HasCirc.pi_const (δ := fun _ : D => R → F2) (f := fun (a : α) (d : D) => Λ (a, bsU d)) fun d =>
    cΛ.comp_proj (IsProj.id.prodMk (IsProj.const (bsU d)))
  have fin := HasCirc.pi_const (δ := fun _ : D => F2) (f := fun (q : (R → F2) × (R → D → F2)) (d : D) => ∑ k, q.1 k * q.2 k d) fun d =>
    HasCirc.sum (β := F2) (univ : Finset R) fun k _ => IsProj.op (· * ·) (f := fun q : (R → F2) × (R → D → F2) => q.1 k)
      (g := fun q => q.2 k d) (by fun_prop) (by fun_prop)
  rw [card_univ, len_F2] at fin
  refine ⟨_, (fin.comp (cy.prodMk (cM.comp cv))).mono ?_, fun a w e => ?_⟩
  · have p0 := Nat.two_pow_pos τ
    have a1 : Fintype.card D + Fintype.card R + 1 ≤ 2 ^ (2 + τ) := pbs 2 (c := 4) (by omega)
    have a2 : (Fintype.card D + Fintype.card R + 1) ^ 5 ≤ 2 ^ (12 * τ + 10) :=
      pbu _ (x := (2 + τ) * 5) ((Nat.pow_le_pow_left a1 5).trans (le_of_eq (pow_mul _ _ _).symm))
    have a3 := pbu (12 * τ + 10) (pbm hD (pbm hR (show 1 + 1 ≤ 2 ^ 1 by decide)))
    have a4 : Fintype.card D + 1 ≤ 2 ^ (12 * τ + 12) := pbu _ (x := 2 + τ) (by omega)
    have a5 := Nat.mul_le_mul_left s a4
    have top : 2 * 2 ^ (12 * τ + 10) ≤ 2 ^ (12 * τ + 12) := pbu _ (pbs (x := 12 * τ + 10) 1 (c := 2) le_rfl)
    rw [mul_add, mul_one, mul_comm] at a5
    rw [add_mul, one_mul]
    omega
  · have l := fun w => bs_lin (f := fun w => Λ (a, w)) (add a) w
    have mem : y a ∈ Submodule.span F2 (Set.range fun d => Λ (a, bsU d)) := by
      rw [← e, l w]
      exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)
    exact (l _).trans (ok _ _ mem).symm⟩

end BlockCiphers.SecretSBoxes
