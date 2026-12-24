import CircuitMinimization.Basic.Learner
import CircuitMinimization.Hints.Occam
import CircuitMinimization.Hints.Polynomial
import Foundations.Circuit.Select

/-! # Counting gives a learner

This is Lemma 11.5. By the isolation lemma of Valiant and Vazirani, random affine equations often leave exactly one description that is
consistent with the examples. The sum of all descriptions that are left is then that description, and each of its bits is the sum of a
polynomial. (The paper finds the bits one after another.) The learner tries several systems of equations and uses the first sum that is
consistent. -/

noncomputable section
namespace CircuitMinimization
open Pke Finset

namespace LookupFormula
variable {n v ν K g q : ℕ} (F : LookupFormula n v ν K g)

/-- The sum of the consistent descriptions that satisfy the equations h. -/
def candidate {ι : Type} [Fintype ι] (h : ι → Option (Idx (V v)) → F2) (ξ : Data q ν K g) : V v :=
  fun a => ∑ d, F.consistent ξ d * zeroSet h d * d a

theorem candidate_consistent {ι : Type} [Fintype ι] {h : ι → Option (Idx (V v)) → F2} {ξ : Data q ν K g}
    (isolated : #((univ.filter (F.consistent ξ · = 1)).filter (zeroSet h · = 1)) = 1) : F.consistent ξ (F.candidate h ξ) = 1 := by
  obtain ⟨d, only⟩ := card_eq_one.1 isolated
  have left (d') : F.consistent ξ d' * zeroSet h d' = 1 ↔ d' = d := by
    rw [F2.mul_eq_one_iff]
    simpa using Finset.ext_iff.1 only d'
  have : F.candidate h ξ = d := funext fun a => (sum_eq_single_of_mem d (mem_univ _) fun d' _ ne => by
    rw [F2.ne_one_iff.1 (mt (left d').1 ne), zero_mul]).trans (by rw [(left d).2 rfl, one_mul])
  exact this ▸ (F2.mul_eq_one_iff.1 ((left d).2 rfl)).1

variable {y D S : ℕ} (big : 24 ≤ y) (short : v ≤ y) (factors : K ≤ y) (pointers : 2 ^ g ≤ y)
  (easy : Notions.SumsEasy v D (· ≤ y ^ 9) S)
include big short factors pointers easy

/-- If sums are easy, then a random circuit finds a consistent description whenever there is one. -/
theorem exists_search (few : ν ≤ y) (examples : q ≤ y ^ 3) (degree : q * (1 + K * (1 + g)) + (v + 1) + 1 ≤ D) :
    ∃ (R : Coins) (search : R → Data q ν K g → V v), (∀ r, HasCirc (search r) (y ^ 11 * (S + 1))) ∧
      ∀ ξ d, F.consistent ξ d = 1 → (unif R).pr (fun r => F.consistent ξ (search r ξ) ≠ 1) ≤ 1 / 8 := by
  obtain ⟨Ω, _, _, equations, isolates⟩ := exists_isolation_unique (V v)
  have length : len (V v) = v := by simp
  have polynomial := F.consistent_arith big few factors pointers examples
  have sums (ω) : HasCirc (F.candidate (q := q) (equations ω)) (Fintype.card (Fin v) * S) := .pi_const fun a =>
    sum_is_easy easy (((polynomial.mul ((zeroSet_arith (equations ω)).comp_proj IsProj.id.snd)).mul
      (IsProj.hasArith (f := fun p : Data q ν K g × V v => p.2 a) (by fun_prop))).mono le_rfl (by simpa using degree)) (by
        simp only [len_prod, len_fun, len_F2, Fintype.card_fin, Fintype.card_fun, ZMod.card]
        monomial_bound big)
  choose search circuit first using fun r : Fin (3 * (8 * (v + 1))) → Ω =>
    exists_hasCirc_first (fun j => (sums (r j)).share polynomial.hasCirc) fun j => sums (r j)
  refine ⟨.of (Fin (3 * (8 * (v + 1))) → Ω), search, fun r => (circuit r).mono ?_, fun ξ d fits => ?_⟩
  · rw [length, Fintype.card_fin]
    monomial_bound big
  let Succeeds (ω : Ω) : Prop := F.consistent ξ (F.candidate (equations ω) ξ) = 1
  have often : 1 / ((8 * (v + 1) : ℕ) : ℝ) ≤ (unif Ω).pr Succeeds :=
    le_trans (by simp) ((isolates (univ.filter (F.consistent ξ · = 1)) ⟨d, by simpa using fits⟩).trans
      (Law.pr_mono _ fun ω isolated => F.candidate_consistent (by convert isolated)))
  -- The search fails only if all trials do.
  refine (Law.pr_mono _ (E' := fun r => ∀ j, ¬Succeeds (r j)) fun r failed j => ?_).trans ?_
  · induction j using WellFoundedLT.induction with
    | ind j earlier => exact fun succeeds => failed ((first r ξ j succeeds earlier).symm ▸ succeeds)
  · rw [pr_unif_forall fun ω => ¬Succeeds ω, Fintype.card_fin]
    exact (pow_le_pow_left₀ (Law.pr_nonneg ..) (by rw [Law.pr_not]; linarith) _).trans
      (one_sub_one_div_pow_le (n := 8 * (v + 1)) (by omega))

/-- **Lemma 11.5.** If sums of polynomials in the v bits of a description are easy, then so is learning. -/
theorem learnable_of_easy_sums {s : ℕ} (universal : F.IsUniversal s)
    (degree : 48 * (v + 2) * (1 + K * (1 + g)) + (v + 1) + 1 ≤ D) : HasLearner n s (y ^ 13 * (S + 1)) := by
  have few := universal.few.trans pointers
  have g_le := Nat.lt_two_pow_self.le.trans pointers
  obtain ⟨R, search, circuit, finds⟩ := F.exists_search big short factors pointers easy few (by monomial_bound big) degree
  have tables : HasCirc (F.data (q := 48 * (v + 2))) (len (Data (48 * (v + 2)) ν K g) * 2 ^ g) :=
    LocalCirc.hasCirc (.pi fun r => .prodMk (.pi fun i => .pi fun k => .pi fun p =>
      ((universal.cheap i k p).comp_proj (by fun_prop)).localCirc) (IsProj.localCirc (by fun_prop)))
  have evaluate : HasCirc (fun p : V v × V n => F.value p.1 p.2) _ := .sum univ fun i _ => .prod univ fun k _ =>
    .cases (f := fun a (p : V v × V n) => F.entry i k a p.2) (a := fun p => F.pointer i k p.1)
      (IsProj.hasCirc (s := 0) (.pi fun j => .elim _ (.const 0) IsProj.id.fst)) fun a => (universal.cheap i k a).comp_proj IsProj.id.snd
  refine Learns.hasLearner (R := R) (A := fun r p => F.value (search r (F.data p.1)) p.2) ⟨fun r => ?_, fun f small Ξ D => ?_⟩
    (by rw [Fintype.card_fin]; monomial_bound big)
  · refine (evaluate.comp ((((circuit r).comp tables).comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0)))).mono ?_
    simp only [card_univ, len_prod, len_fun, len_F2, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    monomial_bound big
  obtain ⟨d, rfl⟩ := universal.covers f small
  let data (ξ : Fin (48 * (v + 2)) → Ξ) := F.data fun r => (D (ξ r), F.value d (D (ξ r)))
  refine (Law.ex_mono _ fun r => occam F.value (F.value d) D fun ξ => search r (data ξ)).trans ?_
  have found (ξ) : (unif R).pr (fun r => ¬∀ i, F.value (search r (data ξ)) (D (ξ i)) = F.value d (D (ξ i))) ≤ 1 / 8 :=
    (Law.pr_mono _ fun r wrong => by rw [consistent_data, ite_eq_right wrong]; decide).trans
      (finds (data ξ) d ((F.consistent_data ..).trans (ite_eq_left fun _ => rfl)))
  have := Law.ex_le_const (unif _) found
  simp only [Law.pr_eq] at this ⊢
  rw [Law.ex_add, Law.ex_const, Law.ex_comm]
  linarith

end LookupFormula

end CircuitMinimization
