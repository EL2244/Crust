import EKEX.Ends.Audible
import EKEX.Ends.Separation
import EKEX.Ends.GateCounts

/-! # The solver

For each of the two codes, list nearly all eligible parity checks by amplifying the attempt again and again. Then match the lists. -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset LinearCode Complexity
variable {p : ℕ} [Modulus p] {I J K U : Type} [Coordinates I] [Coordinates J] [Coordinates K] [Coordinates U] {G : GateSet}
  {h P L r s w high faint : ℕ} {T M : ℝ}

/-- A procedure that solves most instances, on any set of coordinates, is a solver in the sense of the assumption. -/
theorem not_PCE_of_solves {A : LongHash → Code p I × Code p I → Law (I → I)} (cost : Quantum G A (0.998 * 2 ^ P))
    (size : Fintype.card I ≤ 2 ^ 14) (large : 200 ≤ P) (small : P ≤ 890)
    (wins : Mostly fun H => 0.5001 ≤ (randomCode p I h).ex fun X => (unif (Equiv.Perm I)).ex fun π =>
      (A H (X, X.restrict π)).pr (Solves (X, X.restrict π))) : ¬PCE G p (Fintype.card I) h P := by
  have budget : (2 : ℝ) ^ 200 ≤ 2 ^ P := pow_le_pow_right₀ one_le_two large
  obtain ⟨N, hN, ⟨e⟩⟩ : ∃ N, Fintype.card I = N ∧ Nonempty (I ≃ Fin N) := ⟨_, rfl, ⟨Fintype.equivFin I⟩⟩
  have short : N ≤ 2 ^ 14 := hN ▸ size
  rw [hN]; clear hN
  refine ((cost.call (s := 2 ^ 100) (before := fun x : Code p (Fin N) × Code p (Fin N) => (x.1.restrict e, x.2.restrict e))
    (after := fun (x : (Code p (Fin N) × Code p (Fin N)) × (I → I)) i => e (x.2 (e.symm i)))
    (by circuit) (by circuit) (by circuit)).mono (by push_cast; linarith only [budget])).not_PCE
    short (by omega) (by omega) (wins.mono fun H wins => wins.trans ?_)
  rw [← randomCode_restrict e, Law.ex_map]
  refine Law.ex_mono _ fun X => ?_
  rw [← ex_unif_equiv e.symm.permCongr]
  refine Law.ex_mono _ fun π => ?_
  have moved (σ : Equiv.Perm (Fin N)) : (X.restrict e).restrict (e.symm.permCongr σ) = (X.restrict σ).restrict e := by
    ext y; simp only [mem_restrict_equiv]; exact iff_of_eq (congrArg (· ∈ X) (funext fun i =>
      congrArg (fun j => y (e.symm (σ.symm j))) (e.apply_symm_apply i)))
  rw [moved, Law.pr_map]
  refine Law.pr_mono _ fun f ⟨inj, solves⟩ => ?_
  obtain ⟨σ, eq⟩ := e.symm.permCongr.surjective (.ofBijective f (Finite.injective_iff_bijective.1 fun i j => inj i j))
  obtain rfl : ⇑(e.symm.permCongr σ) = f := congrArg (⇑) eq
  exact ⟨σ, by funext i; simp, by simpa only [restrict_restrict_symm] using congrArg (restrict · e.symm) ((moved σ).symm.trans solves)⟩

/-- List the checks of both codes, and match the lists. -/
theorem not_PCE_of_lists {A : LongHash → Code p I → Law (Fin L → I → ZMod p)} (cost : Quantum G A (0.492 * 2 ^ P))
    (size : Fintype.card I ≤ 2 ^ 14) (large : 200 ≤ P) (small : P ≤ 890) (few : L ≤ 1000) (matching : (L * (L * 2)).choose s * 2 ^ 122 ≤ 2 ^ P)
    (wins : Mostly fun H => 0.5001 ≤ (randomCode p I h).ex fun X => (unif (Equiv.Perm I)).ex fun π =>
      ((A H X).prod (A H (X.restrict π))).pr fun x => Solves (X, X.restrict π) (matched s ((X, X.restrict π), x.1, x.2))) :
    ¬PCE G p (Fintype.card I) h P := by
  have first := cost.call (s := 2 ^ 100) (before := fun x : Code p I × Code p I => x.1) (after := fun x => x.2)
    (by circuit) (by circuit) (by circuit)
  have second := cost.call (s := (L * (L * 2)).choose s * 2 ^ 100 + 2 ^ 100)
    (before := fun x : (Code p I × Code p I) × (Fin L → I → ZMod p) => x.1.2) ((Circuit.second Circuit.fst).mono (Nat.zero_le _))
    (Circuit.after (circuit_matched size few)
      (fun x : ((Code p I × Code p I) × (Fin L → I → ZMod p)) × (Fin L → I → ZMod p) => (x.1.1, x.1.2, x.2)) (by circuit))
    (le_trans (by circuit) (Nat.le_add_left (2 ^ 100) _))
  refine not_PCE_of_solves ((first.bind second).mono ?_) size large small wins
  have budget : (2 : ℝ) ^ 200 ≤ 2 ^ P := pow_le_pow_right₀ one_le_two large
  have := (Nat.cast_le (α := ℝ)).2 matching
  push_cast at this ⊢; linarith only [this, budget]

namespace Search
variable (S : Search p J K U) (𝓔 : Finset (J ⊕ (K ⊕ U) → ZMod p))

/-- The eligible vectors are those that a shuffle can put in position, each with probability `σ`, and the classical steps are cheap. -/
structure Finds (σ : ℝ) : Prop where
  eligible : ∀ z (π : Equiv.Perm _), S.InPlace (z ∘ π) → z ∈ 𝓔
  share : ∀ z ∈ 𝓔, S.share z = σ
  pos : 0 < σ
  size : Fintype.card (J ⊕ (K ⊕ U)) ≤ 2 ^ 14
  steps : S.d + S.t ≤ 100
  testing : HasCirc S.InPlace (2 ^ 70)
  guessing : Samples (fun _ : Unit => S.marks) (2 ^ 90)

variable {S 𝓔} {σ κ c : ℝ} {ν : Law (K ⊕ U → ZMod p)} {Λ : LongHash → Commitment p (K ⊕ U) → Law (K ⊕ U → ZMod p)}

theorem Finds.quantum_attempt (F : S.Finds 𝓔 σ) (cost : Quantum G Λ T) {k : ℕ} (few : k ≤ 1000) :
    Quantum G (fun H (x : Code p (J ⊕ (K ⊕ U)) × (Fin k → J ⊕ (K ⊕ U) → ZMod p)) =>
      S.attempt (Λ H) x.1 fun z => z ∈ x.1.dual ∧ New x.2 z) (T + 2 ^ 117) := by
  obtain ⟨asks, short⟩ := quantum_ask cost (le_trans (by simp) F.size) F.steps F.guessing
  exact (quantum_shuffled (suggested := candidate) (P := S.InPlace) (quantum_shortened asks F.size short) F.size few short
    (circuit_candidate F.size) F.testing).mono (by linarith only)

open Classical in
/-- The eligible checks that an attempt hits with a chance below `c`. -/
def faintChecks (S : Search p J K U) (𝓔 : Finset (J ⊕ (K ⊕ U) → ZMod p)) (Λ : Commitment p (K ⊕ U) → Law (K ⊕ U → ZMod p)) (c : ℝ)
    (X : Code p (J ⊕ (K ⊕ U))) : Finset (J ⊕ (K ⊕ U) → ZMod p) :=
  𝓔.filter fun z => z ∈ X.dual ∧ Independent (Fintype.card J + Fintype.card K) X ∧ S.chance Λ X z < c

/-- While more than `r` checks are missing, one search finds another. -/
theorem Finds.exists_search (F : S.Finds 𝓔 σ) (fits : S.Fits ν κ) (cost : Quantum G Λ T) (large : 2 ^ 135 ≤ T) (M1 : 2 ^ 30 ≤ M)
    (small : M * T ≤ 2 ^ 889) (c0 : 0 ≤ c) (rare : high * σ ≤ 1 / 2 ^ 84) (enough : 2.58 ^ 2 ≤ M ^ 2 * ((r + 1 - faint) * (σ * c))) {k : ℕ}
    (few : k ≤ 1000) :
    ∃ A : LongHash → Code p (J ⊕ (K ⊕ U)) × (Fin k → J ⊕ (K ⊕ U) → ZMod p) → Law (J ⊕ (K ⊕ U) → ZMod p), Quantum G A (1.002 * (M * T)) ∧
      ∀ H X list, Independent (Fintype.card J + Fintype.card K) X ∧ #(checks 𝓔 X) ≤ high ∧ #(S.faintChecks 𝓔 (Λ H) c X) ≤ faint →
        r < #(missing (checks 𝓔 X) list) → 0.951 ≤ (A H (X, list)).pr (· ∈ missing (checks 𝓔 X) list) := by
  classical
  have a := mul_le_mul_of_nonneg_left large (show 0 ≤ M by linarith only [M1])
  have b := mul_le_mul_of_nonneg_right M1 (show 0 ≤ T by linarith only [large])
  obtain ⟨A, cost, wins⟩ := (F.quantum_attempt cost few).search (M := M) (by linarith only [large]) (by linarith only [M1])
    (le_trans (by linarith only [a, M1]) ((mul_le_mul_of_nonneg_right small zero_le_two).trans_eq (pow_succ 2 889).symm))
  clear small
  obtain ⟨_, _, _⟩ : Fintype.card J ≤ 2 ^ 14 ∧ Fintype.card K ≤ 2 ^ 14 ∧ Fintype.card U ≤ 2 ^ 14 := by
    have := F.size; simp only [Fintype.card_sum] at this; omega
  have short : len (Code p (J ⊕ (K ⊕ U)) × (Fin k → J ⊕ (K ⊕ U) → ZMod p)) + len (J ⊕ (K ⊕ U) → ZMod p) ≤ 2 ^ 60 := by circuit
  replace short := (Nat.cast_le (α := ℝ)).2 short
  refine ⟨_, (cost.call (s := 2 ^ 100) (before := fun x => x)
    (after := fun x : _ × Option (J ⊕ (K ⊕ U) → ZMod p) => x.2.getD 0) (by circuit) (by circuit) (by circuit)).mono
    (by push_cast at short ⊢; linarith only [short, a, b, large]), fun H X list ⟨ind, notMany, loud⟩ left => ?_⟩
  refine le_trans ?_ ((wins H (X, list) 2.58 ?_ (by norm_num) (enough.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M)))).trans
    (Law.pr_mono _ fun o ⟨answer, possible⟩ => ?_))
  · have sine : Real.sin 2.58 ≤ 0.5616 := by
      rw [← Real.sin_pi_sub]; exact (Real.sin_le (by linarith only [Real.pi_gt_three])).trans (by linarith only [Real.pi_lt_d4])
    have := pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith only [Real.pi_gt_three])) sine 2
    rw [le_sub_iff_add_le, div_pow]
    exact le_min (by norm_num) (le_sub_comm.1 ((div_le_div_of_nonneg_right this (by norm_num)).trans (by norm_num)))
  · refine (pr_attempt_le (Z := checks 𝓔 X) fun z π placed wanted => mem_checks.2 ⟨F.eligible z π placed, wanted.1⟩).trans (le_trans ?_ rare)
    rw [sum_congr rfl fun z m => F.share z (mem_checks.1 m).1, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 notMany) F.pos.le
  · have parts (z) (m : z ∈ missing (checks 𝓔 X) list \ S.faintChecks 𝓔 (Λ H) c X) := (mem_missing.1 (mem_sdiff.1 m).1).imp_left mem_checks.1
    refine le_trans ?_ ((sum_le_sum (f := fun _ => σ * c) fun z m => ?_).trans
      (fits.le_pr_attempt ind fun z m => ⟨(parts z m).1.2, (parts z m).1.2, (parts z m).2⟩))
    · rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (sub_le_iff_le_add.2 ?_) (mul_nonneg F.pos.le c0)
      have := le_card_sdiff (S.faintChecks 𝓔 (Λ H) c X) (missing (checks 𝓔 X) list)
      norm_cast; omega
    · rw [F.share z (parts z m).1.1]
      exact mul_le_mul_of_nonneg_left (not_lt.1 fun lt => (mem_sdiff.1 m).2 (by
        simp only [faintChecks, mem_filter]; exact ⟨(parts z m).1.1, (parts z m).1.2, ind, lt⟩)) F.pos.le
  · obtain ⟨z, rfl⟩ := Option.ne_none_iff_exists'.1 answer
    obtain ⟨π, -, possible⟩ := Law.mem_support_bind.1 possible
    obtain ⟨_, -, e⟩ := Law.mem_support_map.1 possible
    obtain ⟨placed, check, new⟩ := outcome_sound e
    exact mem_missing.2 ⟨mem_checks.2 ⟨F.eligible z π placed, check⟩, new⟩

end Search

end EKEX.Ends
