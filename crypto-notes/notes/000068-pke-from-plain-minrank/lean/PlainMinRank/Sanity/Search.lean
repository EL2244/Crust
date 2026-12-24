import PlainMinRank.Sanity.Statistics
import PlainMinRank.Attackers.Matrices
import Shared.Cryptography.Monotonic
import Shared.LinearAlgebra.Rank

/-!
# The search hypothesis is no stronger than the decision hypothesis

A proposed secret can be checked by the rank of what is left of the noisy codeword. With fewer than `n²` matrices, a uniform list
rarely has any secret that passes. So whoever finds the secret can also tell an instance from a uniform list.
-/

namespace PlainMinRank.Sanity
open Complexity Cryptography Filter Matrix Shared

/-- The search problem and the decision problem have the same instances. -/
theorem search_has_the_same_instances (m b K r : ℕ) : (searchMinRank m b K r).map Prod.fst = minRank m b K r := by
  unfold searchMinRank minRank
  same_law

/-- Checks a proposed secret. -/
noncomputable def verify {n K : ℕ} (r : ℕ) (p : ((Fin K → Mat n n) × Mat n n) × Str K) : F2 :=
  if (codeword p.1.1 p.2 + p.1.2).rank ≤ r then 1 else 0

variable {n K r : ℕ}

theorem verify_eq_one {A : Fin K → Mat n n} {Y : Mat n n} {s : Str K} :
    verify r ((A, Y), s) = 1 ↔ ∃ (L : Mat n r) (R : Mat r n), codeword A s + Y = L * R := by
  simp only [verify, ite_eq_left_iff, zero_ne_one, imp_false, not_not, rank_le_iff_exists_mul]

theorem polySize_verify {K r : ℕ → ℕ} (hK : PolyBounded K) (hr : PolyBounded r) :
    PolySize fun n => verify (n := n) (K := K n) (r n) := by
  refine .of_advice (fun n => (K n, r n)) ((short_advice hK).pair (short_advice hr)) fun e hn h => ?_
  have : PTime e K := h.fst
  have : PTime e r := h.snd
  unfold verify codeword
  refine ⟨?_, ?_, ?_⟩ <;> ptime

/-- From decision to search, at one size. -/
theorem unpredictable_of_looks_uniform {S s : ℕ} {ε : ℝ} (circuit : HasCirc (verify (n := n) (K := K) r) s)
    (hard : minRank n n K r ≈[s + S, ε] unif _) :
    Unpredictable (searchMinRank n n K r) S (ε + 2 ^ (K + (r * n + n * r)) / 2 ^ (n * n)) := fun find small => by
  have found : ((searchMinRank n n K r).pr fun p => find p.1 = p.2) ≤ (minRank n n K r).pr fun I => verify r (I, find I) = 1 := by
    rw [← search_has_the_same_instances, Law.pr_map]
    refine Law.pr_mono_support _ fun p drawn right => ?_
    simp [searchMinRank] at drawn
    obtain ⟨A, s, L, R, rfl⟩ := drawn
    rw [right]
    exact verify_eq_one.2 ⟨L, R, add_add_cancel_left _ _⟩
  have rare : ((unif _).pr fun I => verify r (I, find I) = 1) ≤ _ :=
    le_trans (Law.pr_mono _ fun (A, Y) passes => by
      obtain ⟨L, R, noise⟩ := verify_eq_one.1 passes
      simp [minRank]
      exact ⟨find (A, Y), L, R, by rw [← noise, add_add_cancel_left]⟩) (instances_are_rare n n K r)
  have advantage := hard (fun I => verify r (I, find I))
    ((circuit.comp ((IsProj.id.hasCirc (s := 0)).prodMk small)).mono (by omega))
  linarith [(le_abs_self _).trans advantage]

/-- **The converse of `SearchSuffices`,** for fewer than `n²` matrices. -/
theorem secret_is_hard_to_find {level : Growth} {x y : ℝ} (hx : 0 < x) (few : x < 2) (pos : 0 < y) (lt : y < 1)
    (hard : Hard .classical level (minRankAt x y)) : SecretIsHardToFind level x y := by
  obtain ⟨s, hs, circuit⟩ := polySize_verify (polyBounded_power x) (polyBounded_power y)
  have sizes : ∀ᶠ n : ℕ in atTop, 3 * power n x ≤ n * n ∧ 6 * (power n y * n) ≤ n * n ∧ 3 * n ≤ n * n := by
    unfold power
    growth
  have rare : level.holds fun n _ ε => 2 ^ (power n x + (power n y * n + n * power n y)) / 2 ^ (n * n) ≤ ε :=
    Level.of_le_inv_two_pow <| sizes.mono fun n sizes => by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, mul_comm n (power n y)]
      exact pow_le_pow_right₀ one_le_two (by omega)
  have mono : Monotonic fun n => Circuits.classical.LooksUniform (minRankAt x y n) := fun _ _ _ _ _ h => Circuits.Indist.mono h
  exact Level.of_reduces (L := level.holds) (Level.and (L := level.holds) hard rare mono (monotonic_le _)) <|
    .linear (mono.and (monotonic_le _)) (by monotonic) (.const 1) hs (.const 2) <| .of_forall fun n S ε _ ⟨hard, rare⟩ =>
      (unpredictable_of_looks_uniform (S := S) (circuit n) (Cryptography.Indist.mono hard (by omega) le_rfl)).mono le_rfl
        (by push_cast; linarith)

end PlainMinRank.Sanity
