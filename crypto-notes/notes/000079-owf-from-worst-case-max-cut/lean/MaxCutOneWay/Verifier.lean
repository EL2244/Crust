import MaxCutOneWay.Background.Spelling
import MaxCutOneWay.Statements
import MaxCutOneWay.Verifier.Prime
import MaxCutOneWay.Verifier.Rounding
import MerklePuzzles.Models.BothModels

/-!
# Proving that there is no large cut (Section 2)

That all cuts weigh less than `t` amounts to polynomially many claims that no cut has a given weight. For each of these,
the verifier counts the candidates modulo a prime, and the prover lists the false positives. This is the proof around
which the reduction is designed.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles MerklePuzzles.Cuts Exponential

namespace Verifier

/-- The bits that are written for an integer `z` with `|z| ≤ B`, which are those of `z + B`. -/
def targetDigits {B : ℕ} (h : ℕ) (z : Spelled (Bounded B)) : Numeral h 1 :=
  fun l => ⟨(bitAt (wires z.val) l).toNat, Bool.toNat_lt _⟩

theorem value_targetDigits {B h : ℕ} (le : Written.length (Bounded B) ≤ h) (z : Bounded B) :
    (value (targetDigits h ⟨z⟩) : ℤ) = z.val + B := by
  have range := abs_le.1 z.2
  simp only [value, targetDigits, bitAt_bounded, ← Nat.testBit_eq_decide_div_mod_eq, Nat.toNat_testBit]
  rw [sum_digits, Nat.mod_eq_of_lt ((toNat_add_le z).trans_lt (Nat.size_le.1 le))]
  omega

variable [Model] {a : ℝ}

/-- That all cuts weigh less than the target is proved by one question for each place and each small excess. -/
theorem provable_all_less (lt : (3 + ω) / 6 < a) (h h' : ℕ → ℕ) [Param h] [Small h] [Param h'] [Small h']
    (pos : ∀ N, 0 < h N) (longer : ∀ N, h N ≤ h' N) :
    Provable a fun N (p : Question N (h N) 1 (h' N) 1) => ∀ x, total (values p.1) x < value p.2 := by
  refine (provable_no_solution h (fun _ => 1) h' (fun N => 1 + (N * N + 2)) lt).of_questions
    (Y := fun N => Question N (h N) 1 (h' N) 1) (J := fun N => Fin (h N) × Fin (N * N + 2)) .infer
    (fun N p j => (rounded j.1.val p.1, nearTarget p.2 j.1.val j.2)) (by unfold nearTarget; locality) fun N ⟨f, t⟩ => ?_
  rw [(cutOf_surjective N).forall]
  simp only [← not_le, le_total_iff (pos N) (longer N)]
  exact ⟨fun none v ⟨i, e, hit⟩ => none (i, e) v hit, fun none j v hit => none v ⟨j.1, j.2, hit⟩⟩

/-- The same for a graph and a target as the statement writes them. Their bits stand for numbers that are shifted so as
to be nonnegative, and the shift is the same for the target as for the weight of a cut. -/
theorem provable_no_large_cut (lt : (3 + ω) / 6 < a) (c : ℕ) :
    Provable a fun N (p : Spelled ((Fin N → Fin N → Long c N) × Bounded (N * N * 2 ^ N ^ c))) =>
      ∀ x, cutWeight c N p.val.1 x < p.val.2.val := by
  obtain ⟨briefGraph, -, terms, reading, shifted⟩ := isCSP_cutWeight c
  have brief := brief_bounded (fun N => N * N) fun N => N ^ c
  have parts := briefGraph.local_parts brief
  have := brief.param
  have : Small fun N => Written.length (Bounded (N * N * 2 ^ N ^ c)) := ⟨brief.grows⟩
  obtain ⟨h', _, _, longer, enough⟩ : ∃ h', Param h' ∧ Small h' ∧ (∀ N, N ^ c + 2 ≤ h' N) ∧
      ∀ N, Written.length (Bounded (N * N * 2 ^ N ^ c)) ≤ h' N :=
    ⟨fun N => N ^ c + 2 + Written.length (Bounded (N * N * 2 ^ N ^ c)), inferInstance, inferInstance,
      fun _ => Nat.le_add_right .., fun _ => Nat.le_add_left ..⟩
  have target : Local fun N (t : Spelled (Bounded (N * N * 2 ^ N ^ c))) => targetDigits (h' N) t := by
    have := Local.spelling (X := fun N => Bounded (N * N * 2 ^ N ^ c))
    unfold targetDigits
    locality
  refine (provable_all_less lt (fun N => N ^ c + 2) h' (fun _ => Nat.succ_pos _) longer).of_question
    (briefGraph.prod brief).spelled _ ((reading.comp parts.fst).pair (target.comp parts.snd))
    fun N p => forall_congr' fun x => ?_
  rw [← Nat.cast_lt (α := ℤ), shifted, value_targetDigits (enough N), add_lt_add_iff_right]

/-- The length of a proof can be computed, and it is `2 ^ (ρ N)` up to a factor of two. -/
theorem proof_length {ρ : ℚ} (pos : (0 : ℝ) < ρ) :
    KnownLength (fun N : ℕ => 2 ^ ⌊ρ * N⌋₊) ρ ∧ ∀ N : ℕ, (scale N : ℝ) ^ (ρ : ℝ) ≤ (2 * 2 ^ ⌊ρ * N⌋₊ : ℕ) := by
  have nonneg : 0 ≤ ρ := by exact_mod_cast pos.le
  have near := two_pow_floor_near nonneg
  simp only [← scale_rpow] at near
  have grows : Grows (fun N : ℕ => 2 ^ ⌊ρ * N⌋₊) ρ :=
    (grows_of_le_rpow Grows.scale pos (.of_forall fun N => (near N).1)).mono (mul_one _).le
  have := param_floor_mul nonneg fun N => N
  have computed := Param.pow (m := fun _ => 2) (k := fun N : ℕ => ⌊ρ * N⌋₊) grows.poly
  exact ⟨⟨computed.runs, grows⟩, fun N => by rw [Nat.cast_mul, Nat.cast_ofNat]; exact (near N).2⟩

end Verifier

open Verifier in
/-- The verifier is built in the intersection of the two models, so it is both a circuit and a program. -/
theorem noLargeCutProvableIn {γ : ℝ} (slower : (3 + ω) / 6 < γ) : NoLargeCutProvableIn γ := by
  let _ := circuitsAndPrograms
  obtain ⟨ρ, more, less⟩ := exists_rat_btwn slower
  obtain ⟨a, enough, shorter⟩ := exists_between more
  have pos : (0 : ℝ) < ρ := by linarith [show 2 ≤ ω from Shared.two_le_matMulExponent ..]
  obtain ⟨length, long⟩ := proof_length pos
  refine ⟨ρ, less, fun c => ?_⟩
  have brief := (isCSP_cutWeight c).brief.prod (brief_bounded (fun N => N * N) fun N => N ^ c)
  obtain ⟨verifier, input, realized, correct⟩ := (provable_no_large_cut enough c).on_bits brief length shorter long
  have explicit := realized.explicit input (.written pos.le) less
  simp only [scale_rpow] at explicit
  exact ⟨verifier, explicit, correct.mono fun N correct w t => correct (w, t)⟩

/-- **Section 2.** -/
theorem no_large_cut_is_provable : NoLargeCutIsProvable :=
  ⟨fun _ => noLargeCutProvableIn, fun published => noLargeCutProvableIn (by linarith)⟩

end MaxCutOneWay
