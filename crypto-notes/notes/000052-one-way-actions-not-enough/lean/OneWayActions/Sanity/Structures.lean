import OneWayActions.Main

/-!
# The structures have members

The structures over which the statements and the main lemmas quantify are not empty. An action is in `Sanity/Actions`.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Filter

/-- The uniform law on strings is sampled exactly. -/
def uniformSampler : Sampler fun n => unif (Str n) where
  coins p := p.1
  few := PTime.self.fst.polyTime
  run _ r := r
  close _ _ := ⟨fun _ => by simp, Finset.Subset.refl _⟩

/-- A verifier that accepts at once proves membership in the full language. -/
def trivialProofSystem {α : Type} [Coded α] : ProofSystem (Set.univ : Set α) where
  V _ := ⟨0, 0, 0, 0, fun _ => 0, fun _ => true⟩
  P _ _ _ := .pure 0
  simulator := ⟨fun _ => 0, (PTime.const 0).polyTime, fun _ r => (r, [])⟩
  sizes := (PTime.const (0, 0, 0, 0)).polyTime
  complete _ _ := (Law.pr_eq_one _ fun _ => rfl).ge.trans' (by norm_num)
  sound _ out := absurd trivial out
  zeroKnowledge := ⟨fun k => 1 / 2 ^ k, .inv_two_pow, fun _ _ => Close.statDist_le fun _ =>
    (congrArg abs (sub_self _)).trans_le (abs_zero.trans_le (one_div_pos.2 (pow_pos two_pos _)).le)⟩

/-- The hard language has a proof system whose algorithms the oracle computes. -/
theorem exists_proofSystem_of_hard : ∃ (O : Oracle) (R : WitnessRelation) (Z : ProofSystem R.language),
    R.language ≠ Set.univ ∧ ∀ B ∈ Z.boxes, O.Computes B := by
  obtain ⟨O, -, c, pos, -, -, R, yes, no, checks, inSZK, -, -, -, hard⟩ := main
  have := checks.instanceLength.ptime
  have instances : Recognized enc fun n => Str (R.instanceLength n) := by ptime
  obtain ⟨Z, proves⟩ := inSZK.exists_proofSystem (.sigma .nat (instances.pull _ PTime.var))
  refine ⟨O, R, Z, fun all => ?_, proves⟩
  obtain ⟨n, ⟨rare, -⟩, one⟩ := (hard.and (eventually_ge_atTop 1)).exists
  have large : (1 : ℝ) < 2 ^ (c * n) := Real.one_lt_rpow one_lt_two (mul_pos pos (Nat.cast_pos.2 one))
  rw [Law.pr_eq_one _ fun x => all ▸ trivial, le_div_iff₀ (by linarith)] at rare
  linarith

/-- For the oracle of Theorem 1.1, Eve has a plan, and a history that can precede a trial. -/
theorem exists_plan_before : ∃ (P : Vectors.towers.hashing.Plan Unit) (h : _) (F : _), P.Before h F := by
  obtain ⟨q, large⟩ := eventually_atTop.1 Vectors.towers.predictable
  let b := q + 10 ^ 4 + attackCost (3 * 0)
  obtain ⟨predict, predicts⟩ := large (b ^ 2) ((Nat.le_self_pow two_ne_zero b).trans' (by omega)) (b ^ 32)
    (by rw [← pow_mul])
  obtain ⟨P, -⟩ := Hashing.exists_plan (C := Unit) (P := ⟨0, fun _ _ => .ret false, fun _ _ _ => .ret false⟩) (T := 0)
    ⟨le_rfl, fun _ _ => trivial, fun _ _ _ => trivial⟩ (b := b) (by omega) (by omega) (by omega)
    (predicts.mono (Nat.le_self_pow two_ne_zero b))
  obtain ⟨F, proper⟩ := (eventually_proper (I := Vectors.towers.hashing.Query)).exists
  exact ⟨P, _, F, P.before_rehearse proper (earlier := []) (Nat.zero_le _)⟩

end OneWayActions
