import EitherKEM.Combiner.Advantage
import EitherKEM.Combiner.Routines
import EitherKEM.Combiner.Symmetry
import EitherKEM.Programs.Staging
/-!
# The attackers are programs (Step 4 of Theorem 10.4)

Eve's own steps, gates and hash queries are unchanged. For each challenge and each decapsulation query, the attacker
runs the other component once and does a little more work. This completes Theorem 10.4 for any two components.
-/
noncomputable section
namespace EitherKEM.Combiner.Hybrid
open Classical Sum ShannonKEM.KEM
open ShannonKEM (Bits)
open Complexity (IsProj)
variable {P : Params} {Coins PK CT Coins' PK' CT' Aux Hint In Query : Type} {J h d h' τ τ' ν ν' : ℕ} {δ : ℝ}
  [Fintype PK] [Fintype CT] [Fintype PK'] [Fintype CT'] [Finite Hint] [Fintype In] [Finite Query]
  {S : Hybrid P Coins PK CT Coins' PK' CT' Aux} (small : S.IsSmall) (costs : S.other.Costs τ ν)
  (room : τ + 2 ^ 34 ≤ τ' ∧ ν + 1 ≤ ν') (few : J ≤ 2 ^ 20) (short : Fintype.card In ≤ 2 ^ 50)
  (E : QuantumProgram (queries P Query (Unit ⊕ Unit) h d) In Unit)
  (input : In → Input P (PK ⊕ PK') Hint (CT ⊕ CT') J) (query : CT ⊕ CT' → Query) (valid : Unit ⊕ Unit → Unit ⊕ Unit)
  (cheaper : h' ≤ h) (d' : ℕ)
include small costs room few short cheaper

/-- **Step 4.** Each of the two attackers is a program, with its coins built in. -/
theorem exists_program {told : Seed × Seed → Bits Hint} (wired : IsProj told) (ω' strings) :
    ∃ B : QuantumProgram (queries P CT Unit h' d') (Input P PK (Fin 320) CT J) Unit,
      (usage B).Stages (usage E) J τ' ν' ∧
      B.accepts = S.attacker (asEve (rewired E.accepts input query valid) told) ω' strings := by
  let I := queries P CT Unit h' d'
  obtain ⟨Stored, _, start, decaps, stored, starts, decapsulates, run⟩ := circuits_for_run costs ω'
  -- The state consists of the attacker's view, the run of the other component, and the shared keys.
  have state := IsProj.id (α := (View P PK CT J × Bool × View P PK' CT' J × Bits Stored) × (Fin J → Key P))
  have views := IsProj.id (α := View P PK CT J × Bool × View P PK' CT' J × Bits Stored)
  have keys := (circuit_for_keys small strings).comp_proj (views.fst.prodMk views.snd.snd.fst)
  have prepares := (((HashCircuit.wires views).prodMk keys).comp
    (.prodMk (.wires isProj_ofInput) (starts.comp_proj (.const ())))).routine (I := I) (S := Unit) Routine.hash
  -- Eve's input is part of the state.
  obtain ⟨pk, ζ, ct, -⟩ := isProj_view.1 state.fst.fst
  obtain ⟨pk', ζ', ct', -⟩ := isProj_view.1 state.fst.snd.snd.fst
  have shown := isProj_comp ((pk.sumElim pk').sumElim <| (wired.comp (ζ.prodMk ζ')).sumElim <|
    IsProj.pi fun p : Fin J × _ => isProj_at (((ct p.1).sumElim (ct' p.1)).sumElim (isProj_at state.snd p.1)) p.2) input
  -- For a query, decapsulate the second part and then answer.
  have opens := (decapsulates.routine (I := I) Routine.hash).reading
    ((state.fst.snd.snd.snd.comp IsProj.id.fst).prodMk (isProj_comp (ι := CT ⊕ CT') IsProj.id.snd inr))
  have answers := (((opens.share (routine_for_answer small few state.fst.fst state.fst.snd.snd.fst)).reading
    (isProj_comp IsProj.id.snd query)).proj
    (isProj_comp .id (Sum.map valid id)))
  obtain ⟨B, uses, accepts⟩ := exists_staged E cheaper prepares (by simp) state.fst.snd.fst shown answers
  refine ⟨B, ?_, funext fun O => funext fun y => ?_⟩
  · obtain ⟨steps, hashes, queries, quantum⟩ := uses
    obtain ⟨publicKeys, ciphertexts, length⟩ := small.sizes
    have := Nat.mul_le_mul few ciphertexts
    have := Nat.mul_le_mul few length
    have := Nat.mul_le_mul_right (usage E).Nd length
    have := Nat.mul_le_mul_right ((usage E).Nd + J) room.1
    have := Nat.mul_le_mul_right ((usage E).Nd + J) room.2
    simp [len_view] at steps hashes queries
    exact ⟨by grind, by grind, queries, quantum⟩
  · rw [accepts O y (twoOracles (O .hash) _) rfl rfl, attacker, reduction, staged, play, run]
    dsimp only
    cases (start (O .hash)).1 <;> rfl

/-- **Theorem 10.4,** for any two components. -/
theorem reduces [Finite Coins] [Nonempty Coins] [Finite Coins'] [Nonempty Coins'] [Finite Aux]
    {told : Secrets Coins' J → Seed × Seed → Bits Hint} (wired : ∀ ω', IsProj (told ω')) (long : 20 < P.keyLength)
    (rarely : ∀ σ x, (unif P.Hash).pr (¬ S.hard.Agrees · σ x) ≤ δ) :
    ∃ B : QuantumProgram (queries P CT Unit h' d') (Input P PK (Fin 320) CT J) Unit,
      (usage B).Stages (usage E) J τ' ν' ∧ IgnoresChallenges B.accepts ∧
      S.kem.advantage (S.hint told) (rewired E.accepts input query valid) ≤
        2 * S.hardAdvantage B.accepts + (usage E).combinerError P.keyLength J δ := by
  obtain ⟨ω', strings, advantage⟩ := S.exists_attacker told _ (observer_rewired (observer E) input query valid)
    (few.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))) rarely h' d'
  obtain ⟨B, stages, same⟩ :=
    exists_program small costs room few short E input query valid cheaper d' (wired ω') ω' strings
  exact ⟨B, stages, same ▸ ⟨S.attacker_ignoresChallenges _ ω' strings, advantage⟩⟩

end EitherKEM.Combiner.Hybrid
