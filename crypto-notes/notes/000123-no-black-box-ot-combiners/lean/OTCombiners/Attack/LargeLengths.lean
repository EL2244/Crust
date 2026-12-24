import OTCombiners.Attack.Replay
import OTCombiners.Conversation
/-!
# The attack when all lengths are large (Section 6.5)

The augmented execution is a conversation, so its history gives good guesses (`Conversation.not_ot`). It is almost
always successful. Then it has the output of the real execution (`Setup.output_eq`), and each party can compute its
history (`Setup.computes_history`). So the same guesses work in the real execution.

1. `Cells`: independent values stand in for the injections (Lemma 6.2).
2. `Announcements`: the preimage rule and the output rule, and how a party answers its own queries.
3. `Faithful`: these answers are right, so the announcements are not too late (Lemmas 6.8 and 6.9).
4. `Replay`: each party can compute the history, so they are not too early (Lemma 6.10).
-/
noncomputable section
namespace OTCombiners

/-- The replay makes polynomially many queries. -/
theorem replay_queries_le {u T : ℕ} (hu : 3 ≤ u) (hT : T ≤ u ^ 7) : T * (u + (T + u * u) ^ 2) ≤ u ^ 24 := by
  have power {a b : ℕ} (h : a ≤ b) : u ^ a ≤ u ^ b := Nat.pow_le_pow_right (by omega) h
  calc T * (u + (T + u * u) ^ 2) = T * (u ^ 1 + (T + u ^ 2) ^ 2) := by ring
    _ ≤ u ^ 7 * (u ^ 14 + (u ^ 7 + u ^ 7) ^ 2) :=
      Nat.mul_le_mul hT
        (Nat.add_le_add (power (by omega)) (Nat.pow_le_pow_left (Nat.add_le_add hT (power (by omega))) 2))
    _ = 5 * u ^ 21 := by ring
    _ ≤ u ^ 3 * u ^ 21 := Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.pow_le_pow_left hu 3))
    _ = u ^ 24 := by ring

/-- Theorem 6.1 for finitely many ideal OTs, all of large length. -/
theorem attack_of_large {ι K : Type} [Finite ι] [Finite K] {len : ι → ℕ} (owner : ι → Party) {s : Shape} {κ t : ℕ}
    (pos : 0 < t) (large : ∀ i, (3 * t) ^ 9 ≤ 2 ^ len i) {P : World len × (K → Bool) → OT s} (few : FewQueries P κ t) :
    ∃ Z : World len × (K → Bool) → Party → View → Bool,
      (∀ p v, Computes (withHash (owner · = p)) (fun w => Z w p v) ((3 * t) ^ 24)) ∧
      1 / 2 - 300 / (t : ℝ) ≤ (unif (World len × (K → Bool))).ex fun w => (P w).insecurity (Z w) κ := by
  let S : Setup len K s := ⟨owner, P, κ, t, pos, few⟩
  -- The history of the augmented execution gives good guesses.
  obtain ⟨T, short, guessChoice, guessBit, rare, guessed⟩ := Conversation.not_ot S.admissible
    (stable_allOrdinary (pow_pos (Nat.cast_pos.2 S.admissible.pos) 9) fun i => by exact_mod_cast large i)
    Prod.fst Prod.fst (·.headD false)
  -- Each party computes the history, and then guesses.
  choose replay cheap right using fun p v => S.computes_history T p v le_rfl
  let guess : Party → View → _ → Bool
    | .alice, _, σ => guessChoice σ
    | .bob, v, σ => guessBit σ (!v.input.headD false)
  let Z (w : World len × (K → Bool)) (p : Party) (v : View) := guess p v ((replay p v).run (withHash (owner · = p) w)).1
  refine ⟨Z, fun p v => ?_, ?_⟩
  · exact (Computes.map ⟨_, cheap p v, fun _ => rfl⟩ fun k => guess p v k.1).mono
      (replay_queries_le (u := 3 * t) (by omega) short)
  -- An event of the augmented execution carries over to the real one, unless the run fails.
  have transfer {E} {F : World len × (K → Bool) → Inputs (s.tape κ) → Prop}
      (imp : ∀ w e ω, S.Successful T w e ω → E (e, ω) → F w e) : S.conversation.runs.pr E ≤
        ((unif _).ex fun w => (unif _).pr (F w)) +
          S.conversation.runs.pr (¬ S.conversation.Successful AllOrdinary T ·) := by
    have runs (E) : S.conversation.runs.pr E = (unif ((Functions len × (K → Bool)) × World len)).ex fun f =>
        (unif (Inputs (s.tape κ))).pr fun e => E (e, idealValues f.1) := by
      rw [← unif_prod_unif (Ξ := (Bool → Bool) × _), ex_unif_pair]
      simp only [Law.ex_const]
      exact Law.pr_prod' _ _ E
    rw [runs, runs, ← ex_unif_comp law_couple, ← Law.ex_add]
    exact Law.ex_mono _ fun f => Law.pr_le_add _ fun e holds =>
      or_not_of_imp fun successful => imp _ _ _ (Setup.successful_of_allOrdinary successful f.2) holds
  have history {w e ω} (h : S.Successful T w e ω) (p) :
      Z w p ((P w).view κ p e) = guess p ((P w).view κ p e) (S.conversation.state T (e, ω)).history :=
    congrArg (guess p _ ·.1) (right p _ ⟨w, e, ω, h, rfl⟩)
  have total := guessed.trans <| add_le_add (add_le_add
    (transfer (F := fun w e => Z w .alice ((P w).view κ .alice e) = e.hiddenFrom .alice)
      fun _ _ _ h => (history h .alice).trans)
    (transfer (F := fun w e => Z w .bob ((P w).view κ .bob e) = e.hiddenFrom .bob)
      fun _ _ _ h => (history h .bob).trans))
    (transfer (F := fun w e => (P w).output ((P w).view κ .bob e) ≠ e.bit e.choice)
      fun _ _ _ h wrong => by rwa [Setup.output_eq h] at wrong)
  have loss : 500 / (S.conversation.t : ℝ) + 3 * (100 / (S.conversation.t : ℝ)) ≤ 300 / t := by
    have pos : (0 : ℝ) < t := Nat.cast_pos.2 pos
    rw [show (S.conversation.t : ℝ) = 3 * t from Nat.cast_mul 3 t]
    field_simp
    norm_num
  simp only [OT.insecurity, OT.advantage, OT.error, Law.ex_add, Law.ex_sub, Law.ex_const]
  linarith

end OTCombiners
