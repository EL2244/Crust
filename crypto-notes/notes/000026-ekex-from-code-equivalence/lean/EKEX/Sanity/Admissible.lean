import EKEX.Sanity.Leaky

/-! # What admissibility asks of a program

It plays the batches of the protocol. One that always stops is not admissible, nor is one that always plays the same batch. -/

noncomputable section
namespace EKEX
open Complexity
set_option exponentiation.threshold 300

/-- An admissible program completes a batch with the probabilities of the protocol, up to its stops and its bias. -/
theorem Implementation.Admissible.plays {P : Protocol} {I : Implementation P} (admissible : I.Admissible) (l : Fin 8)
    (E : Batch P.Messages P.runs → Prop) :
    |((law I.play).pr fun s => ∃ B, s.1 l = .completed B ∧ E B) - P.batch.pr E| ≤ 1 / 2 ^ 70 + 1 / 2 ^ 256 := by
  obtain ⟨joint, played, exact, coupled, rare⟩ := admissible.faithful
  have near := abs_le.1 (played fun s => ∃ B, s.1 l = .completed B ∧ E B)
  rw [Law.pr_prod'] at near
  simp only [Law.ex_const, Law.pr_map joint] at near
  have batch : P.batch.pr E = joint.pr fun x => E (x.2 l) := by
    rw [← Law.pr_map joint Prod.snd fun B => E (B l), exact, Law.pr_pi_apply (fun _ : Fin 8 => P.batch) l E]
  have up : (joint.pr fun x => ∃ B, x.1 l = .completed B ∧ E B) ≤ joint.pr fun x => E (x.2 l) :=
    Law.pr_mono_support _ fun x hx ⟨B, e, h⟩ => by rw [coupled x hx l B e]; exact h
  have down : (joint.pr fun x => E (x.2 l)) ≤
      joint.pr fun x => (∃ l sent, x.1 l = .stopped sent) ∨ ∃ B, x.1 l = .completed B ∧ E B :=
    Law.pr_mono_support _ fun x hx h => by
      cases e : x.1 l with
      | stopped sent => exact .inl ⟨l, sent, e⟩
      | completed B => exact .inr ⟨B, rfl, coupled x hx l B e ▸ h⟩
  have down := down.trans (Law.pr_or_le _ _ _)
  have : (0 : ℝ) ≤ 1 / 2 ^ 70 := by positivity
  exact abs_le.2 ⟨by linarith [near.1], by linarith [near.2]⟩

theorem Implementation.not_admissible_of_stops {P : Protocol} (I : Implementation P)
    (stops : ∀ coins, ∃ sent, (I.play coins).1 0 = .stopped sent) : ¬I.Admissible := fun admissible => by
  have := admissible.plays 0 fun _ => True
  rw [pr_law, Law.pr_eq_zero _ fun coins ⟨B, e, _⟩ => (stops coins).elim fun _ h => (by cases h.symm.trans e), Law.pr_true] at this
  norm_num at this

theorem Leaky.fixed_not_admissible (I : Implementation Leaky.protocol) (x : Fin 256 → Bool)
    (fixed : ∀ coins, (I.play coins).1 0 = .completed (Leaky.batchOf x)) : ¬I.Admissible := fun admissible => by
  have near := (abs_le.1 (admissible.plays 0 fun B => B.bob = x)).2
  have always : ((law I.play).pr fun s => ∃ B, s.1 0 = .completed B ∧ B.bob = x) = 1 := by
    rw [pr_law, ← Law.pr_true (unif (Coins × Coins))]
    exact congrArg _ (funext fun coins => eq_true ⟨_, fixed coins, rfl⟩)
  have rarely : (Leaky.protocol.batch.pr fun B => B.bob = x) ≤ 1 / 2 ^ 256 :=
    (pr_law ..).trans_le (pr_string_le fun s s' e e' => e.trans e'.symm)
  rw [always] at near
  norm_num at near rarely
  linarith

end EKEX
