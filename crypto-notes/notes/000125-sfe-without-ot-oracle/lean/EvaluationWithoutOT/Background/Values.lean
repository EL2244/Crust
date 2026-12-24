import EvaluationWithoutOT.Background.Few

/-! # Functions that take few values -/

namespace EvaluationWithoutOT
open Cryptography (QueryAlg)

variable {Ω Q R α β : Type} {S : Set Ω} {n : ℕ}

/-- On the set `S`, the function `f` takes at most `n` values. -/
abbrev FewValues (f : Ω → α) (S : Set Ω) (n : ℕ) : Prop := Few (f '' S) n

/-- A function takes no more values than one that determines it. -/
theorem FewValues.of_determined {key : Ω → β} {f : Ω → α} (few : FewValues key S n)
    (determined : ∀ ω ∈ S, ∀ ω' ∈ S, key ω = key ω' → f ω = f ω') : FewValues f S n := by
  refine (Few.bind few (n := 1) (f := fun k => {a | ∃ ω ∈ S, key ω = k ∧ f ω = a}) fun k _ => .subsingleton ?_).mono
    (fun a ⟨ω, hω, e⟩ => ⟨key ω, ⟨ω, hω, rfl⟩, ω, hω, rfl, e⟩) (Nat.mul_one n).le
  rintro _ ⟨ω, hω, rfl, rfl⟩ _ ⟨ω', hω', e, rfl⟩
  exact determined ω hω ω' hω' e.symm

/-- If each answer has `b` bits, then the output of an algorithm with `n` queries has `b n` bits. -/
theorem FewValues.run {A : QueryAlg Q R α} {ok : Set Q} {b : ℕ} (h : A.AsksWithin ok n) {O : Ω → Q → R}
    (few : ∀ q ∈ ok, FewValues (O · q) S (2 ^ b)) : FewValues (fun ω => A.run (O ω)) S (2 ^ (b * n)) := by
  induction A generalizing n with
  | ret a => exact (Few.single a).mono (fun _ ⟨_, _, e⟩ => e.symm) Nat.one_le_two_pow
  | ask q k ih =>
    match n, h with
    | n + 1, h =>
      exact (Few.bind (few q h.1) fun r _ => ih r (h.2 r)).mono
        (fun a ⟨ω, hω, e⟩ => ⟨O ω q, ⟨ω, hω, rfl⟩, ω, hω, e⟩) (le_of_eq (by ring))

end EvaluationWithoutOT
