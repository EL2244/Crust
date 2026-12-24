import WalkingOut.Definitions.Secrets
import Shared.Probability.Basic
import Shared.Probability.Part

/-!
# Drawing the coins of all turns in advance

Forgetful parties draw new coins in every turn. To follow what they do, we imagine that all these coins have been drawn
at the start, so that the whole session is a function of one sequence `ω`.
-/

noncomputable section
namespace WalkingOut
open Cryptography
variable {C M : Type} {m n : ℕ}

/-- The first `i` messages and the two memories, for given coins in each turn. -/
def Forgetful.afterWith (P : Forgetful m C M) : (i : ℕ) → (Fin i → C) → (Fin i → M) × Str m × Str m
  | 0, _ => (Fin.elim0, 0, 0)
  | i + 1, coins =>
    let (sent, alice, bob) := P.afterWith i (Fin.init coins)
    let (message, kept) := P.turn i (sent, if Even i then bob else alice, coins (.last i))
    (Fin.snoc sent message, if Even i then (alice, kept) else (kept, bob))

/-- To identify a session, it is enough to name each message and what its sender holds before sending it, and to check
one turn at a time. -/
theorem Forgetful.afterWith_eq (P : Forgetful m C M) {ω : ℕ → C} {said : ℕ → M} {held : ℕ → Str m}
    (start : held 0 = 0 ∧ held 1 = 0) (turns : ∀ i, P.turn i (fun l => said l, held i, ω i) = (said i, held (i + 2)))
    (i : ℕ) : P.afterWith i (fun l => ω l) =
      (fun l : Fin i => said l, if Even i then (held (i + 1), held i) else (held i, held (i + 1))) := by
  induction i with
  | zero => exact Prod.ext (Subsingleton.elim _ _) (by simp [afterWith, start])
  | succ i ih =>
    have so_far : P.afterWith i (Fin.init fun l : Fin (i + 1) => ω l) = _ := ih
    have messages : Fin.snoc (fun l : Fin i => said l) (said i) = fun l : Fin (i + 1) => said l :=
      Fin.snoc_init_self fun l : Fin (i + 1) => said l
    by_cases even : Even i <;> simp [afterWith, so_far, even, Nat.even_add_one, turns, messages]

variable [Finite C] [Nonempty C]

variable (C) in
/-- Uniform coins for each of the first `n` turns. The rest of the sequence is never looked at. -/
def coinsOfTurns (n : ℕ) : Law (ℕ → C) :=
  law fun (ω : Fin n → C) i => if h : i < n then ω ⟨i, h⟩ else Classical.arbitrary C

/-- The coins of distinct turns are uniform and independent. -/
theorem coinsOfTurns_map {ι : Type} [Finite ι] {turn : ι → ℕ} (distinct : turn.Injective) (early : ∀ i, turn i < n) :
    ((coinsOfTurns C n).map fun ω i => ω (turn i)) = unif (ι → C) := by
  simp only [coinsOfTurns, law_map, early, dite_true]
  exact law_restrict (e := fun i => (⟨turn i, early i⟩ : Fin n)) fun _ _ same => distinct (Fin.mk.inj same)

/-- The coins may as well be drawn in advance. -/
theorem Forgetful.after_eq_map (P : Forgetful m C M) (i : ℕ) :
    P.after i = (coinsOfTurns C i).map fun ω => P.afterWith i fun l => ω l := by
  rw [← Law.map_map _ _ (P.afterWith i), coinsOfTurns_map Fin.val_injective Fin.isLt, unif_fun]
  induction i with
  | zero => exact (Law.map_const _ _).symm
  | succ i ih =>
    rw [after, ih, Law.iid, Law.iid, Law.pi_finSnoc (n := i)]
    simp [afterWith]

end WalkingOut
