import SecretSBoxes.Requirements

/-!
# Strings from coins that the secret reveals

The secret answers each question with a word. Suppose that we can publish a coin for each candidate answer in such a way
that a holder of the secret reads the coins of all the wrong candidates, while the coin of the true answer stays hidden from
everyone. The hidden bits are the bits of the answers. For a guess at one of them, publish the sum of the coins of the
candidates that contradict the guess. If the guess is right, a holder of the secret can compute that sum. If it is wrong, the
sum includes the hidden coin, and is uniform.

The paper treats the two guesses at a bit differently, and needs random parities for one of them. We do not, because here
exactly one candidate is true.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Cipher
open Complexity Cryptography
variable {Q : Type} {w m : ℕ}

/-- There is a coin for each hidden bit, each guess at it, each of the `m` bits of its string, and each candidate. -/
abbrev Slot (Q : Type) (w m : ℕ) : Type := (Q × Fin w) × F2 × Fin m × Word w

theorem card_slot [Fintype Q] : Fintype.card (Slot Q w m) = m * (Fintype.card (Q × Fin w) * (2 * N w)) := by
  simp only [Fintype.card_prod, ↓card_word, Fintype.card_fin, ZMod.card]
  ac_rfl

/-- The question that a coin belongs to. -/
def Slot.question (h : Slot Q w m) : Q := h.1.1

/-- The candidate that a coin belongs to. -/
def Slot.candidate (h : Slot Q w m) : Word w := h.2.2.2

/-- The hidden bits. -/
def bitsOf (answer : Q → Word w) (q : Q × Fin w) : F2 := answer q.1 q.2

/-- The published strings. -/
def strings (coins : Slot Q w m → F2) (q : Q × Fin w) (guess : F2) : Str m :=
  fun i => ∑ v : Word w with v q.2 ≠ guess, coins (q, guess, i, v)

/-- The coins that a holder of the secret can read, with zeros for the others. -/
def readable (answer : Q → Word w) (coins : Slot Q w m → F2) (h : Slot Q w m) : F2 :=
  if h.candidate = answer h.question then 0 else coins h

/-- The string of a right guess is made of readable coins. -/
theorem strings_readable (answer : Q → Word w) (coins : Slot Q w m → F2) (q : Q × Fin w) :
    strings (readable answer coins) q (bitsOf answer q) = strings coins q (bitsOf answer q) :=
  funext fun _ => Finset.sum_congr rfl fun _ contradicts =>
    ite_eq_right fun same => (Finset.mem_filter.1 contradicts).2 (congrFun same q.2)

/-- Given the readable coins, the strings of the wrong guesses are uniform. -/
theorem strings_are_planted [Finite Q] (answer : Q → Word w) (E : (Slot Q w m → F2) → (Q × Fin w → F2 → Str m) → Prop) :
    ((unif _).ex fun coins => (unif _).pr fun noise =>
      E (readable answer coins) (plant (bitsOf answer) (fun q => strings coins q (bitsOf answer q)) noise)) =
    (unif _).pr fun coins => E (readable answer coins) (strings coins) := by
  -- Adding `δ` to the hidden coins adds it to the strings of the wrong guesses, and changes nothing else.
  let lift (δ : Q × Fin w → Str m) (h : Slot Q w m) : F2 := if h.candidate = answer h.question then δ h.1 h.2.2.1 else 0
  let wrong (coins : Slot Q w m → F2) (q : Q × Fin w) := strings coins q (bitsOf answer q + 1)
  have unseen (coins δ) : readable answer (coins + lift δ) = readable answer coins := funext fun h => by
    by_cases hidden : h.candidate = answer h.question <;> simp [readable, lift, hidden]
  have shifted (coins δ) : strings (coins + lift δ) =
      plant (bitsOf answer) (fun q => strings coins q (bitsOf answer q)) (wrong coins + δ) := by
    funext q guess i
    have added : strings (coins + lift δ) q guess i = strings coins q guess i + if bitsOf answer q ≠ guess then δ q i else 0 :=
      Finset.sum_add_distrib.trans <| congrArg _ <| (Finset.sum_ite_eq' _ (answer q.1) fun _ => δ q i).trans
        (if_congr (by simp [bitsOf]) rfl rfl)
    by_cases right : guess = bitsOf answer q
    · rw [added, ite_eq_right (not_not.2 right.symm), plant, ite_eq_left right, right, add_zero]
    · rw [added, ite_eq_left (Ne.symm right), plant, ite_eq_right right, ← F2.add_one_eq_of_ne right]
      rfl
  calc _ = (unif _).ex fun coins => (unif _).pr fun δ => E (readable answer (coins + lift δ)) (strings (coins + lift δ)) := by
        simp only [unseen, shifted]
        exact Law.ex_congr _ fun coins => (pr_unif_comp (law_add_left (wrong coins)) _).symm
    _ = (unif _).ex fun δ => (unif _).pr fun coins => E (readable answer (coins + lift δ)) (strings (coins + lift δ)) :=
        Law.ex_comm _ _ _
    _ = _ := (Law.ex_congr _ fun δ => pr_unif_comp (law_add_right (lift δ))
        fun coins => E (readable answer coins) (strings coins)).trans (Law.ex_const _ _)

end SecretSBoxes.Cipher
