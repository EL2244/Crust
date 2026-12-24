import Shared.Complexity.Math.F2
import Shared.Probability.Basic
import Shared.Probability.Concentration.Hoeffding

/-! # What the parties do on a staircase, as a game of bits

Both of the paper's protocols repeat an *attempt*, in which the parties go down a few copies of the staircase side by side.
Alice plans a secret for the top and for each round of each copy. Bob plans a move for each round: a real or an empty
request, or a relay. The attempt ends with one bit for each party, and Alice may discard it. Bob then encrypts his key with
his bits from the attempts that were kept, and Alice takes a majority vote.

No codes appear in this file. We let Eve see the kind of every request and the secret in every reply to a real one. Only the
secrets at the top are hidden from her. -/

noncomputable section
namespace AnyHardCode
open Complexity Finset

variable {m : ℕ} {ι A B : Type}

/-- A move of Bob is `ask` or `relay`. -/
abbrev Move (ι : Type) : Type := F2 ⊕ F2 × ι

/-- Bob sends the request of kind `u`, which is real for `u = 1` and empty for `u = 0`. -/
@[match_pattern] abbrev Move.ask (u : F2) : Move ι := .inl u

/-- Bob adds `u` to the secret that he holds in the copy `i`, and relays it. -/
@[match_pattern] abbrev Move.relay (u : F2) (i : ι) : Move ι := .inr (u, i)

/-- The kind of the request, given the secrets that Bob holds. -/
def Move.kind (held : ι → F2) : Move ι → F2
  | .ask u => u
  | .relay u i => u + held i

@[simp] theorem Move.kind_ask (held : ι → F2) (u : F2) : kind held (ask u) = u := rfl

@[simp] theorem Move.kind_relay (held : ι → F2) (u : F2) (i : ι) : kind held (relay u i) = u + held i := rfl

/-- An attempt on staircases with `m` rounds, one for each `i : ι`. The private plans have the types `A` and `B`. -/
structure Attempt (m : ℕ) (ι A B : Type) : Type where
  planA : Law A
  planB : Law B
  /-- Secret `0` is written at the top, and secret `j + 1` is used in round `j`. -/
  secret : A → ℕ → ι → F2
  /-- Move `j` is made in round `j`. At the bottom Bob can read what he holds, so move `m` tells him its kind. -/
  move : B → ℕ → ι → Move ι
  /-- Bob relays only the answer to a real request. -/
  legal : ∀ b, ∀ j < m, ∀ i u i', move b (j + 1) i = .relay u i' → move b j i' = .ask 1
  /-- What Bob announces, given what he has read. -/
  announce : (ι → F2) → ι → F2
  /-- Whether Alice keeps the attempt, given the announcement. -/
  keeps : A → (ι → F2) → Bool
  bitA : A → F2
  /-- Bob's bit, given what he has read. -/
  bitB : B → (ι → F2) → F2

namespace Attempt
variable (T : Attempt m ι A B)

/-- The plans of both parties. -/
def plans : Law (A × B) := T.planA.prod T.planB

/-- The kinds of the requests in round `j`. -/
def kinds (w : A × B) (j : ℕ) (i : ι) : F2 := (T.move w.2 j i).kind (T.secret w.1 j)

/-- Whether the attempt is kept. -/
def kept (w : A × B) : Bool := T.keeps w.1 (T.announce (T.kinds w m))

/-- All that Eve could learn of an attempt below the top. -/
@[ext] structure View (m : ℕ) (ι : Type) : Type where
  kind : Fin m → ι → F2
  /-- The secret in the reply to a real request, and `0` for an empty one. -/
  secret : Fin m → ι → F2
  announced : ι → F2
  kept : Bool

/-- The view, given both plans. -/
def view (w : A × B) : View m ι where
  kind j i := T.kinds w j i
  secret j i := T.kinds w j i * T.secret w.1 (j + 1) i
  announced := T.announce (T.kinds w m)
  kept := T.kept w

/-- The key encrypted with Bob's bit, if the attempt is kept. -/
def encrypt (key : F2) (w : A × B) : Option F2 := if T.kept w then some (key + T.bitB w.2 (T.kinds w m)) else none

/-- The attempt counts `1` if it is kept and Bob's bit is `u`, `-1` if it is kept and his bit is not, and otherwise `0`. -/
def score (u : F2) (w : A × B) : ℝ := if T.kept w then if T.bitB w.2 (T.kinds w m) = u then 1 else -1 else 0

/-- Alice's lead in guessing Bob's bit. -/
def correlation : ℝ := T.plans.ex fun w => T.score (T.bitA w.1) w

/-- Given any view of a kept attempt, Bob's bit is as likely to be `0` as `1`. -/
def Hides : Prop := ∀ f : View m ι → ℝ, (T.plans.ex fun w => T.score 1 w * f (T.view w)) = 0

/-- Alice's key: the majority of the decryptions. -/
def decrypt {K : ℕ} (a : Fin K → A) (c : Fin K → Option F2) : F2 :=
  if #{k | c k = some (T.bitA (a k))} < #{k | c k = some (1 + T.bitA (a k))} then 1 else 0

variable {T} in
/-- Bob's bit is a one-time pad. -/
theorem Hides.encrypt_eq (h : T.Hides) :
    (T.plans.map fun w => (T.view w, T.encrypt 1 w)) = T.plans.map fun w => (T.view w, T.encrypt 0 w) := by
  refine Law.ext' fun φ => sub_eq_zero.1 ?_
  rw [Law.ex_map, Law.ex_map, ← Law.ex_sub, ← h fun v => φ (v, some 0) - φ (v, some 1)]
  refine Law.ex_congr _ fun w => ?_
  by_cases kept : T.kept w <;> rcases F2.eq_zero_or_one (T.bitB w.2 (T.kinds w m)) with bit | bit <;>
    simp [encrypt, score, kept, bit, CharTwo.add_self_eq_zero]

/-- Alice finds the key if the scores of her bits have a positive sum. -/
theorem decrypt_encrypt {K : ℕ} (key : F2) (w : Fin K → A × B) (h : 0 < ∑ k, T.score (T.bitA (w k).1) (w k)) :
    T.decrypt (fun k => (w k).1) (fun k => T.encrypt key (w k)) = key := by
  let votes (u : F2) := #{k | T.encrypt key (w k) = some (u + T.bitA (w k).1)}
  have count : ∑ k, T.score (T.bitA (w k).1) (w k) = votes key - votes (key + 1) := by
    simp only [votes, card_filter, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have flip : ∀ key a b : F2, key + b = key + 1 + a ↔ b ≠ a := by decide
    unfold score encrypt
    split_ifs <;> simp_all
  rw [count, sub_pos, Nat.cast_lt] at h
  rcases F2.eq_zero_or_one key with rfl | rfl
  · exact ite_eq_right (by simpa [votes] using h.le)
  · exact ite_eq_left (by simpa [votes, CharTwo.add_self_eq_zero] using h)

/-- The majority vote over `K` attempts rarely errs. -/
theorem pr_decrypt_ne (h : 0 ≤ T.correlation) (K : ℕ) (key : F2) :
    ((T.plans.iid (Fin K)).pr fun w => T.decrypt (fun k => (w k).1) (fun k => T.encrypt key (w k)) ≠ key) ≤
      Real.exp (-(K * T.correlation ^ 2 / 2)) := by
  have tail := Law.hoeffding_mean_lower (Fin K) T.plans (fun w => T.score (T.bitA w.1) w) (l := -1) (u := 1)
    (fun w => by unfold score; split_ifs <;> norm_num) h
  refine le_trans (Law.pr_mono _ fun w wrong => ?_) (tail.trans_eq (by rw [Fintype.card_fin]; congr 2; ring))
  rw [correlation, sub_self]
  exact div_nonpos_of_nonpos_of_nonneg (not_lt.1 fun lead => wrong (T.decrypt_encrypt key w lead)) (Nat.cast_nonneg _)

end Attempt
end AnyHardCode
