import EvaluationWithoutOT.Sessions.Oracle

/-!
# What the eavesdropper needs from a single session

Eve keeps two lists of words for each session. A word is *noted* if a party may well have used it, and *opened* if this
is likelier still. An `Analysis` says what she then learns of the session, and how the parties would answer their own
requests if they assumed that nobody ever guesses a tag. It must have three properties.

* `Faithful`: these pretended answers are right, unless a tag has been guessed.
* `Separates`: given what Eve has learned, the pretended answers of the two parties are independent.
* `Unguessable`: a guess rarely succeeds.
-/

namespace EvaluationWithoutOT

/-- What is public about a session. -/
structure Status where
  /-- The roles whose secret keys Eve knows. -/
  known : Set Role
  noted : Set Word
  opened : Set Word
  /-- Eve has decided that the two keys belong to different parties. -/
  split : Prop

/-- `st` could be an earlier status than `st'`. -/
structure Status.Before (st st' : Status) : Prop where
  known : st.known ⊆ st'.known
  noted : st.noted ⊆ st'.noted
  opened : st.opened ⊆ st'.opened
  split : st.split → st'.split

structure Analysis (Addr Req Ans Obs : Type) where
  /-- The requests that the parties can afford. -/
  allowed : Set Req
  /-- The word that a request presents. -/
  word : Req → Word
  /-- The word that an answer returns. -/
  obtained : Ans → Word
  /-- The tags of this role at the end of the word are right. -/
  Authentic : Role → Word → (Addr → ℕ) → Prop
  /-- The prefix of a word that a party must have reached to compute those tags. -/
  stem : Word → Word
  /-- `pretend opened has shown r` is the answer to `r` for a party that has the keys of the roles `has`, and shows
  those of `shown`. -/
  pretend : Set Word → Set Role → Set Role → Req → (Addr → ℕ) → Ans
  /-- What Eve learns. -/
  observe : Status → (Addr → ℕ) → Obs

/-- A request that a party has made, with its circumstances and the pretended answer. -/
structure Call (Req Ans : Type) where
  opened : Set Word
  has : Set Role
  shown : Set Role
  req : Req
  ans : Ans

/-- A party's dealings with a session. -/
structure Dealings (Req Ans : Type) where
  has : Set Role
  calls : Set (Call Req Ans)

namespace Analysis
variable {Addr Req Ans Obs : Type} (A : Analysis Addr Req Ans Obs)

/-- The party has presented `w`, perhaps as a prefix. -/
def presented (a : Dealings Req Ans) : Set Word := {w | ∃ c ∈ a.calls, w <+: A.word c.req}

/-- The party has presented or obtained `w`, perhaps as a prefix. -/
def reached (a : Dealings Req Ans) : Set Word := {w | ∃ c ∈ a.calls, w <+: A.word c.req ∨ w <+: A.obtained c.ans}

/-- The calls could have been made before the status was `st`. -/
structure Possible (st : Status) (a : Dealings Req Ans) : Prop where
  known : st.known ⊆ a.has
  calls : ∀ c ∈ a.calls, c.req ∈ A.allowed ∧ c.opened ⊆ st.opened ∧ c.shown ⊆ c.has ∧ c.has ⊆ a.has

/-- The session `x` would have given the party the answers that it got. -/
def Explains (a : Dealings Req Ans) (x : Addr → ℕ) : Prop :=
  ∀ c ∈ a.calls, A.pretend c.opened c.has c.shown c.req x = c.ans

/-- The event `P` depends only on what Eve could have observed so far. -/
def IsPublic (st : Status) (P : (Addr → ℕ) → Prop) : Prop :=
  ∀ x y, P x → (∀ st' : Status, st'.Before st → A.observe st' x = A.observe st' y) → P y

/-- The pretended answer is the true one, unless the request has the right tags of a role whose key the party lacks,
after a stem that is not open. -/
def Faithful (S : Service Addr Req Ans) : Prop :=
  ∀ (opened : Set Word) (has shown : Set Role), shown ⊆ has → ∀ r ∈ A.allowed, ∀ x,
    (∀ w, w <+: A.word r → ∀ j ∉ has, A.Authentic j w x → A.stem w ∈ opened) →
    A.pretend opened has shown r x = S.serve shown r x

/-- Let the session have the law `ν`, and let `P` be all that Eve has seen of it. Suppose that the parties share no key
that she does not know and no word that she has not noted, and that she knows if they both have a private key. Then
their answers are independent given `P`. -/
def Separates (ν : Law (Addr → ℕ)) (st : Status) : Prop :=
  ∀ a b, A.Possible st a → A.Possible st b → a.has ∩ b.has ⊆ st.known → A.presented a ∩ A.presented b ⊆ st.noted →
    (a.has ≠ st.known → b.has ≠ st.known → st.split) →
    ∀ P, A.IsPublic st P → (∀ x y, P x → P y → A.observe st x = A.observe st y) →
      (ν.pr fun x => P x ∧ A.Explains a x ∧ A.Explains b x) * ν.pr P =
        (ν.pr fun x => P x ∧ A.Explains a x) * ν.pr fun x => P x ∧ A.Explains b x

/-- Suppose that at most `n` words have been opened or reached. If the stem of `w` has not been opened, nor reached by
a party with the key of the role `j`, then `w` is authentic for that role with probability at most `1 / n`. -/
def Unguessable (ν : Law (Addr → ℕ)) (n : ℕ) : Prop :=
  ∀ (st : Status) (a : Bool → Dealings Req Ans) (F : Finset Word), (∀ p, A.Possible st (a p)) →
    (∀ w ∈ st.opened, ∀ u, u <+: w → u ∈ st.opened) →
    F.card ≤ n → (∀ w ∈ st.opened, w ∈ F) → (∀ p, ∀ w ∈ A.reached (a p), w ∈ F) →
    ∀ j w, j ∉ st.known → A.stem w ∉ st.opened → (∀ p, j ∈ (a p).has → A.stem w ∉ A.reached (a p)) →
    ∀ P, A.IsPublic st P →
      n * (ν.pr fun x => (P x ∧ ∀ p, A.Explains (a p) x) ∧ A.Authentic j w x) ≤
        ν.pr fun x => P x ∧ ∀ p, A.Explains (a p) x

/-- The analysis is right about the service `S`, and its words have length at most `t`. A session whose two keys are
known may have had some of its cells fixed. -/
structure Sound (S : Service Addr Req Ans) (t : ℕ) : Prop where
  stem_prefix : ∀ w, A.stem w <+: w
  word_short : ∀ r, (A.word r).length ≤ t
  obtained_short : ∀ a, (A.obtained a).length ≤ t
  faithful : A.Faithful S
  separates : ∀ ν st, IndepCells ν → (st.known ≠ Set.univ → ν = S.sessionLaw) → A.Separates ν st

variable {A}

theorem Sound.of_le {S : Service Addr Req Ans} {t t' : ℕ} (h : A.Sound S t) (le : t ≤ t') : A.Sound S t' :=
  { h with word_short := fun r => (h.word_short r).trans le, obtained_short := fun a => (h.obtained_short a).trans le }

theorem Unguessable.of_le {ν : Law (Addr → ℕ)} {n n' : ℕ} (h : A.Unguessable ν n) (le : n' ≤ n) : A.Unguessable ν n' :=
  fun st a F possible closed card opened reached j w hidden unopened unreached P isPublic =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (Law.pr_nonneg ..)).trans
      (h st a F possible closed (card.trans le) opened reached j w hidden unopened unreached P isPublic)

end Analysis
end EvaluationWithoutOT
