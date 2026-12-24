import OneWayActions.Tables.Basic
import OneWayActions.Background.Bonferroni

/-!
# The oracle takes a vote

This is the oracle of Sections 2.2 and 5.1. It hides *positions* (think of binary vectors) behind random encodings. It will
encode a position, and it will hold a vote. A vote runs a program once for every hash function, shows it the hashes of some
encoded positions, and reports the popular outputs.

As in Section 6.2, the positions and hashes are arbitrary, and one vote may involve encodings of all lengths. There are three
differences from the paper.

* There is no query that adds encodings or acts on them, since a vote can do that (`OneOracle/Operations`).
* The two types of vote are one: a program may vote for a number or for a position.
* Queries are structured objects, and a vote carries any program at all. `OneOracle/Strings` makes an oracle on strings of
  this, through which only the programs that the theorems need can be named.
-/

noncomputable section
namespace OneWayActions
open Cryptography Classical Filter

/-- Positions, and a random hash function for the queries of each size. -/
structure Hashing : Type 1 where
  Position : Type
  /-- The length of the encoding of a position. -/
  length : Position → ℕ
  /-- The positions whose encodings have at most `s` bits. -/
  upTo : ℕ → Finset Position
  mem_upTo : ∀ {z s}, z ∈ upTo s ↔ length z ≤ s
  /-- Most strings are not encodings. -/
  sparse : ∀ z, (2 * (upTo (length z)).card) ^ 5 ≤ 2 ^ length z
  /-- The voters in a query of size `s`. A hash value is written as a position, say a chosen member of its class. -/
  voters : ℕ → Law (Position → Position)
  length_hash : ∀ s, ∀ π ∈ (voters s).support, ∀ z, length (π z) = length z
  /-- Collisions are rare. -/
  separates : ∀ s : ℕ, 0 < s → ∀ z z', z ≠ z' → ((voters s).pr fun π => π z = π z') ≤ 1 / (2 * s ^ 2)

/-- A bit string, read as a number in `[0, 1)`. -/
def fraction : List Bool → ℝ
  | [] => 0
  | b :: τ => (b.toNat + fraction τ) / 2

theorem fraction_mem (τ : List Bool) : fraction τ ∈ Set.Ico 0 1 := by
  induction τ with
  | nil => simp [fraction]
  | cons b τ ih => cases b <;> simp only [fraction, Bool.toNat, cond, Nat.cast_zero, Nat.cast_one] <;>
      constructor <;> linarith [ih.1, ih.2]

/-- What the oracle returns. -/
@[ext] structure Answer where
  /-- The encoding that was asked for, or the random string that set the threshold of the vote. -/
  string : List Bool
  /-- The numbers that won the vote, and the encodings of the positions that did. -/
  elected : Finset (ℕ ⊕ List Bool)

namespace Hashing
variable (H : Hashing)

/-- One can vote for a number (the paper's type S) or for a position (type D). -/
abbrev Candidate : Type := ℕ ⊕ H.Position

/-- For each string, the position that it stands for, if any. -/
abbrev Decoded : Type := List Bool → Option H.Position

/-- A voting query. Its program may be any randomized function of a hash function and of the hashes of the inputs. -/
structure Ballot where
  inputs : Finset (List Bool)
  program : (H.Position → H.Position) → H.Decoded → Law H.Candidate
  /-- The paper's `κ`. The threshold is between `1 / κ` and `2 / κ`. -/
  precision : ℕ
  precision_pos : 0 < precision
  /-- A query can be padded to this size, to get longer hashes. -/
  padding : ℕ

namespace Ballot
variable {H} (w : H.Ballot) (p : H.Decoded) (τ : List Bool)

/-- A vote pays for its precision, its inputs and its padding. The program is free of charge. -/
def size : ℕ := max w.padding (w.precision + ∑ y ∈ w.inputs, (y.length + 1))

/-- The share of the votes that `c` gets, if the inputs stand for the positions `p`. A program that outputs a hash votes
for every position with that hash. -/
def share (c : H.Candidate) : ℝ :=
  (H.voters w.size).ex fun π => (w.program π fun y => (p y).map π).pr (· = c.map id π)

/-- The threshold is raised by a random factor between 1 and 2, so that close votes are rare. -/
def threshold : ℝ := (1 + fraction τ) / w.precision

/-- The candidate `c` is short enough to stand, and passes the threshold. -/
def Elects (c : H.Candidate) : Prop := (∀ z, c = .inr z → H.length z ≤ w.size) ∧ w.threshold τ ≤ w.share p c

theorem precision_le_size : w.precision ≤ w.size := (Nat.le_add_right _ _).trans (le_max_right _ _)

theorem size_pos : 0 < w.size := w.precision_pos.trans_le w.precision_le_size

theorem le_threshold : 1 / w.precision ≤ w.threshold τ :=
  div_le_div_of_nonneg_right (by linarith [(fraction_mem τ).1]) (Nat.cast_nonneg _)

theorem threshold_lt : w.threshold τ < 2 / w.precision :=
  div_lt_div_of_pos_right (by linarith [(fraction_mem τ).2]) (Nat.cast_pos.2 w.precision_pos)

/-- A random voter, with the output of its run. -/
def votes : Law ((H.Position → H.Position) × H.Candidate) :=
  (H.voters w.size).bind fun π => (w.program π fun y => (p y).map π).map (Prod.mk π)

theorem share_eq (c : H.Candidate) : w.share p c = (w.votes p).pr fun v => v.2 = c.map id v.1 := rfl

/-- Two candidates rarely get the same vote. -/
theorem pr_both_le {c c' : H.Candidate} (ne : c ≠ c') :
    ((w.votes p).pr fun v => v.2 = c.map id v.1 ∧ v.2 = c'.map id v.1) ≤ (1 / w.precision) ^ 2 / 2 :=
  calc _ ≤ (H.voters w.size).pr fun π => c.map id π = c'.map id π := by
        rw [votes, Law.pr_bind, (H.voters w.size).pr_eq]
        refine Law.ex_mono _ fun π => ?_
        split_ifs with same
        · exact Law.pr_le_one _ _
        · exact ((Law.pr_map _ _ _).trans (Law.pr_eq_zero _ fun _ h => same (h.1.symm.trans h.2))).le
    _ ≤ 1 / (2 * (w.size : ℝ) ^ 2) := by
        rcases c with a | z <;> rcases c' with a' | z'
        case inr.inr => simpa using H.separates w.size w.size_pos z z' (by simpa using ne)
        all_goals exact (Law.pr_eq_zero _ (by simp_all)).trans_le (by positivity)
    _ ≤ 1 / (2 * (w.precision : ℝ) ^ 2) := by
        have : (0 : ℝ) < w.precision := Nat.cast_pos.2 w.precision_pos
        gcongr
        exact w.precision_le_size
    _ = _ := by ring

/-- So few of them can win. -/
theorem card_le_of_elects (s : Finset H.Candidate) (h : ∀ c ∈ s, w.Elects p τ c) : s.card ≤ 2 * w.precision := by
  have few := card_le_of_rarely_meet (w.votes p) s (fun c v => v.2 = c.map id v.1)
    (one_div_pos.2 (Nat.cast_pos.2 w.precision_pos)) (fun c hc => (w.le_threshold τ).trans (h c hc).2)
    fun _ _ _ _ => w.pr_both_le p
  rw [div_div_eq_mul_div, div_one] at few
  exact_mod_cast few

/-- The winners of the vote. -/
def winners : Finset H.Candidate := (finite_of_card_le (S := {c | w.Elects p τ c}) _ (w.card_le_of_elects p τ)).toFinset

@[simp] theorem mem_winners {c : H.Candidate} : c ∈ w.winners p τ ↔ w.Elects p τ c := Set.Finite.mem_toFinset _

theorem card_winners_le : (w.winners p τ).card ≤ 2 * w.precision :=
  w.card_le_of_elects p τ _ fun _ => (w.mem_winners p τ).1

end Ballot

/-- The oracle encodes a position, or holds a vote. -/
inductive Query
  | encode (z : H.Position)
  | vote (w : H.Ballot)

variable {H}

/-- What a query costs. -/
def Query.size : H.Query → ℕ
  | .encode z => H.length z
  | .vote w => w.size

/-- The oracle's table has one random string for each query: the encoding, or the string that sets the threshold. -/
instance : Entries H.Query where
  width := Query.size
  IsEncoding i := ∃ z, i = .encode z

/-- The position with the encoding `y`. -/
def decode (F : Table H.Query) : H.Decoded := Function.partialInv fun z => F (.encode z)

/-- The positions of the inputs of a vote. -/
def Ballot.positions (w : H.Ballot) (F : Table H.Query) : H.Decoded := fun y => if y ∈ w.inputs then decode F y else none

/-- **The oracle** with the table `F`. Its answer to a vote is the paper's *record*. -/
def oracle (F : Table H.Query) : H.Query → Answer
  | .encode z => ⟨F (.encode z), ∅⟩
  | .vote w => ⟨F (.vote w), (w.winners (w.positions F) (F (.vote w))).image (Sum.map id fun z => F (.encode z))⟩

variable (H)

/-- An algorithm that queries the oracle. -/
abbrev Alg (α : Type) : Type := QueryAlg H.Query Answer α

/-! ## The one property that the hashes must have -/

/-- A rule that names the winners of a vote from the positions of its inputs and its random string. -/
abbrev Rule : Type := H.Ballot → H.Decoded → List Bool → Finset H.Candidate

/-- Given one hash function `π` of size `s` and only the hashes of the inputs, `predict π` names the hashes of the winners
of any vote of size at most `q`, except with probability `ε`. -/
structure Predicts (predict : (H.Position → H.Position) → H.Rule) (s q : ℕ) (ε : ℝ) : Prop where
  few : ∀ π w p τ, (predict π w p τ).card ≤ 2 * w.precision
  right : ∀ w : H.Ballot, w.size ≤ q → ∀ p : H.Decoded, (∀ y z, p y = some z → H.length z ≤ w.size) →
    ((randomString w.size).ex fun τ => (H.voters s).pr fun π =>
      predict π w (fun y => (p y).map π) τ ≠ (w.winners p τ).image (Sum.map id π)) ≤ ε

/-- **The sample predicts the vote:** one hash function for a polynomially larger size is enough to call any vote. -/
def Predictable : Prop := ∀ᶠ q : ℕ in atTop, ∀ s ≥ q ^ 16, ∃ predict, H.Predicts predict s q (1 / q)

variable {H} in
theorem Predicts.mono {predict} {s q q' : ℕ} {ε : ℝ} (h : H.Predicts predict s q' ε) (le : q ≤ q') :
    H.Predicts predict s q ε :=
  ⟨h.few, fun w hw => h.right w (hw.trans le)⟩

end Hashing
end OneWayActions
