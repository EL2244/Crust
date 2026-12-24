import OneWayHelp.World.Implementation
import OneWayHelp.Inverter.Value

/-!
# The inverter

Section 9.2 of the paper. The large sessions are indexed by `ι`, and the session `σ` has the parameter `κ σ`. Whatever
else a query depends on, such as the small sessions and the bijections on the keys, is part of its tickets.
-/

noncomputable section
namespace OneWayHelp

/-- What a preimage uses of one session: at most one key of each party, with the answer that it gets. -/
abbrev Record (κ : Param) : Type := Option (SecretA κ × AnswerA κ) × Option (AddressB κ × AnswerB κ)

namespace SessionData
variable {κ : Param} (D : SessionData κ)

/-- The records that agree with the session. -/
def records : Set (Record κ) :=
  {c | (∀ a x, c.1 = some (a, x) → x = D.answerA a) ∧ ∀ b y, c.2 = some (b, y) → y = D.answerB b}

/-- The records that an added entry `x` of Alice, at the address `addr`, makes available. Only the list has to match.
The row and Bob's part, which the paper calls the glimpses, may be anything that some session could show. -/
def addedA (addr : AddressA κ) (x : EntryA κ) : Set (Record κ) :=
  {c | (∃ D' : SessionData κ, c ∈ D'.records) ∧ ∃ a y, c.1 = some (a, y) ∧ a.1 = addr ∧ y.2 = D.frame.list a.2.2 x}

/-- The records that an added entry `y` of Bob would make available if there were no forbidden pairs. -/
def addedB (addr : AddressB κ) (y : EntryB κ) : Set (Record κ) :=
  {c | (∀ a x, c.1 = some (a, x) → x = D.answerA a) ∧ c.2 = some (addr, D.frame.answerB addr y)}

/-- The records that use no entry of Alice with the label `k`. -/
def avoiding (k : Label κ) : Set (Record κ) := {c | ∀ a x, c.1 = some (a, x) → (D.entryA a.1).1 ≠ k}

/-- The records that use Alice's key from an action. -/
def newA (act : Action κ) (o : Outcome κ) : Set (Record κ) := D.addedA o.1.1 (act.1, o.1.2)

/-- The records that use Bob's key from an action. It is forbidden to pair this key with an old key of Alice that has
the codeword of the action. -/
def newB (act : Action κ) (o : Outcome κ) : Set (Record κ) := D.addedB o.2.1 (D.frame.newB act o.2.2) ∩ D.avoiding act.1

end SessionData

variable {ι T : Type} {κ : ι → Param}

/-- The data of all the large sessions. -/
abbrev Sessions (κ : ι → Param) : Type := ∀ σ, SessionData (κ σ)

/-- The state before any action. -/
def Sessions.state (D : Sessions κ) : State fun σ => Record (κ σ) := fun σ => (D σ).records

/-- An action adds one key for each party, at the price `2^-κ`. -/
def Sessions.rules (D : Sessions κ) : Rules (fun σ => Record (κ σ)) (fun σ => Action (κ σ)) fun σ => Outcome (κ σ) where
  price σ := 1 / 2 ^ (κ σ).val
  price_pos σ := by positivity
  price_le σ := one_div_le_one_div_of_le two_pos (le_self_pow₀ one_le_two (NeZero.ne _))
  new σ act o := (D σ).newA act o ∪ (D σ).newB act o

variable [Fintype T]

open Classical in
/-- A draw from a hat of total weight `H`, which holds the tickets with the property `P` and is filled up with
blanks. -/
def Tickets.draw {R : ι → Type} (Q : Tickets R T) (P : T → Prop) (H : ℝ) (h : Q.total P ≤ H) : Law (Option T) :=
  Law.ofMass (fun o => o.elim (1 - Q.total P / H) fun t => (if P t then Q.weight t else 0) / H)
    (by
      have hH := (Q.total_nonneg P).trans h
      rintro (_ | t)
      · exact sub_nonneg.2 (div_le_one_of_le₀ h hH)
      · exact div_nonneg (by split_ifs <;> simp [Q.weight_nonneg]) hH)
    (by simp [Fintype.sum_option, ← Finset.sum_div, Tickets.total])

variable [DecidableEq ι] (Q : Tickets (fun σ => Record (κ σ)) T) (D : Sessions κ)

/-- The number of tickets in the hat, blanks included. -/
def hat : ℝ := D.rules.value Q D.state ^ 2

theorem count_le_hat : Q.count D.state ≤ hat Q D := D.rules.count_le_value_sq Q _

/-- **The inverter** (Definition 9.7) draws from the hat. A blank is a refusal. -/
def invert : Law (Option T) := Q.draw (Q.Valid D.state) (hat Q D) (count_le_hat Q D)

open Classical in
theorem mass_invert_some (t : T) :
    (invert Q D).mass (some t) = (if Q.Valid D.state t then Q.weight t else 0) / hat Q D := by
  unfold invert Tickets.draw
  rw [Law.mass_ofMass]; rfl

theorem mass_invert_none : (invert Q D).mass none = 1 - Q.count D.state / hat Q D := by
  unfold invert Tickets.draw
  rw [Law.mass_ofMass]; rfl

end OneWayHelp
