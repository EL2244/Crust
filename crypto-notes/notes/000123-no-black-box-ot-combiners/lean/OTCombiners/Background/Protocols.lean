import OTCombiners.Definitions.Protocols
import Shared.Probability.Basic
/-! # Elementary facts about OT protocols -/
noncomputable section
namespace OTCombiners

instance : Fintype Party := ⟨{.alice, .bob}, fun p => by cases p <;> simp⟩

def Party.other : Party → Party
  | .alice => .bob
  | .bob => .alice

theorem Party.eq_or_eq_other (p q : Party) : q = p ∨ q = p.other := by cases p <;> cases q <;> simp [other]
@[simp] theorem Party.other_other (p : Party) : p.other.other = p := by cases p <;> rfl
@[simp] theorem Party.other_ne (p : Party) : p.other ≠ p := by cases p <;> simp [other]

theorem Party.forall_iff {P : Party → Prop} : (∀ p, P p) ↔ P .alice ∧ P .bob :=
  ⟨fun h => ⟨h _, h _⟩, fun h p => p.casesOn h.1 h.2⟩

theorem Party.exists_iff {P : Party → Prop} : (∃ p, P p) ↔ P .alice ∨ P .bob :=
  ⟨fun ⟨p, h⟩ => by cases p <;> simp [h], fun h => h.elim (⟨_, ·⟩) (⟨_, ·⟩)⟩

instance : Inhabited View := ⟨⟨0, [], [], []⟩⟩

/-- A string, cut or padded to `n` bits. -/
def fit {n : ℕ} (v : Bitstring) : Tape n := fun i => v.getD i false

@[simp] theorem fit_ofFn {n : ℕ} (x : Tape n) : fit (List.ofFn x) = x := by
  funext i
  simp [fit]

variable {s : Shape} {κ : ℕ}

/-- The view has the sizes of one that occurs in an execution with the security parameter `κ`. -/
structure Shape.Allows (s : Shape) (κ : ℕ) (v : View) : Prop where
  parameter : v.κ = κ
  input : v.input.length ≤ 2
  tape : v.tape.length = s.tape κ
  messages : v.messages.length ≤ s.messages κ
  length : ∀ x ∈ v.messages, x.length = s.length κ

@[simp] theorem Inputs.view_κ {n : ℕ} (e : Inputs n) (p : Party) (l : List Bitstring) : (e.view κ p l).κ = κ := by
  cases p <;> rfl

@[simp] theorem Inputs.view_messages {n : ℕ} (e : Inputs n) (p : Party) (l : List Bitstring) :
    (e.view κ p l).messages = l := by
  cases p <;> rfl

namespace OT
variable (P : OT s)

@[simp] theorem length_transcript (e : Inputs (s.tape κ)) (i : ℕ) : (P.transcript κ e i).length = i := by
  induction i <;> simp [transcript, *]

theorem length_of_mem_transcript (e : Inputs (s.tape κ)) (i : ℕ) : ∀ x ∈ P.transcript κ e i, x.length = s.length κ := by
  induction i with
  | zero => simp [transcript]
  | succ i ih =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ih x hx
    · rw [List.mem_singleton.1 hx, List.length_ofFn, Inputs.view_κ]

theorem allows_transcript (e : Inputs (s.tape κ)) (p : Party) {i : ℕ} (hi : i ≤ s.messages κ) :
    s.Allows κ (e.view κ p (P.transcript κ e i)) := by
  cases p <;> exact ⟨rfl, by simp [Inputs.view], by simp [Inputs.view], by simpa using hi,
    P.length_of_mem_transcript e i⟩

theorem allows_view (p : Party) (e : Inputs (s.tape κ)) : s.Allows κ (P.view κ p e) := P.allows_transcript e p le_rfl

/-- The paper's `α + β + e`: the advantage of Alice, the advantage of Bob, and the error. -/
def insecurity (Z : Party → View → Bool) (κ : ℕ) : ℝ :=
  P.advantage .alice (Z .alice) κ + P.advantage .bob (Z .bob) κ + P.error κ

/-- Only the views that the shape allows matter. -/
theorem advantage_error_congr {P P' : OT s}
    (h : ∀ v, s.Allows κ v → P.next v = P'.next v ∧ P.output v = P'.output v) :
    (∀ p Z, P.advantage p Z κ = P'.advantage p Z κ) ∧ P.error κ = P'.error κ := by
  have transcript (e : Inputs (s.tape κ)) (i : ℕ) (hi : i ≤ s.messages κ) :
      P.transcript κ e i = P'.transcript κ e i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [transcript, transcript, ← ih (by omega), (h _ (P.allows_transcript e _ (by omega))).1]
  have view (p : Party) (e : Inputs (s.tape κ)) : P'.view κ p e = P.view κ p e := by
    rw [view, view, transcript e _ le_rfl]
  simp only [advantage, error, view, (h _ (P.allows_view _ _)).2, implies_true, and_self]

theorem insecurity_congr {P P' : OT s} (h : ∀ v, s.Allows κ v → P.next v = P'.next v ∧ P.output v = P'.output v)
    (Z : Party → View → Bool) : P.insecurity Z κ = P'.insecurity Z κ := by
  simp only [insecurity, advantage_error_congr h]

end OT
end OTCombiners
