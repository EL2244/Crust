import Shared.Cryptography.Ideal.Simulation
import SemiHonest.Background.Views

/-!
# Two conventions of Section 9

The oracle has one bit at each point, and each party computes its output in the last round in which it is the sender. This file
shows how to put a party into that form.
-/

noncomputable section
namespace SemiHonest
open Classical Cryptography

variable {Z V M X O α : Type}

/-! ## Reading the oracle one bit at a time -/

/-- Ask every point of a tuple. -/
def askAll : ∀ {w : ℕ}, (Fin w → Z) → QueryAlg Z V (Fin w → V)
  | 0, _ => .ret ![]
  | _ + 1, z => .ask (z 0) fun v => (askAll (Fin.tail z)).map (Fin.cons v)

@[simp] theorem asked_askAll {w : ℕ} (z : Fin w → Z) (H : Z → V) : (askAll z).asked H = List.ofFn z := by
  induction w <;> simp [askAll, Fin.tail_def, *]

@[simp] theorem run_askAll {w : ℕ} (z : Fin w → Z) (H : Z → V) : (askAll z).run H = H ∘ z := by
  induction w with
  | zero => exact Subsingleton.elim _ _
  | succ w ih => simp [askAll, ih, ← Fin.comp_cons]

/-- The same algorithm, for an oracle whose answers of `w` bits are spread over `w` points. -/
def bitwise {w : ℕ} (A : QueryAlg Z (Word w) α) : QueryAlg (Z × Fin w) Bool α := A.subst fun z => askAll (z, ·)

theorem bitwise_spec {w : ℕ} (A : QueryAlg Z (Word w) α) (H : Z × Fin w → Bool) :
    (bitwise A).run H = A.run H.curry ∧ ∀ z, z ∈ (bitwise A).asked H ↔ z.1 ∈ A.asked H.curry := by
  simp [bitwise, Function.comp_def, Function.curry.eq_unfold]

namespace Party
variable (p : Party Z V M X O) (turn : ℕ) (x : X) (r : p.Tape) (t : List M) (H : Z → V)

/-! ## Computing the output in the party's last round -/

variable [Nonempty M] (R : ℕ)

/-- The party's turn after the messages `t`, in a protocol with `R` messages. The sender of the last message goes straight on
to compute its output. The other party does so in one more round, whose message means nothing. -/
def round : QueryAlg Z V M :=
  if t.length < R then
    (p.say x r t).bind fun m => if t.length + 1 = R then (p.output x r (t ++ [m])).map fun _ => m else .ret m
  else if t.length = R then (p.output x r t).map fun _ => Classical.arbitrary M
  else .ret (Classical.arbitrary M)

theorem run_round (lt : t.length < R) : (p.round x r t R).run H = (p.say x r t).run H := by
  simp only [round, ite_eq_left lt, QueryAlg.run_bind]
  split_ifs <;> simp

theorem mem_asked_round {z : Z} : z ∈ (p.round x r t R).asked H ↔
    t.length < R ∧ z ∈ (p.say x r t).asked H ∨
    t.length + 1 = R ∧ z ∈ (p.output x r (t ++ [(p.say x r t).run H])).asked H ∨
    t.length = R ∧ z ∈ (p.output x r t).asked H := by
  unfold round
  split_ifs <;> simp <;> grind

/-- The transcript from which the party computes its output. If it sends the last message, it uses its own copy. -/
def heard : List M :=
  if (R - 1) % 2 = turn then t.take (R - 1) ++ [(p.say x r (t.take (R - 1))).run H] else t.take R

variable {R t turn}

omit [Nonempty M] in
theorem length_heard (pos : 0 < R) (long : R < t.length) : (p.heard turn x r t H R).length = R := by
  unfold heard; split_ifs <;> simp <;> omega

/-- In all its rounds together, the party asks the same queries as before. -/
theorem exists_round_iff (pos : 0 < R) (long : R < t.length) (bit : turn < 2) {z : Z} :
    (∃ n < t.length, n % 2 = turn ∧ z ∈ (p.round x r (t.take n) R).asked H) ↔
      z ∈ p.asked turn x r (p.heard turn x r t H R) H := by
  have early {n : ℕ} (lt : n < R) : (p.heard turn x r t H R).take n = t.take n := by
    unfold heard
    split_ifs
    · rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_eq_left (by omega)]
    · rw [List.take_take, Nat.min_eq_left lt.le]
  rw [mem_asked, p.length_heard x r H pos long]
  simp only [mem_asked_round, List.length_take]
  constructor
  · rintro ⟨n, lt, own, ⟨e, hz⟩ | ⟨e, hz⟩ | ⟨e, hz⟩⟩
    · exact .inl ⟨n, by omega, own, by rwa [early (by omega)]⟩
    · obtain rfl : n = R - 1 := by omega
      exact .inr (by rwa [heard, ite_eq_left own])
    · obtain rfl : n = R := by omega
      exact .inr (by rwa [heard, ite_eq_right (by omega)])
  · rintro (⟨n, lt, own, hz⟩ | hz)
    · exact ⟨n, by omega, own, .inl ⟨by omega, early lt ▸ hz⟩⟩
    · unfold heard at hz
      split_ifs at hz with own
      · exact ⟨R - 1, by omega, own, .inr (.inl ⟨by omega, hz⟩)⟩
      · exact ⟨R, long, by omega, .inr (.inr ⟨by omega, hz⟩)⟩

end Party
end SemiHonest
