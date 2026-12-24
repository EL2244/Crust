import EvaluationWithoutOT.Definitions.Model
import Shared.Complexity.PolyTime.Tactic
import Shared.Complexity.Classes.Oracle
import Shared.LinearAlgebra.Growth

/-!
# The oracle machines that we need

Our oracle does all the computing, so the machines that we build are very simple. The main one reads a value from the
oracle, bit by bit. This file also has the bounds on the lengths of codes.
-/

noncomputable section
namespace EvaluationWithoutOT
open Complexity Shared

variable {α β γ : Type} [Coded α] [Coded β] [Coded γ] {n : ℕ}

/-! ## Lengths of codes -/

theorem codeLength_mk (a : α) (b : β) : codeLength (a, b) = codeLength a + codeLength b + 1 := by
  simp only [codeLength_eq]; rfl

theorem codeLength_unary (n : ℕ) : codeLength n = 2 * n + 1 := by rw [codeLength_eq, size_enc_nat]

theorem codeLength_bit (b : Bool) : codeLength b ≤ 3 := by cases b <;> decide

theorem codeLength_of_members {l : List α} {k : ℕ} (h : ∀ a ∈ l, codeLength a ≤ k) (len : l.length ≤ n) :
    codeLength l ≤ n * (k + 1) + 1 := by
  simp only [codeLength_eq] at h ⊢
  exact (size_enc_list_le h).trans (by gcongr)

theorem codeLength_bitString {l : BitString} (len : l.length ≤ n) : codeLength l ≤ 4 * n + 1 :=
  (codeLength_of_members (fun b _ => codeLength_bit b) len).trans (by omega)

theorem length_lt_codeLength (l : BitString) : l.length < codeLength l := codeLength_eq l ▸ length_lt_size_enc l

theorem codeLength_messages {l : List BitString} (len : l.length ≤ n) (h : ∀ m ∈ l, m.length ≤ n) :
    codeLength l ≤ n * (4 * n + 2) + 1 :=
  codeLength_of_members (fun m hm => codeLength_bitString (h m hm)) len

theorem codeLength_view {v : View} (input : v.input.length ≤ n) (tape : v.tape.length ≤ n)
    (rounds : v.messages.length ≤ n) (messages : ∀ m ∈ v.messages, m.length ≤ n) : codeLength v ≤ 4 * (n + 2) ^ 2 := by
  change codeLength (v.input, v.tape, v.messages) ≤ _
  rw [codeLength_mk, codeLength_mk]
  linarith [codeLength_bitString input, codeLength_bitString tape, codeLength_messages rounds messages, n.zero_le]

/-- A polynomial-time function has short outputs. -/
theorem exists_output_bound {f : α → β} (h : PolyTime f) :
    ∃ b, PolyBounded b ∧ ∀ x n, codeLength x ≤ n → codeLength (f x) ≤ b n := by
  obtain ⟨M, c, hM⟩ := h
  exact ⟨fun n => (n + 1) ^ c, by fun_prop, fun x n le =>
    (hM x).length_le.trans (Nat.pow_le_pow_left (Nat.succ_le_succ le) c)⟩

/-! ## Machines -/

/-- The type is nonempty, and its codes can be recognized in polynomial time. -/
class Readable (β : Type) [Coded β] : Prop where
  nonempty : Nonempty β
  recognized : Recognized (enc : Unit → Complexity.Tree) fun _ => β

instance : Readable Bool := ⟨⟨false⟩, .bool⟩
instance : Readable ℕ := ⟨⟨0⟩, .nat⟩
instance : Readable Complexity.Tree := ⟨⟨.nil⟩, .tree⟩
instance [h : Readable β] : Readable (List β) := ⟨⟨[]⟩, h.recognized.list⟩
instance [h : Readable β] : Readable (Option β) := ⟨⟨none⟩, h.recognized.option⟩

variable {O : Oracle}

/-- For outputs of such a type, the rules of `OTime` give an oracle machine. -/
theorem Readable.polyTimeWith [hβ : Readable β] {f : α → β} (h : OTime enc f fun _ => O) : PolyTimeWith O f :=
  have := hβ.nonempty
  h.polyTimeWith (hY := hβ.recognized)

theorem polyTimeWith_precomp [Readable γ] {g : β → γ} {φ : α → β} (h : PolyTimeWith O g) (hφ : PolyTime φ) :
    PolyTimeWith O fun x => g (φ x) :=
  Readable.polyTimeWith (h.oTime.pull φ hφ.ptime)

/-- A value can be read from an oracle that tells each bit of its code. -/
theorem polyTimeWith_of_bits [hβ : Readable β] {f : α → β} {n : α → ℕ} {q : α × ℕ → BitString} (hn : PolyTime n)
    (hq : PolyTime q) (short : ∀ x, codeLength (f x) ≤ n x)
    (bits : ∀ x j, O (q (x, j)) = (encode (f x)).getD j false) : PolyTimeWith O f := by
  obtain ⟨b₀⟩ := hβ.nonempty
  have answers : OTime enc (fun x => (List.range (n x)).map fun j => O (q (x, j))) fun _ => O :=
    .map (by polytime) (.ask (O := fun _ => O) (by polytime))
  refine Readable.polyTimeWith ((answers.apply (fun _ l => (ofPrefix β l).getD b₀)
    ((PTime.ofPrefix (hβ.recognized.pull (fun _ => ()) (.const _)) .var).optionGetD (.const b₀))).congr fun x => ?_)
  obtain ⟨rest, all⟩ : encode (f x) <+: (List.range (n x)).map fun j => O (q (x, j)) :=
    List.prefix_iff_getElem?.2 fun j hj => by simp [bits, hj, hj.trans_le (short x)]
  simp [← all]

end EvaluationWithoutOT
