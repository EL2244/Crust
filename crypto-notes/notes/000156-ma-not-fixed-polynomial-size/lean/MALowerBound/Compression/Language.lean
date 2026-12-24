import MALowerBound.Background.Oracles
import Shared.Complexity.Boolean.Compose

/-!
# One language for a slow test with a short input

A test may take time polynomial in a large number `s`, while its input is short: some advice and some variable bits. We
write these one after the other in a string of length `n` and ignore the remaining bits. A circuit for the resulting
language at that length is then a circuit for the test, once the advice is wired in. This is the first half of Step 3 in
the proof of Proposition 9.3.
-/

noncomputable section

namespace MALowerBound

open Complexity

open Classical in
/-- The language `U` on the strings of length `n`, each padded with the number `s` in unary. -/
def atLengthPadded (U : Lang) (n s : ℕ) (x : Fin n → Bool) : Bool := decide (encode (List.ofFn x, s) ∈ U)

theorem atLength_padded (U : Lang) (k n : ℕ) : atLength (padded U k) n = atLengthPadded U n (n ^ k) :=
  funext fun x => decide_eq_decide.2 (by simp [padded])

variable {α : Type} {advice : α → Tree} {s : α → ℕ} {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)]

/-- What a slow machine is given: its advice, and the number `s a` in unary, which pays for its time. -/
def slow (advice : α → Tree) (s : α → ℕ) (a : α) : Tree := enc (advice a, s a)

/-- If the advice is short, a number that is polynomial in what the machine is given has `O(log s)` digits. -/
theorem exists_few_digits {b : α → ℕ} (h : PBound (slow advice s) b) :
    ∃ c, ∀ a, (advice a).size ≤ s a → b a < 2 ^ (c * ((s a).log2 + 1)) := by
  obtain ⟨c, hc⟩ := h.add (.const 1)
  refine ⟨3 * c, fun a short => ?_⟩
  have size : (slow advice s a).size = (advice a).size + (2 * s a + 1) + 1 := size_enc_nat (s a) ▸ rfl
  have lt : s a < 2 ^ ((s a).log2 + 1) := Nat.lt_log2_self
  calc b a < ((slow advice s a).size + 1) ^ c := hc a
    _ ≤ (2 ^ ((s a).log2 + 1 + 2)) ^ c := Nat.pow_le_pow_left (by rw [pow_add]; omega) c
    _ ≤ (2 ^ (3 * ((s a).log2 + 1))) ^ c := Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos (by omega)) c
    _ = 2 ^ (3 * c * ((s a).log2 + 1)) := by rw [← pow_mul, Nat.mul_right_comm]

/-- The advice and the variable bits can be read from any string that begins with them. -/
theorem read_input (listed : Listed (slow advice s) ι) :
    PTree (fun p : Σ a, (ι a → Bool) × List Bool => enc (encode (advice p.1) ++ ((allOf _).map p.2.1 ++ p.2.2), s p.1))
      fun p => ext (slow advice s) (fun a => ι a → Bool) ⟨p.1, p.2.1⟩ := by
  classical
  generalize hstring : (fun p : Σ a, (ι a → Bool) × List Bool =>
    encode (advice p.1) ++ ((allOf _).map p.2.1 ++ p.2.2)) = string
  replace hstring := congrFun hstring
  simp only [hstring]
  have given : PTime (fun p => enc (string p, s p.1)) string := PTree.self.fst
  have parsed : PTime (fun p => enc (string p, s p.1)) fun p => advice p.1 :=
    .of_some ((PTime.ofPrefix .tree given).congr fun p => by simp [← hstring])
  have code : PTree (fun p => enc (string p, s p.1)) fun p => slow advice s p.1 := .node parsed PTree.self.snd
  replace listed := listed.pull _ code
  refine code.node (PTime.congr
    (f := fun p i => ((string p).drop (codeLength (advice p.1))).getD ((allOf (ι p.1)).idxOf i) false)
    (by polytime) fun p => funext fun i => ?_)
  have lt := List.idxOf_lt_length_of_mem (mem_allOf i)
  rw [← hstring, codeLength, List.drop_left, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using lt)]
  simp [List.getElem?_eq_getElem lt]

open Classical in
/-- **The language.** A circuit for it, at any length that holds the advice and the variables, gives a circuit of the
same size for the test. -/
theorem exists_language {C : Set Lang} [Robust C] {test : ∀ a, (ι a → Bool) → Prop}
    (listed : Listed (slow advice s) ι) (h : PIn (ext (slow advice s) fun a => ι a → Bool) (fun p => test p.1 p.2) C) :
    ∃ U ∈ C, ∀ a n B t, (advice a).size + Nat.card (ι a) ≤ n → InSize B (atLengthPadded U n (s a)) t →
      InSize B (fun x => decide (test a x)) t := by
  obtain ⟨U, hU, iff⟩ := (h.pull _ (read_input listed)).exists_lang
  refine ⟨U, hU, fun a n B t fits circuit => ?_⟩
  let rest := List.replicate (n - ((advice a).size + Nat.card (ι a))) false
  obtain ⟨wires, length, values⟩ : ∃ wires : List (ι a ⊕ Bool), wires.length = n ∧
      ∀ x, wires.map (Sum.elim x id) = encode (advice a) ++ ((allOf _).map x ++ rest) := by
    have : (encode (advice a)).length = (advice a).size := codeLength_eq _
    exact ⟨(encode (advice a)).map .inr ++ ((allOf _).map .inl ++ rest.map .inr), by simp [rest]; omega, by simp⟩
  refine (circuit.subst fun j => wires[j]).congr fun x => decide_eq_decide.2 ?_
  rw [show (List.ofFn fun j : Fin n => wires[j].elim x id) = wires.map (Sum.elim x id) from
    List.ext_getElem (by simp [length]) (by simp), values]
  exact iff ⟨a, x, rest⟩

end MALowerBound
