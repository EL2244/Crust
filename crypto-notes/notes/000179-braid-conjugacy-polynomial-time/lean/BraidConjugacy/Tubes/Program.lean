import BraidConjugacy.Definitions
import Shared.Complexity.PolyTime

/-!
# Products of powers as straight-line programs

A power is built by repeated squaring. We describe this by instructions for a machine with two registers, the power
under construction and the product so far, and translate each instruction into three rules.
-/

noncomputable section

namespace BraidConjugacy.Program

open Complexity

variable {α : Type}

/-- `inl a` appends a letter to the first register, `inr true` squares it, and `inr false` moves it to the end of the
second. -/
def execute (r : List α × List α) : α ⊕ Bool → List α × List α
  | .inl a => (r.1 ++ [a], r.2)
  | .inr true => (r.1 ++ r.1, r.2)
  | .inr false => ([], r.2 ++ r.1)

/-- The rules for an instruction, when the registers are the words of the rules `3k + 1` and `3k + 2`. -/
def rulesFor (i : α ⊕ Bool) (k : ℕ) : Program α :=
  i.elim (fun a => [.letter a, .product (3 * k + 1) (3 * k + 3), .product (3 * k + 2) 0]) fun b =>
    cond b [.empty, .product (3 * k + 1) (3 * k + 1), .product (3 * k + 2) 0]
      [.empty, .empty, .product (3 * k + 2) (3 * k + 1)]

/-- The program for a list of instructions. -/
def compile (l : List (α ⊕ Bool)) : Program α := [.empty, .empty, .empty] ++ l.zipIdx.flatMap fun x => rulesFor x.1 x.2

/-- The program stands for what the machine leaves in its second register. -/
theorem word_compile (l : List (α ⊕ Bool)) : (compile l).word = (l.foldl execute ([], [])).2 := by
  suffices ∃ ws : List (List α), ws.length = 3 * l.length ∧
      (compile l).words = [] :: (ws ++ [(l.foldl execute ([], [])).1, (l.foldl execute ([], [])).2]) by
    obtain ⟨ws, -, e⟩ := this
    rw [word, e, List.getLastD_cons]; simp
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], rfl, rfl⟩
  | append_singleton l i ih =>
    obtain ⟨ws, len, e⟩ := ih
    have : compile (l ++ [i]) = compile l ++ rulesFor i l.length := by simp [compile, List.zipIdx_append]
    rw [this, words, List.foldl_append, ← words, e, List.foldl_append]
    generalize l.foldl execute ([], []) = r
    refine ⟨ws ++ [r.1, r.2, i.getLeft?.toList], by simp [len, Nat.mul_add], ?_⟩
    obtain a | _ | _ := i <;> simp [rulesFor, Rule.word, execute, ← len]

/-- The instructions that multiply the second register by `w ^ t`, where `t < 2 ^ bits`. -/
def power (w : List α) (t : Binary ℕ) (bits : ℕ) : List (α ⊕ Bool) :=
  ((List.range bits).reverse.flatMap fun j => .inr true :: if t.val / 2 ^ j % 2 = 1 then w.map .inl else []) ++
    [.inr false]

theorem execute_power (w : List α) (t : Binary ℕ) (bits : ℕ) (done : List α) :
    (power w t bits).foldl execute ((List.replicate (t.val / 2 ^ bits) w).flatten, done) =
      ([], done ++ (List.replicate t.val w).flatten) := by
  have letters (w u : List α) : (w.map .inl).foldl execute (u, done) = (u ++ w, done) := by
    induction w generalizing u <;> simp_all [execute]
  induction bits with
  | zero => simp [power, execute]
  | succ j ih =>
    rw [← ih, power, List.range_succ, List.reverse_concat, List.flatMap_cons, List.append_assoc, List.foldl_append,
      ← power, pow_succ, ← Nat.div_div_eq_div_mul]
    congr 1
    generalize t.val / 2 ^ j = s
    conv_rhs => rw [show s = s / 2 + s / 2 + s % 2 by omega]
    rcases Nat.mod_two_eq_zero_or_one s with h | h <;>
      simp only [h, List.foldl_cons, execute, letters, ← List.replicate_append_replicate, List.flatten_append,
        ite_true] <;> simp

/-- A straight-line program for a product of powers. -/
def ofPowers (p : List (List α × Binary ℕ)) : Program α := compile (p.flatMap fun f => power f.1 f.2 (f.2.val.log2 + 1))

/-- **The program stands for the product of the powers.** -/
theorem word_ofPowers (p : List (List α × Binary ℕ)) :
    (ofPowers p).word = p.flatMap fun f => (List.replicate f.2.val f.1).flatten := by
  suffices ∀ done, (p.flatMap fun f => power f.1 f.2 (f.2.val.log2 + 1)).foldl execute ([], done) =
      ([], done ++ p.flatMap fun f => (List.replicate f.2.val f.1).flatten) by rw [ofPowers, word_compile, this]; rfl
  induction p with
  | nil => simp
  | cons f p ih =>
    intro done
    have := execute_power f.1 f.2 (f.2.val.log2 + 1) done
    rw [Nat.div_eq_of_lt Nat.lt_log2_self, List.replicate_zero, List.flatten_nil] at this
    rw [List.flatMap_cons, List.foldl_append, this, ih, List.flatMap_cons, List.append_assoc]

section
variable {ι : Type} {e : ι → Complexity.Tree} {β : ι → Type} [∀ a, Coded (β a)]

@[local ptime] theorem ptime_empty : PTime e fun a => (Rule.empty : Rule (β a)) :=
  PTime.none (β := fun a => β a ⊕ ℕ × ℕ)

@[local ptime] theorem ptime_letter {x : ∀ a, β a} (h : PTime e x) : PTime e fun a => Rule.letter (x a) :=
  show PTime e fun a => some (.inl (x a) : β a ⊕ ℕ × ℕ) from h.inl.some

@[local ptime] theorem ptime_product {i j : ι → ℕ} (hi : PTime e i) (hj : PTime e j) :
    PTime e fun a => (Rule.product (i a) (j a) : Rule (β a)) :=
  show PTime e fun a => some (.inr (i a, j a) : β a ⊕ ℕ × ℕ) from (hi.pair hj).inr.some

theorem ptime_ofPowers {p : ∀ a, List (List (β a) × Binary ℕ)} (h : PTime e p) : PTime e fun a => ofPowers (p a) := by
  unfold ofPowers compile rulesFor power
  polytime

end

end BraidConjugacy.Program
