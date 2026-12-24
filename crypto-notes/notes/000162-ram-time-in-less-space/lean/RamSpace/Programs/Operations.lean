import RamSpace.Background.Machines

/-! # The operations of the textbook word RAM run in space `O(w)` -/

namespace RamSpace.Context

open Complexity

variable {α : Type} {β : α → Type} [∀ a, Numbered (β a)] {Γ : Context α} {n w : α → ℕ} {x : α → List Bool}

/-- A case distinction on an entry of a fixed list. -/
theorem Computes.lookup {I : Type} (l : List I) (f : ∀ a, Option I → β a) (hn : Γ.Computes n)
    (h : ∀ o, Γ.Computes fun a => f a o) : Γ.Computes fun a => f a l[n a]? := by
  induction l generalizing n with
  | nil => exact h none
  | cons i l ih =>
    exact (Computes.ite (hn.eq (.const 0)) (h i) (ih (hn.sub (.const 1)))).congr fun a => by cases n a <;> simp

/-- A word is put together from its bits. -/
theorem Computes.of_getLsbD {u : ∀ a, Word (w a)} (hw : Γ.Computes w) (fits : Γ.Fits w)
    (h : (Γ.ext fun a => Fin (w a)).Decides fun p => (u p.1).getLsbD p.2 = true) : Γ.Computes u :=
  (hw.ofFnLE (b := fun a i => decide ((u a).getLsbD i = true)) fits h.decide).congr fun a => by ext; simp

@[space_rule] theorem Computes.operation {u v : ∀ a, Word (w a)} (o : WordRAM.Op) (hw : Γ.Computes w) (fits : Γ.Fits w)
    (hu : Γ.Computes u) (hv : Γ.Computes v) : Γ.Computes fun a => o.eval (u a) (v a) := by
  have number (h : Γ.Computes fun a => (o.eval (u a) (v a)).toNat) : Γ.Computes fun a => o.eval (u a) (v a) := h
  cases o with
  | add | sub | mul | div | mod =>
    apply number
    simp only [WordRAM.Op.eval, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod]
    space
  | and | or | xor | shiftLeft | shiftRight =>
    refine .of_getLsbD hw fits ?_
    simp only [WordRAM.Op.eval, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true']
    space
  | less => exact .ite (hu.wordToNat.lt hv.wordToNat) (hw.wordOfNat fits (.const 1)) (hw.wordOfNat fits (.const 0))

@[space_rule] theorem Reads.length_words (format : InputFormat) (hx : Γ.Reads x) (hw : Γ.Computes w) :
    Γ.Computes fun a => (format.words (w a) (x a)).length := by
  cases format <;> simp only [InputFormat.words, List.length_cons, List.length_map, List.length_range,
    Nat.ceilDiv_eq_add_pred_div] <;> space

@[space_rule] theorem Reads.getD_words (format : InputFormat) (hx : Γ.Reads x) (hw : Γ.Computes w) (fits : Γ.Fits w)
    (hn : Γ.Computes n) : Γ.Computes fun a => (format.words (w a) (x a)).getD (n a) 0 := by
  cases format with
  | bitwise =>
    refine .congr (f := fun a => ((x a)[n a]?.getD false).toNat) (by space) fun a => ?_
    rw [InputFormat.words, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (x a)[n a]? <;> rfl
  | packed =>
    refine .congr (f := fun a => if n a = 0 then (x a).length else if n a - 1 < ((x a).length + w a - 1) / w a
      then readNumber (w a) ((x a).drop ((n a - 1) * w a)) else 0) (by space) fun a => ?_
    rcases n a with _ | i
    · rfl
    by_cases lt : i < ((x a).length + w a - 1) / w a <;> simp [InputFormat.words, Nat.ceilDiv_eq_add_pred_div, lt, readNumber]

end Context

open Context in
/-- To meet Definition 3.3, it is enough to answer the queries in the calculus, given the input and room for a word. -/
theorem uniform_of_computes {w : ℕ → ℕ} (pos : ∀ n, 0 < w n) (le : ∀ n, n ≤ 2 ^ w n)
    (M : ∀ x : List Bool, Machine (w x.length))
    (h : ∀ {α : Type} {Γ : Context α} {x : α → List Bool} {u v : ∀ a, Word (w (x a).length)} (k), Γ.Reads x →
      (Γ.Computes fun a => w (x a).length) → (Γ.Fits fun a => w (x a).length) → Γ.Computes u → Γ.Computes v →
      Γ.Computes fun a => (M (x a)).answer k (u a) (v a)) :
    ∃ (T : Complexity.TuringMachine) (c : ℕ), ∀ x k u v,
      OutputsInSpace T (query k u v ++ x) (wordBits ((M x).answer k u v)) (c * w x.length) := by
  let Γ : Context (Σ x : List Bool, Fin 6 × Word (w x.length) × Word (w x.length)) :=
    initial (fun a => query a.2.1 a.2.2.1 a.2.2.2 ++ a.1) fun a => w a.1.length
  have fits : Γ.Fits fun a => w a.1.length := .space
  have input : Γ.Reads fun a => query a.2.1 a.2.2.1 a.2.2.2 ++ a.1 := Reads.input (Γ := Γ) <| (fits.room 8).of_le fun a => by
    have : Nat.size a.1.length ≤ w a.1.length + 1 := natSize_le_succ (le _)
    refine List.length_append ▸ (natSize_add_le ..).trans ((Nat.add_le_add (natSize_le_self _) this).trans ?_)
    simp only [query, List.length_append, length_unary, length_wordBits]
    omega
  simp only [query, List.append_assoc] at input
  have hw : Γ.Computes fun a => w a.1.length := input.leadingOnes.congr (by simp)
  have hk : Γ.Computes fun a => a.2.1.val := input.afterUnary.leadingOnes.congr (by simp)
  have rest := input.afterUnary.afterUnary
  have hu : Γ.Computes fun a => a.2.2.1 := (rest.readWord hw fits).congr (by simp)
  have hv : Γ.Computes fun a => a.2.2.2 := ((rest.drop hw).readWord hw fits).congr (by simp)
  have hx : Γ.Reads fun a => a.1 := ((rest.drop hw).drop hw).congr (by simp)
  have answer : Γ.Computes fun a => (M a.1).answer a.2.1 a.2.2.1 a.2.2.2 :=
    (hk.lookup (List.finRange 6) (fun a k => (M a.1).answer (k.getD 0) a.2.2.1 a.2.2.2) fun _ => h _ hx hw fits hu hv).congr
      (by simp)
  obtain ⟨T, c, run⟩ := ((Reads.wordBits hw answer).computes (by simpa using fits)).exists_machine
  refine ⟨T, c + c, fun x k u v => (run ⟨x, k, u, v⟩).mono ?_⟩
  exact Nat.add_mul .. ▸ Nat.add_le_add_left (Nat.le_mul_of_pos_right c (pos _)) _

end RamSpace
