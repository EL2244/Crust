import NoAdvice.Method.Coins

/-! # Words

The answer of an attack is a word, from which a key or a decision is read. -/

noncomputable section
namespace NoAdvice
open Pke Unif

abbrev Word : Type := List Bool

def wordOf {n : ℕ} (x : V n) : Word := List.ofFn fun i => decide (x i = 1)

/-- The first n bits of a word, padded with zeros. -/
def readBits (n : ℕ) (x : Word) : V n := fun i => if x.getD i false then 1 else 0

@[simp] theorem readBits_wordOf {n : ℕ} (x : V n) : readBits n (wordOf x) = x := funext fun i => by
  simpa [readBits, wordOf] using (by decide : ∀ b : F2, (if b = 1 then 1 else 0) = b) (x i)

variable {α : Type} {e : α → Unif.Tree} {n : α → ℕ}

@[ptime] theorem ptime_wordOf {x : ∀ a, V (n a)} (hn : PTime e n) (hx : PTime e x) : PTime e fun a => wordOf (x a) :=
  PTime.ofFn (f := fun a i => decide (x a i = 1)) hn (.decide (.eq hx.unlam (.const 1)))

@[ptime] theorem ptime_readBits {x : α → Word} (hn : PTime e n) (hx : PTime e x) :
    PTime e fun a => readBits (n a) (x a) := by
  unfold readBits
  ptime

/-- The length of a table can be read off from it. -/
theorem ptime_tableLength {β : α → Type} [∀ a, Coded (β a)] {x : ∀ a, Fin (n a) → β a} (h : PTime e x) : PTime e n :=
  (PTime.fintypeCard h.listed).congr fun _ => (Fintype.card_fin _).symm

/-- A word that is computed from the legal codes is the value of a polynomial-time map on all trees. -/
theorem exists_total_word {y : α → Word} (h : PTime e y) :
    ∃ run : Unif.Tree → Word, Total run ∧ ∀ a, run (e a) = y a := by
  -- On other trees, the clocked program may output anything. We ask it for one letter at a time.
  obtain ⟨G, hG, eq⟩ := exists_total (e := ext e fun _ => ℕ) (show PTime _ fun p => (y p.1)[p.2]? by ptime)
  obtain ⟨c, short⟩ := h.length.pbound
  let letter (x : Unif.Tree) (i : ℕ) : Option Bool :=
    if G (enc (x, i)) = enc (some true) then some true
    else if G (enc (x, i)) = enc (some false) then some false else none
  refine ⟨fun x => (List.range ((x.size + 1) ^ c)).filterMap (letter x), ?_, fun a => ?_⟩
  · have : PTime (ext (enc : Unif.Tree → Unif.Tree) fun _ => ℕ) fun p => G (enc (p.1, p.2)) := hG.call PTree.self
    exact PTime.filterMap (ptime_size.succ.powConst c).range
      (.ite (.eq this (.const _)) (.const _) (.ite (.eq this (.const _)) (.const _) (.const _)))
  have same (i) : letter (e a) i = (y a)[i]? := by
    have : G (enc (e a, i)) = enc (y a)[i]? := eq ⟨a, i⟩
    simp only [letter, this, enc_injective.eq_iff]
    rcases (y a)[i]? with _ | _ | _ <;> simp
  have upTo (n) : (List.range n).filterMap (fun i => (y a)[i]?) = (y a).take n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filterMap_append, ih, List.take_add_one]
      cases h : (y a)[n]? <;> simp [h]
  simp only [funext same, upTo]
  exact List.take_of_length_le (short a)

end NoAdvice
