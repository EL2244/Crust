import DecodingToLWE.LongLists.Formulas

/-! # Branching programs

In each round a branching program asks one question about its input, which its state chooses, and moves to a new state. A formula
of depth `d` takes `2 ^ d` rounds. The paper uses Barrington's theorem, which needs only five states. But the garbled program can
afford `2 ^ d` states, and then it is enough to remember one bit for each level of the formula. -/

noncomputable section
namespace DecodingToLWE
open Classical
local prefix:max "#" => Fintype.card
local notation "𝔽" => ZMod 2
variable {J Seg Ct Ω Y Z : Type} [Layout Ct] {w w' n d : ℕ}

variable (J Seg Ct) in
/-- A query reads one segment of the key, and then the bit of the ciphertext that its value points to. -/
structure Query where
  segment : J
  bit : Seg → Ct → 𝔽
  isBit : ∀ v, IsBit (bit v)

def Query.answer (q : Query J Seg Ct) (ct : Ct) (x : J → Seg) : 𝔽 := q.bit (x q.segment) ct

variable (J Seg Ct Ω Y) in
/-- A branching program with the states `Ω` and the outputs `Y`. Queries and transitions depend on the round. -/
structure BranchingProgram where
  start : Ω
  query : ℕ → Ω → Query J Seg Ct
  next : ℕ → Ω → 𝔽 → Ω
  /-- This takes the place of `next` in the last round. -/
  output : Ω → 𝔽 → Y

namespace BranchingProgram
variable (P : BranchingProgram J Seg Ct Ω Y) (ct : Ct) (x : J → Seg)

/-- The state before a round. -/
def state : ℕ → Ω
  | 0 => P.start
  | t + 1 => P.next t (state t) ((P.query t (state t)).answer ct x)

/-- The result of the rounds 0 to `n`. -/
def result (n : ℕ) : Y := P.output (P.state ct x n) ((P.query n (P.state ct x n)).answer ct x)

end BranchingProgram

/-! ## What they compute -/

/-- The function is computed with `w` states in the given number of rounds. -/
def Branching (w : ℕ) : ℕ → {Y : Type} → (Ct → (J → Seg) → Y) → Prop
  | 0, _, f => ∃ y, ∀ ct x, f ct x = y
  | n + 1, Y, f => ∃ (state : Ct → (J → Seg) → Fin w) (query : Fin w → Query J Seg Ct) (next : Fin w → 𝔽 → Y),
      Branching w n state ∧ ∀ ct x, f ct x = next (state ct x) ((query (state ct x)).answer ct x)

namespace Branching
variable {f : Ct → (J → Seg) → Y}

theorem exists_program (h : Branching w (n + 1) f) :
    ∃ P : BranchingProgram J Seg Ct (Fin w) Y, ∀ ct x, P.result ct x n = f ct x := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨state, query, next, ⟨start, const⟩, last⟩ := h
    exact ⟨⟨start, fun _ => query, fun _ ω _ => ω, next⟩, fun ct x => by rw [last, const]; rfl⟩
  | succ n ih =>
    obtain ⟨state, query, next, earlier, last⟩ := h
    obtain ⟨P, computes⟩ := ih earlier
    let P' : BranchingProgram J Seg Ct (Fin w) Y :=
      ⟨P.start, fun t => if t ≤ n then P.query t else query, fun t => if t < n then P.next t else P.output, next⟩
    refine ⟨P', fun ct x => ?_⟩
    have same (t) (le : t ≤ n) : P'.state ct x t = P.state ct x t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [BranchingProgram.state, BranchingProgram.state, ih (by omega)]
        simp only [P', ite_eq_left (show t ≤ n by omega), ite_eq_left (show t < n from le)]
    have reached : P'.state ct x (n + 1) = state ct x := by
      rw [BranchingProgram.state, same n le_rfl, ← computes, BranchingProgram.result]
      simp only [P', le_refl, lt_irrefl, ite_true, ite_false]
    rw [BranchingProgram.result, reached, last]
    simp only [P', ite_eq_right n.not_succ_le_self]

theorem map (h : Branching w n f) (φ : Y → Z) : Branching w n fun ct x => φ (f ct x) :=
  match n, h with
  | 0, ⟨y, const⟩ => ⟨φ y, fun ct x => congrArg φ (const ct x)⟩
  | _ + 1, ⟨state, query, next, earlier, last⟩ =>
    ⟨state, query, fun ω b => φ (next ω b), earlier, fun ct x => congrArg φ (last ct x)⟩

/-- Any function of the answer to one query, which is asked in the last round. -/
theorem of_query [NeZero w] (q : Query J Seg Ct) (φ : 𝔽 → Y) (n : ℕ) : Branching w (n + 1) fun ct x => φ (q.answer ct x) := by
  induction n generalizing Y with
  | zero => exact ⟨fun _ _ => 0, fun _ => q, fun _ => φ, ⟨0, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | succ n ih => exact ⟨fun _ _ => 0, fun _ => q, fun _ => φ, ih fun _ => 0, fun _ _ => rfl⟩

/-- **One program after another.** The second may depend on the result of the first, which it keeps in its state. -/
theorem bind [Fintype Y] [Nonempty Y] [NeZero w'] {m : ℕ} {h : Y → Ct → (J → Seg) → Z} (first : Branching w n f)
    (second : ∀ y, Branching w' m (h y)) (room : #Y * w' ≤ w) : Branching w (n + m) fun ct x => h (f ct x) ct x := by
  obtain ⟨store⟩ := Function.Embedding.nonempty_of_card_le (α := Y × Fin w') (β := Fin w) (by simpa using room)
  obtain ⟨load, back⟩ : ∃ load : Fin w → Y × Fin w', ∀ p, load (store p) = p := store.injective.hasLeftInverse
  induction m generalizing Z with
  | zero =>
    choose z const using second
    simp only [const]
    exact first.map z
  | succ m ih =>
    choose state query next earlier last using second
    exact ⟨_, fun ω => query (load ω).1 (load ω).2, fun ω => next (load ω).1 (load ω).2,
      ih fun y => (earlier y).map fun ω => store (y, ω), fun ct x => by simp only [back]; exact last _ ct x⟩

end Branching

variable [Nonempty J]

/-- **A formula of depth `d` is evaluated in `2 ^ d` rounds.** -/
theorem Shallow.branching {f : Ct → (J → Seg) → 𝔽} (hf : Shallow d f) (room : 2 ^ d ≤ w) : Branching w (2 ^ d) f := by
  have single {d w : ℕ} (room : 2 ^ d ≤ w) (q : Query J Seg Ct) : Branching w (2 ^ d) q.answer := by
    have pos := Nat.two_pow_pos d
    have : NeZero w := ⟨by omega⟩
    rw [← Nat.sub_add_cancel pos]
    exact Branching.of_query q id _
  have gate {d w : ℕ} (op : 𝔽 → 𝔽 → 𝔽) {f h : Ct → (J → Seg) → 𝔽} (left : ∀ {w}, 2 ^ d ≤ w → Branching w (2 ^ d) f)
      (right : ∀ {w}, 2 ^ d ≤ w → Branching w (2 ^ d) h) (room : 2 ^ (d + 1) ≤ w) :
      Branching w (2 ^ (d + 1)) fun ct x => op (f ct x) (h ct x) := by
    rw [pow_succ, mul_two] at room ⊢
    exact (left (by omega)).bind (fun a => (right le_rfl).map (op a)) (by rw [ZMod.card]; omega)
  induction hf generalizing w with
  | const a => exact single room ⟨Classical.arbitrary J, fun _ _ => a, fun _ => .const a⟩
  | leaf j φ bit => exact single room ⟨j, φ, bit⟩
  | add _ _ left right => exact gate (· + ·) left right room
  | mul _ _ left right => exact gate (· * ·) left right room

/-- Several formulas are evaluated in turn. -/
theorem Shallow.branching_all {m : ℕ} {f : Ct → (J → Seg) → Fin m → 𝔽} (hf : ∀ i, Shallow d (f · · i))
    (room : 2 ^ m * 2 ^ d ≤ w) : Branching w (m * 2 ^ d) f := by
  induction m with
  | zero => rw [Nat.zero_mul]; exact ⟨0, fun _ _ => Subsingleton.elim _ _⟩
  | succ m ih =>
    replace room : 2 ^ m * 2 ^ d ≤ w := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos m.le_succ)).trans room
    have all := (ih (f := fun ct x => Fin.tail (f ct x)) (fun i => hf i.succ) room).bind
      (fun rest => ((hf 0).branching le_rfl).map fun b => (Fin.cons b rest : Fin (m + 1) → 𝔽))
      (by rwa [Fintype.card_fun, ZMod.card, Fintype.card_fin])
    simpa only [Fin.cons_self_tail, Nat.succ_mul] using all

end DecodingToLWE
