import UnconditionalEncryption.Size.Cheap

/-!
# One execution takes `O(N⁴)` gates

Given the table, the parties only form sums and compare identifiers. The numbers of puzzles, blocks, rows and bits of a
solution are all at most `N`, so each nested loop costs at most a factor `N`.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Fintype Matrix
set_option synthInstance.maxSize 2048

variable {α : Type} {e : α → Tree} {H L N : α → ℕ}

@[simp] theorem flag_eq_one {p : Prop} [Decidable p] : flag p = 1 ↔ p := by simp [flag]

private theorem loop_le {c N : ℕ} (le : c ≤ N) (d : ℕ) : c * N ^ d ≤ N ^ (d + 1) :=
  (Nat.mul_le_mul_right _ le).trans (pow_succ' _ _).ge

/-! ## One puzzle system -/

/-- The system is computed in polynomial time, and its dimensions are at most `N`. -/
structure PuzzleSystem.Computed (e : α → Tree) (S : ∀ a, PuzzleSystem (H a) (L a)) (N : α → ℕ) : Prop where
  H_ptime : PTime e H
  L_ptime : PTime e L
  m : PTime e fun a => (S a).m
  blocks : PTime e fun a => (S a).blocks
  puzzles : Listed e fun a => (S a).Puzzle
  pos : PTime e fun a => (S a).pos
  vec : PTime e fun a => (S a).vec
  puzzles_le : ∀ a, 2 ^ (S a).m ≤ N a
  blocks_le : ∀ a, (S a).blocks ≤ N a
  places_le : ∀ a, (S a).blocks * H a ≤ N a
  L_lt : ∀ a, L a < N a

namespace PuzzleSystem.Computed
variable {S : ∀ a, PuzzleSystem (H a) (L a)} (h : Computed e S N)
include h

theorem N_pos (a : α) : 0 < N a := Nat.zero_lt_of_lt (h.L_lt a)

theorem pow_le {d d' : ℕ} (le : d ≤ d') (a : α) : N a ^ d ≤ N a ^ d' := Nat.pow_le_pow_right (h.N_pos a) le

theorem card_puzzles_le (a : α) : card (S a).Puzzle ≤ N a := by simpa using h.puzzles_le a

/-- Choosing one puzzle's entry of a table. -/
theorem entry {κ : α → Type} [∀ a, Coded (κ a)] [∀ a, Fintype (κ a)] (hκ : Listed e κ) (le : ∀ a, card (κ a) ≤ N a) :
    Cheap e (fun a (x : ((S a).Puzzle → κ a → F2) × (S a).Puzzle) => x.1 x.2) fun a => N a ^ 3 :=
  (cheap_entry (Y := fun a => κ a → F2) h.m h.puzzles (by ptime)).mono_const 2 fun a =>
    calc 2 ^ (S a).m * ((S a).m + len (κ a → F2)) ≤ N a * (N a + N a) :=
          Nat.mul_le_mul (h.puzzles_le a) (Nat.add_le_add (Nat.lt_two_pow_self.le.trans (h.puzzles_le a)) (by simpa using le a))
      _ = 2 * N a ^ 2 := by ring
      _ ≤ 2 * N a ^ 3 := Nat.mul_le_mul_left 2 (h.pow_le (by norm_num) a)

/-- The solutions of all puzzles. -/
theorem solutions : Cheap e (fun a => (S a).solution) fun a => N a ^ 3 := by
  have pos := h.pos
  have vec := h.vec
  have blocks := h.blocks
  have one := (cheap_dotProduct (.fin h.blocks)).mono (t := fun a => N a ^ 1) (by simpa using h.blocks_le)
  have all := (one.each (.fin h.L_ptime.succ) fun a => loop_le (by simpa using h.L_lt a) 1).each h.puzzles
    fun a => loop_le (h.card_puzzles_le a) 2
  exact all.on fun a (b : (S a).Place → F2) c i => (fun j => b (j, (S a).pos c j), fun j => (S a).vec c j i)

/-- The solution of a secret puzzle. -/
theorem solution : Cheap e (fun a (x : ((S a).Place → F2) × (S a).Puzzle) => (S a).solution x.1 x.2) fun a => N a ^ 3 :=
  (h.entry (.fin h.L_ptime.succ) fun a => by simpa using h.L_lt a).comp
    ((h.solutions.on fun a (x : ((S a).Place → F2) × (S a).Puzzle) => x.1).pair (.wires fun a x => x.2))

/-- The places that a secret puzzle reads. -/
theorem places : Cheap e (fun a (c : (S a).Puzzle) j => (Pi.single ((S a).pos c j) 1 : Str (H a))) fun a => N a ^ 3 := by
  have pos := h.pos
  have marks := (h.entry ((Listed.fin h.blocks).prod (.fin h.H_ptime)) (by simpa using h.places_le)).on
    (fun a (c : (S a).Puzzle) => (fun c' p => if p.2 = (S a).pos c' p.1 then 1 else 0, c))
    (.prodMk (.lam (.lam (.ite (by ptime) (by ptime) (by ptime)))) .id)
  exact ((Cheap.wires fun a (x : (S a).Place → F2) j i => x (j, i)).comp marks).congr fun _ _ =>
    funext₂ fun _ => Pi.single_apply _ _

/-- Which puzzles have a given identifier. -/
theorem matching : Cheap e (fun a (x : ((S a).Place → F2) × Str (L a)) c => flag (identifier ((S a).solution x.1 c) = x.2))
    fun a => N a ^ 3 := by
  have one := (cheap_eq (.fin h.L_ptime)).mono (t := fun a => N a ^ 2) fun a => by
    simpa using (h.L_lt a).le.trans (Nat.le_self_pow two_ne_zero _)
  have all := (one.each h.puzzles fun a => loop_le (h.card_puzzles_le a) 2).on
    (fun a (x : ((S a).Puzzle → Str (L a + 1)) × Str (L a)) c => (identifier (x.1 c), x.2)) (by unfold identifier Fin.init; ptime)
  exact all.comp ((h.solutions.on fun a (x : ((S a).Place → F2) × Str (L a)) => x.1).pair (.wires fun a x => x.2))

theorem decode : Cheap e (fun a (x : ((S a).Place → F2) × Str (L a)) => (S a).decode x.1 x.2) fun a => N a ^ 3 := by
  have hL := h.L_ptime
  have hidden := (Cheap.wires (e := e) (fun a (v : (S a).Puzzle → Str (L a + 1)) c => hiddenBit (v c))
    (by unfold hiddenBit; ptime)).comp (h.solutions.on fun a (x : ((S a).Place → F2) × Str (L a)) => x.1)
  exact ((cheap_dotProduct h.puzzles).mono fun a => (h.card_puzzles_le a).trans (Nat.le_self_pow three_ne_zero _)).comp
    (h.matching.pair hidden)

theorem ambiguous :
    Cheap e (fun a (x : ((S a).Place → F2) × Str (L a)) => flag ((S a).Ambiguous x.1 x.2)) fun a => N a ^ 3 := by
  have pairs := h.puzzles.prod h.puzzles
  have twoOnes := ((cheap_any pairs 1 0).comp (cheap_bitwise pairs fun u v => flag (u = 1 ∧ v = 1))).on
    fun a (v : (S a).Puzzle → F2) => (fun c => if c.1 = c.2 then 0 else v c.1, fun c => v c.2)
  refine ((twoOnes.mono fun a => ?_).comp h.matching).congr fun a x => if_congr ?_ rfl rfl
  · rw [card_prod]
    exact (Nat.mul_le_mul_left _ ((h.card_puzzles_le a).trans (Nat.le_self_pow two_ne_zero _))).trans
      (loop_le (h.card_puzzles_le a) 2)
  · rw [Prod.exists]
    exact exists₂_congr fun c c' => by by_cases same : c = c' <;> simp [same]

theorem hasClash : Cheap e (fun a b => flag ((S a).HasClash b)) fun a => N a ^ 4 := by
  have all := (h.ambiguous.each h.puzzles fun a => loop_le (h.card_puzzles_le a) 3).on
    (fun a (x : ((S a).Place → F2) × ((S a).Puzzle → Str (L a + 1))) c => (x.1, identifier (x.2 c)))
    (by unfold identifier Fin.init; ptime)
  have some := (cheap_any h.puzzles 1 0).mono fun a => (h.card_puzzles_le a).trans (Nat.le_self_pow four_ne_zero _)
  refine ((some.comp all).comp ((Cheap.wires fun a b => b).pair (h.solutions.mono (h.pow_le (by norm_num))))).congr
    fun a b => if_congr ?_ rfl rfl
  simp only [flag_eq_one]
  exact ⟨fun ⟨c, c', ne, same⟩ => ⟨c', c, c', ne, same, rfl⟩, fun ⟨_, c, c', ne, h, h'⟩ => ⟨c, c', ne, h.trans h'.symm⟩⟩

end PuzzleSystem.Computed

/-! ## The three steps of the protocol -/

/-- Both systems are computed in polynomial time, and their dimensions are at most the number of cells. -/
structure Protocol.Computed (e : α → Tree) (P : α → Protocol) : Prop where
  outer : PuzzleSystem.Computed e (fun a => (P a).outer) fun a => (P a).N
  inner : PuzzleSystem.Computed e (fun a => (P a).inner) fun a => (P a).N

namespace Protocol.Computed
variable {P : α → Protocol} (h : Computed e P)
variable {X Y : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))]
include h

theorem rows : Listed e fun a => (P a).Row := (Listed.fin h.outer.blocks).prod (.fin h.outer.H_ptime)

theorem eachRow {f : ∀ a, X a → Y a} (hf : Cheap e f fun a => (P a).N ^ 3) :
    Cheap e (fun a (x : (P a).Row → X a) u => f a (x u)) fun a => (P a).N ^ 4 :=
  hf.each h.rows fun a => loop_le (by simpa using h.outer.places_le a) 3

theorem once {f : ∀ a, X a → Y a} (hf : Cheap e f fun a => (P a).N ^ 3) : Cheap e f fun a => (P a).N ^ 4 :=
  hf.mono (h.outer.pow_le (by norm_num))

/-- A key is replaced by 0 if a flag is set. -/
theorem unlessFlagged {f g κ : ∀ a, X a → F2} (hκ : Cheap e κ fun a => (P a).N ^ 4) (hf : Cheap e f fun a => (P a).N ^ 4)
    (hg : Cheap e g fun a => (P a).N ^ 4) :
    Cheap e (fun a x => if f a x = 0 ∧ g a x = 0 then κ a x else 0) fun a => (P a).N ^ 4 := by
  have pos (a) : 0 < (P a).N ^ 4 := Nat.pow_pos (h.outer.N_pos a)
  exact (Cheap.gate (· * ·) (.gate (fun u v => flag (u = 0 ∧ v = 0)) hf hg pos) hκ pos).congr fun a x => by simp [flag]

theorem aliceSolutions : Cheap e (fun a (x : (P a).Table × (P a).AliceCoins) u => (P a).inner.solution (row x.1 u) (x.2 u))
    fun a => (P a).N ^ 4 :=
  (h.eachRow h.inner.solution).on fun a (x : (P a).Table × (P a).AliceCoins) u => (fun p => x.1 (u, p), x.2 u)

theorem hiddenBits :
    Cheap e (fun a (x : (P a).Table × (P a).AliceCoins) => (P a).hiddenBits x.1 x.2) fun a => (P a).N ^ 4 := by
  have hL := h.outer.L_ptime
  exact (Cheap.wires (fun a (v : (P a).Row → Str ((P a).L + 1)) u => hiddenBit (v u)) (by unfold hiddenBit; ptime)).comp
    h.aliceSolutions

/-- Alice's first step. -/
theorem alice : Cheap e (fun a (x : (P a).Table × (P a).AliceCoins) => ((P a).aliceMessage x.1 x.2, (P a).aliceSecret x.1 x.2))
    fun a => (P a).N ^ 4 := by
  have identifiers := (Cheap.wires (e := e) (fun a (v : (P a).Row → Str ((P a).L + 1)) u => identifier (v u))
    (by unfold identifier Fin.init; ptime)).comp h.aliceSolutions
  have clash := h.outer.hasClash.comp h.hiddenBits
  exact (identifiers.pair clash).pair (h.hiddenBits.pair clash)

/-- Bob's step. -/
theorem bob : Cheap e (fun a (x : (P a).Table × (P a).AliceMessage × (P a).BobCoins) =>
    ((P a).bobMessage x.1 x.2.1 x.2.2, (P a).bobKey x.1 x.2.1 x.2.2)) fun a => (P a).N ^ 4 := by
  have hL := h.outer.L_ptime
  have rows : Cheap e _ fun a => (P a).N ^ 4 :=
    .wires fun a (x : (P a).Table × (P a).AliceMessage × (P a).BobCoins) u => (fun p => x.1 (u, p), x.2.1.1 u)
  have puzzle : Cheap e _ fun a => (P a).N ^ 4 := .wires fun a (x : (P a).Table × (P a).AliceMessage × (P a).BobCoins) => x.2.2
  have solved := (h.once h.outer.solution).comp (((h.eachRow h.inner.decode).comp rows).pair puzzle)
  have read := (Cheap.wires (e := e) fun a (x : Fin (P a).outer.blocks → Fin (P a).H → F2) (u : (P a).Row) => x u.1 u.2).comp
    ((h.once h.outer.places).comp puzzle)
  have both := ((cheap_any h.rows 1 0).comp (cheap_bitwise h.rows fun u v => flag (u = 1 ∧ v = 1))).mono
    (t := fun a => (P a).N ^ 4) fun a => le_trans (by simpa using h.outer.places_le a) (Nat.le_self_pow four_ne_zero _)
  have flagged : Cheap e (fun a (x : (P a).Table × (P a).AliceMessage × (P a).BobCoins) =>
      ((P a).bobMessage x.1 x.2.1 x.2.2).2) fun a => (P a).N ^ 4 := by
    refine (both.comp (read.pair ((h.eachRow h.inner.ambiguous).comp rows))).congr fun a x => if_congr ?_ rfl rfl
    simp only [Pi.single_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not, flag_eq_one, Prod.exists, exists_eq_left]
    rfl
  have sent := (Cheap.wires (e := e) (fun a (v : Str ((P a).L + 1)) => identifier v)
    (by unfold identifier Fin.init; ptime)).comp solved
  have kept := (Cheap.wires (e := e) (fun a (v : Str ((P a).L + 1)) => hiddenBit v) (by unfold hiddenBit; ptime)).comp solved
  exact ((sent.pair flagged).pair (h.unlessFlagged kept (.wires fun a x => x.2.1.2) flagged) :)

/-- Alice's second step. -/
theorem aliceKey :
    Cheap e (fun a (x : (P a).AliceSecret × (P a).BobMessage) => (P a).aliceKey x.1 x.2) fun a => (P a).N ^ 4 :=
  have decoded := (h.once h.outer.decode).on fun a (x : (P a).AliceSecret × (P a).BobMessage) => (x.1.1, x.2.1)
  (h.unlessFlagged decoded (.wires fun a x => x.1.2) (.wires fun a x => x.2.2) :)

end Protocol.Computed
end UnconditionalEncryption
