import UnconditionalEncryption.GoodSystems
import UnconditionalEncryption.Size.StandardProtocol

/-!
# Exhaustive search finds good systems in time `2^O(N³)`
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity
set_option synthInstance.maxSize 2048

variable {α : Type} {e : α → Tree} {N : α → ℕ} {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)]
  [∀ a, Coded (κ a)] [∀ a, Finite (κ a)]

/-- The type can be listed, and has at most `2 ^ N ^ d` elements. -/
private def Searchable (e : α → Tree) (κ : α → Type) [∀ a, Coded (κ a)] [∀ a, Finite (κ a)] (N : α → ℕ) (d : ℕ) : Prop :=
  Listed e κ ∧ ∀ a, Nat.card (κ a) ≤ 2 ^ N a ^ d

private theorem Searchable.tables {d : ℕ} (hκ : Searchable e κ N d) (hι : Listed e ι) (le : ∀ a, Nat.card (ι a) ≤ N a)
    (time : PBound e fun a => 2 ^ N a ^ (d + 1)) : Searchable e (fun a => ι a → κ a) N (d + 1) := by
  have count (a) : Nat.card (ι a → κ a) ≤ 2 ^ N a ^ (d + 1) := by
    rw [Nat.card_fun, pow_succ, pow_mul]
    exact (Nat.pow_le_pow_left (hκ.2 a) _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) (le a))
  exact ⟨.pi hι (hκ.1.pull _ ptree_ext) (time.of_le count), count⟩

/-- Try all positions and vectors, and test each system on all parities. -/
theorem search_good {H L m B : α → ℕ} (hH : PTime e H) (hL : PTime e L) (hm : PTime e m) (hB : PTime e B)
    (small : ∀ a, H a ≤ N a ∧ L a < N a ∧ 2 ^ m a ≤ N a ∧ B a ≤ N a) (time : PBound e fun a => 2 ^ N a ^ 3)
    (good : ∀ a, ∃ pos vec, (⟨m a, B a, pos, vec⟩ : PuzzleSystem (H a) (L a)).Good) :
    ∃ S : ∀ a, (Str (m a) → Fin (B a) → Fin (H a)) × (Str (m a) → Fin (B a) → Str (L a + 1)),
      PTime e S ∧ ∀ a, (⟨m a, B a, (S a).1, (S a).2⟩ : PuzzleSystem (H a) (L a)).Good := by
  have within (d : ℕ) (le : d ≤ 3) : PBound e fun a => 2 ^ N a ^ d :=
    time.of_le fun a => Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (small a).2.1) le)
  have le_two_pow (a) : N a ≤ 2 ^ N a ^ 1 := by simpa using Nat.lt_two_pow_self.le
  have puzzles : Listed e fun a => Str (m a) :=
    .cube hm ((within 1 (by norm_num)).of_le fun a => (small a).2.2.1.trans (le_two_pow a))
  have puzzles_le (a) : Nat.card (Str (m a)) ≤ N a := by simpa using (small a).2.2.1
  have blocks_le (a) : Nat.card (Fin (B a)) ≤ N a := by simpa using (small a).2.2.2
  have position : Searchable e (fun a => Fin (H a)) N 1 :=
    ⟨.fin hH, fun a => (Nat.card_fin _).trans_le ((small a).1.trans (le_two_pow a))⟩
  have bit : Searchable e (fun _ => F2) N 0 := ⟨.const _, by simp⟩
  have vector := bit.tables (.fin hL.succ) (fun a => (Nat.card_fin _).trans_le (small a).2.1) (within 1 (by norm_num))
  have parities : Listed e fun a => Str (m a) → Str (L a + 1) := (vector.tables puzzles puzzles_le (within 2 (by norm_num))).1
  have positions := ((position.tables (.fin hB) blocks_le (within 2 (by norm_num))).tables puzzles puzzles_le time).1
  have vectors := ((vector.tables (.fin hB) blocks_le (within 2 (by norm_num))).tables puzzles puzzles_le time).1
  refine PDec.exists_ptime (p := fun a S => (⟨m a, B a, S.1, S.2⟩ : PuzzleSystem (H a) (L a)).Good) (positions.prod vectors)
    (PDec.congr ?_ fun _ => ⟨fun good => And.intro good.independence good.weight, fun both => ⟨both.1, both.2⟩⟩)
    fun a => Prod.exists.2 (good a)
  simp only [hammingNorm, Function.ne_iff, PuzzleSystem.stringParity, dotProduct, Pi.zero_apply]
  have solutions := vector.1
  dsimp only [PuzzleSystem.Puzzle, PuzzleSystem.Place]
  ptime

/-- The protocol with the parameters (11.2) is found in time `2^O(N³)`. -/
theorem exists_protocol {h : α → ℕ} (h_ptime : PTime e h) (time : PBound e fun a => 2 ^ (2 ^ (15 * h a + 69)) ^ 3) :
    ∃ P : α → Protocol, Protocol.Computed e P ∧ ∀ a, (P a).IsStandard (h a) := by
  have cells : PBound e fun a => 2 ^ (15 * h a + 69) :=
    time.of_le fun a => (Nat.le_self_pow three_ne_zero _).trans Nat.lt_two_pow_self.le
  have le_N (a) {i : ℕ} (le : i ≤ 15 * h a + 69) : 2 ^ i ≤ 2 ^ (15 * h a + 69) := Nat.pow_le_pow_right two_pos le
  have system (m : α → ℕ) (hm : PTime e m) (m_le : ∀ a, m a ≤ 8 * h a + 34) :=
    search_good (H := fun a => 2 ^ h a) (L := fun a => 13 * h a + 65) (B := fun a => 2 ^ (12 + h a + m a))
      (.powNat (.const 2) h_ptime (cells.of_le fun a => le_N a (by omega))) (by ptime) hm
      (.powNat (.const 2) (by ptime) (cells.of_le fun a => le_N a (by have := m_le a; omega)))
      (fun a => have := m_le a
        ⟨le_N a (by omega), Nat.lt_two_pow_self.trans_le (le_N a (by omega)), le_N a (by omega), le_N a (by omega)⟩)
      time fun a => exists_good_standard (h a) (m a)
  obtain ⟨outer, outer_ptime, outer_good⟩ := system (fun a => 3 * h a + 11) (by ptime) fun a => by omega
  obtain ⟨inner, inner_ptime, inner_good⟩ := system (fun a => 8 * h a + 34) (by ptime) fun a => le_rfl
  have std (a) : Protocol.IsStandard ⟨_, _, ⟨_, _, (outer a).1, (outer a).2⟩, ⟨_, _, (inner a).1, (inner a).2⟩⟩ (h a) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, outer_good a, inner_good a⟩
  exact ⟨_, .of_isStandard std h_ptime (cells.of_le fun a => (std a).N_eq.le) (outer_ptime.pair inner_ptime), std⟩

end UnconditionalEncryption
