import Shared.Complexity.PolyTime
import Shared.Cryptography.Noise.Sampling
import Shared.Probability.Coupling

/-!
# Words as residues

A word of `b` bits stands for a residue modulo `q ≤ 2 ^ b`. When `q` is almost `2 ^ b`, a uniform word and a uniform residue
are almost the same thing. The shared library's `num` reads a word as a number, and `bin` writes a number as a word.
-/

noncomputable section
namespace WhiteBox.Lattice
open Complexity Cryptography

section
variable {b q : ℕ}

/-- The word `y`, read as a number modulo `q`. -/
def residue (q : ℕ) (y : Str b) : ZMod q := num y

/-- The residue `x`, written as a word. -/
def toWord (b : ℕ) (x : ZMod q) : Str b := bin b x.val

theorem toWord_residue {y : Str b} (small : num y < q) : toWord b (residue q y) = y := by
  rw [toWord, residue, ZMod.val_natCast, Nat.mod_eq_of_lt small, bin_num]

variable [NeZero q]

theorem num_toWord (fits : q ≤ 2 ^ b) (x : ZMod q) : num (toWord b x) = x.val := num_bin (x.val_lt.trans_le fits)

theorem residue_toWord (fits : q ≤ 2 ^ b) (x : ZMod q) : residue q (toWord b x) = x := by
  rw [residue, num_toWord fits, ZMod.natCast_zmod_val]

/-- Adds a residue to a word. A word that is not below `q` does not change. -/
def addWord (x : ZMod q) (y : Str b) : Str b := if num y < q then toWord b (residue q y + x) else y

theorem addWord_toWord (fits : q ≤ 2 ^ b) (x y : ZMod q) : addWord x (toWord b y) = toWord b (y + x) := by
  rw [addWord, num_toWord fits, ite_eq_left y.val_lt, residue_toWord fits]

theorem addWord_neg_addWord (fits : q ≤ 2 ^ b) (x : ZMod q) (y : Str b) : addWord (-x) (addWord x y) = y := by
  by_cases small : num y < q
  · rw [← toWord_residue small, addWord_toWord fits, addWord_toWord fits, add_neg_cancel_right]
  · simp only [addWord, ite_eq_right small]

/-- A uniform residue is written as an almost uniform word, if few words are left over. -/
theorem close_toWord {ε : ℝ} (fits : q ≤ 2 ^ b) (nonneg : 0 ≤ ε) (large : (1 - ε) * 2 ^ b ≤ q) :
    Close ε (law (toWord b : ZMod q → Str b)) (unif _) := by
  refine (close_of_mass_le nonneg fun y hy => ?_).symm
  obtain ⟨x, rfl⟩ := mem_support_law.1 hy
  have pos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  rw [law, Law.mass_map_of_injective _ (Function.LeftInverse.injective (residue_toWord fits)), mass_unif, mass_unif,
    ZMod.card, mul_one_div, div_le_div_iff₀ pos (Nat.cast_pos.2 Fintype.card_pos)]
  simpa using large

end

/-- Tables of almost uniform values are almost uniform. -/
theorem close_table {ι : Type} [Fintype ι] {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] [∀ i, Finite (Y i)]
    [∀ i, Nonempty (Y i)] {f : ∀ i, X i → Y i} {ε : ℝ} (h : ∀ i, Close ε (law (f i)) (unif _)) :
    Close (Fintype.card ι * ε) (law fun (x : ∀ i, X i) i => f i (x i)) (unif _) := by
  rw [law_pi_eq_pi, unif_pi]
  exact (Close.pi h).mono (by simp)

/-- If writing gives an almost uniform string, then reading a uniform string gives an almost uniform value. -/
theorem close_read {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {write : X → Y} {read : Y → X} {ε : ℝ}
    (h : Close ε (law write) (unif _)) (inverse : ∀ x, read (write x) = x) : Close ε (law read) (unif _) := by
  simpa only [law_map, inverse, law_id, unif_map] using (h.map read).symm

/-! ## Running times -/

variable {α : Type} {e : α → Tree} {b m n q : α → ℕ} {y : ∀ a, Str (b a)}

theorem btime_bit {c : α → F2} (hc : PTime e c) : BTime e fun a => (c a).val := hc.zmodVal.btime

@[ptime] theorem btime_num (hy : PTime e y) : BTime e fun a => num (y a) := Noise.btime_num (.of_listed_fin hy.listed) hy

theorem ptime_bin (hb : PTime e b) (hn : BTime e n) : PTime e fun a => bin (b a) (n a) := by
  unfold bin binDigit
  ptime [BTime.testBit]

@[ptime] theorem ptime_blocks {x : ∀ a, Str (m a * n a)} (hm : PTime e m) (hn : PTime e n) (hx : PTime e x) :
    PTime e fun a => blocks (m a) (n a) (x a) :=
  show PTime e fun a i j => x a (finProdFinEquiv (i, j)) by ptime

@[ptime] theorem ptime_blocks_symm {x : ∀ a, Fin (m a) → Str (n a)} (hm : PTime e m) (hn : PTime e n) (hx : PTime e x) :
    PTime e fun a => (blocks (m a) (n a)).symm (x a) :=
  show PTime e fun a k => x a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 by ptime

variable [∀ a, NeZero (q a)] {x : ∀ a, ZMod (q a)}

@[ptime] theorem btime_residue (hq : BTime e q) (hy : PTime e y) : BTime e fun a => residue (q a) (y a) :=
  .natCastZMod hq (btime_num hy)

@[ptime] theorem ptime_toWord (hb : PTime e b) (hx : BTime e x) : PTime e fun a => toWord (b a) (x a) :=
  ptime_bin hb hx.zmodVal

@[ptime] theorem ptime_addWord (hq : BTime e q) (hx : BTime e x) (hy : PTime e y) : PTime e fun a => addWord (x a) (y a) :=
  .ite (.ltBinary (btime_num hy) hq) (ptime_toWord (.of_listed_fin hy.listed) (.addZMod hq (btime_residue hq hy) hx)) hy

end WhiteBox.Lattice
