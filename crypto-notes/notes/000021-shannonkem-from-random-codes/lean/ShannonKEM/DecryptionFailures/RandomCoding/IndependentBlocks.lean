import ShannonKEM.DecryptionFailures.RandomCoding.MasksHideTheMessage
import ShannonKEM.Specification.Fields.SlotCode
import ShannonKEM.DecryptionFailures.NotCovered.NoPatternFits
/-! This file splits the input of the message decoder into independent inner blocks. The theorem
`dist_eq` expresses the decoder's distance for a pair of symbols in terms of one block's part of the
decoding table, its masks, its noise bits, and the slots that this pair and the correct pair select.
The theorem `stream` shows that a probability bound for independent uniform blocks, valid for every
choice of the other polynomial's multipliers, also holds when each component has its own uniform
randomness and the masks, multipliers and tie-breaking values are read from uniform bits as laid out
in the scheme. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting Sum Scheme ReedSolomon Basic Tables
variable {Ω α : Type} {h u n G b l s p o : ℕ} {As : List (ℕ × ℕ × ℕ)} {δ : ℚ}
theorem val_cut (v : ℕ → Bit) : val (fun x : Fin h => v x) = toNumber v h := (num_inj ..).2 fun _ q => dite_eq_left q
/-- A slot is the sum of a part that depends on the second symbol and one that depends on the first. -/
theorem slot_low (a : Symbol h) (e : Symbol u) (e' : Symbol 0) (c) :
    slot b p a e c = slot b p e e' c + slot b p a (0 : Symbol u) c := by
  rw [slot, slot, slot, ← ReedSolomon.ev_add]
  refine congrArg _ (funext fun d => funext fun x => ?_)
  by_cases low : b * d + x < u <;> simp [bitAt, low]
theorem flat_at (y : Table (Fin n) (Fin l)) (i : Fin n) (c : Fin l) : flat y (i * l + c) = y i c := fold_at (i := i) (c := c) y i c rfl
/-- The strings that `W` holds for the slots of inner block `i`. -/
def book (C : MessageCode) (W : ℕ → ℕ → Bit) (i : ℕ) : Book C.G C.b C.l := fun c a x => W (2 ^ C.b * (i * C.G + c) + val a) x
/-- The slot that the symbols `a` and `e` select in component `c` of block `i`, after the
multipliers. -/
def pair (C : MessageCode) (W : ℕ → ℕ → Bit) (i : ℕ) (a : Symbol C.first.h) (e : Symbol C.second.h) (c : Fin C.G) : Symbol C.b :=
  slot C.b C.p (times C.first (val fun x : Fin 32 => C.blockStream W i (32 + x)) a) (times C.second (val fun x : Fin 32 => C.blockStream W i (64 + x)) e) c
/-- The decoder's distance in block `i` depends only on the codewords and the noise of that block. -/
theorem dist_eq (C : MessageCode) {k lm : ℕ} (W T) (v : Table (Fin C.l) (Fin k ⊕ Fin k)) (f) (μ : Fin lm → Bit) (i : Fin C.n) (a e) : C.distance W T (C.received W T v f μ) i a e =
    raw (book C T i) (book C W i) (fun c x => (v x ∘ Sum.swap) ⬝ᵥ (f (Basic.pr (i, c)))) (pair C W i (C.first.codeword (C.firstPolynomial μ) i) (C.second.codeword (C.secondPolynomial μ) i)) (pair C W i a e) := by
  rw [MessageCode.distance_eq]
  refine Fintype.sum_congr _ _ fun c => cn_congr fun x => ?_
  have w := Prod.ext_iff.1 (rp_pr (i, c))
  rw [MessageCode.received, show (i * C.G + c) * C.l + x = Basic.pr (i, c) * C.l + x by rw [pr_val], flat_at, MessageCode.selectedSlot, show _ / C.G = _ from congrArg Fin.val w.1, show _ % C.G = _ from congrArg Fin.val w.2,
    add_comm (_ ⬝ᵥ _), dotProduct_comm (_ ∘ inl)]
  simp only [dot_sum, book, pair, val_cut fun x => C.blockStream W i (_ + x)]
  rfl
attribute [local irreducible] avg Level.Wins MessageCode.distance MessageCode.received MessageCode.read MessageCode.blockStream raw slot times book
unseal book MessageCode.blockStream MessageCode.read in
/-- The inner blocks of the scheme have independent uniform inputs. So a bound for such inputs,
which holds for all multipliers `g` of the other polynomial, holds in the scheme. -/
theorem stream [Fintype Ω] [Nonempty Ω] (C : MessageCode) (ok : C.l ≤ 128 ∧ h + u ≤ 32 ∧ (o = 32 ∨ o = 64)) {E : (Fin C.n → Symbol 32) → (Fin C.n → BlockInput Ω C.G C.b C.l h) → Prop} (q : ∀ g, Pr (E g) ≤ δ) :
    (Pr fun x : (Fin (C.n * C.G) → Ω) × C.Masks => E (fun i j => C.blockStream (C.read x.2) i (96 - o + j)) fun i => (fun c => x.1 (Basic.pr (i, c)), book C (C.read x.2) i, fun j => C.blockStream (C.read x.2) i (u + j), fun j => C.blockStream (C.read x.2) i (o + j))) ≤ δ := by
  refine Rat.le_trans (le_of_eq ?_) (avg_le_const q)
  simp only [Pr, avg_zip (α := Fin C.G → Ω)]
  rw [avg_prod, avg_comm (α := Fin C.n → Symbol 32), ← avg_inv (fun (f : Fin (C.n * C.G) → Ω) i a => f (Basic.pr (i, a))) (fun ω j => ω (rp j).1 (rp j).2) (fun f => funext fun j => congrArg f (pr_rp j))
      (fun ω => funext fun i => funext fun a => by simp only [rp_pr])]
  exact avg_congr fun ω => (unif_row ok fun H => ind (E H.1 fun i => (fun c => ω (Basic.pr (i, c)), H.2 i))).trans (avg_prod _)
end ShannonKEM.Slots
