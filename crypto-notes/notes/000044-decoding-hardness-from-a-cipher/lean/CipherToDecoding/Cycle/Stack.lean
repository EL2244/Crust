import CipherToDecoding.Programs.Rules

/-!
# A stack of sparse matrices

The state of the cycle must carry one secret matrix for each piece of the seed (Section 4.3). It carries only their
product, applied to a fixed unit vector. This takes no more coordinates than one matrix does, but the weights multiply.
-/

namespace CipherToDecoding
open Complexity Fintype Matrix

section
variable {F : Type} [Fintype F] [DecidableEq F] [Inhabited F] {J W : ℕ}

/-- The lowest `h` matrices of the stack `Φ`, applied in turn to a unit vector. -/
def stack (Φ : Fin (J + 1) → Matrix F F F2) : ℕ → F → F2
  | 0 => Pi.single default 1
  | h + 1 => stack Φ h ᵥ* Φ (Fin.ofNat _ h)

theorem stack_succ (Φ : Fin (J + 1) → Matrix F F F2) (h : Fin (J + 1)) : stack Φ (h + 1) = stack Φ h ᵥ* Φ h := by
  rw [stack, Fin.ofNat_val_eq_self]

theorem stack_one (h : ℕ) : stack (fun _ : Fin (J + 1) => (1 : Matrix F F F2)) h = Pi.single default 1 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [stack, vecMul_one, ih]

theorem weight_stack_le {Φ : Fin (J + 1) → Matrix F F F2} (sparse : ∀ h a, hammingNorm (Φ h a) ≤ W) {h : ℕ}
    (hh : h ≤ J + 1) : hammingNorm (stack Φ h) ≤ (W + 1) ^ (J + 1) := by
  refine le_trans ?_ (Nat.pow_le_pow_right W.succ_pos hh)
  induction h with
  | zero => exact Weight.single_le _ _
  | succ h ih =>
    rw [stack, vecMul_eq_sum]
    exact Weight.combination_le (ih (by omega)) fun a => (sparse _ a).trans W.le_succ

/-- The stack that a seed `x` of `J + 1` pieces selects from a table. The table has a matrix for each piece and each of
its values. -/
def firstStack {B : Type} (table : Fin (J + 1) × (B → F2) × F → F → F2) (x : Fin (J + 1) × B → F2) : ℕ → F → F2 :=
  stack fun h => .of fun a => table (h, fun b => x (h, b), a)

/-- A program builds this stack if it can decrypt the rows of the table. For each matrix it reads a piece of the seed,
and decrypts only the rows that the stack beneath selects. -/
theorem hasProgram_firstStack {B Text : Type} [Fintype B] [Bits Text] {c m k : ℕ}
    {dec : Fin (J + 1) × (B → F2) × F → (Fin (J + 1) × B → F2) × Text → F → F2}
    (program : ∀ name, HasProgram (dec name) c m) (sparse : ∀ name z, hammingNorm (dec name z) ≤ W) (hk : k ≤ J + 1) :
    HasProgram (fun z => firstStack (dec · z) z.1 k)
      (1 + k * ((W + 1) ^ (J + 1) * (2 * card B + c))) (1 + k * (card F * ((m + 2) * 2 ^ card B))) := by
  unfold firstStack
  induction k with
  | zero => exact (HasProgram.const (Pi.single default 1)).mono (by omega) (by omega)
  | succ k ih =>
    have column (a : F) := HasProgram.cases (f := fun (z : (Fin (J + 1) × B → F2) × Text) b => z.1 (Fin.ofNat _ k, b))
      (by fun_prop) fun v => program (Fin.ofNat _ k, v, a)
    exact (((ih (by omega)).call (Nat.pow_pos W.succ_pos) (fun z => weight_stack_le (fun _ _ => sparse _ z) (by omega))
      column).mono (by rw [Nat.succ_mul k, add_assoc]) (by rw [Nat.succ_mul k, add_assoc])).congr
      fun z => vecMul_eq_sum _ _

end

/-- **Step 2 of Proposition 11.1.** If the pieces have about `s` bits and `W ^ J` is small, this program is small. -/
theorem smallProgram_firstStack {F Text : ℕ → Type} [∀ s, Fintype (F s)] [∀ s, DecidableEq (F s)] [∀ s, Inhabited (F s)]
    [Few F] [∀ s, Bits (Text s)] {J W : ℕ → ℕ} (small_J : Small J) (small_stack : Small fun s => (W s + 1) ^ (J s + 1))
    {dec : ∀ s, Fin (J s + 1) × (Fin (s + 1) → F2) × F s → (Fin (J s + 1) × Fin (s + 1) → F2) × Text s → F s → F2}
    {c m : ℕ → ℕ} (small_c : Small c) (feasible_m : Feasible m)
    (program : ∀ᶠ s in Filter.atTop, ∀ name, HasProgram (dec s name) (c s) (m s))
    (sparse : ∀ s name z, hammingNorm (dec s name z) ≤ W s) :
    SmallProgram fun s z => firstStack (dec s · z) z.1 (J s + 1) :=
  .intro (program.mono fun s program => hasProgram_firstStack program (sparse s) le_rfl)
    (by simp only [card_fin]; small) (by simp only [card_fin, pow_succ]; feasible)

end CipherToDecoding
