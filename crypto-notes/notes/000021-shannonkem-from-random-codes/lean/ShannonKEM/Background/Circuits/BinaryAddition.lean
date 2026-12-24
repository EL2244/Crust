import ShannonKEM.ClassicalSecurity.LocatingErrors.DeletingColumns
import ShannonKEM.Background.Powers
/-! This file defines `bnum`, the lowest `L` bits of a number, and proves in `addc` that a circuit
can add a constant and a carry bit to an `L`-bit number, modulo `2^L`, at a cost of at most two
gates for each bit. It also shows, in `has_cols`, that wires holding the public part of a decoding
instance already hold any fixed selection of the columns of its matrix, each extended by the unit
vector of its position. -/
noncomputable section
namespace ShannonKEM
open Classical Sum
variable {X κ μ ρ : Type} {t L : ℕ}
/-- The lowest `L` binary digits of a number `l x` that depends on the input `x`. -/
def bnum (L : ℕ) (l : X → ℕ) (x : X) (i : Fin L) : Bit := bit ((l x).testBit i = true)
/-- Adding a constant `c` and a carry bit `p` to a number, modulo `2 ^ L`, takes two gates for each
digit. -/
theorem addc (L : ℕ) : ∀ (c : ℕ) (l : X → ℕ) (p : X → Prop) (W : Wires X), HasV W (bnum L l) → (Has W fun x => bit (p x)) →
    Cost (L * 2) W (vec (bnum L fun x => l x + c + if p x then 1 else 0)) := by
  induction L with
  | zero => exact fun _ _ _ _ _ _ => .done fun _ ⟨i, _⟩ => i.elim0
  | succ L ih =>
    intro c l p W hl hp
    have h0 : B1 0 W fun x => l x % 2 = 1 := B1.congr (hl 0).c1 fun x => by simp
    have c1 := B1.op (fun a b => ((if a then 1 else 0) + c + if b then 1 else 0) % 2 = 1) h0 (hp.c1 (n := 0))
    have c2 := B1.op (fun a b => 2 ≤ (if a then 1 else 0) + c % 2 + if b then 1 else 0) h0 (hp.c1 (n := 0))
    refine ((Cost.both c1 c2).bind fun V up s => (ih (c / 2) (fun x => l x / 2) _ V (fun i => ?_) (s _ (.inr rfl))).bind (m := 0)
      fun V' up' s' => .done fun g ⟨i, e⟩ => e ▸ ?_).le (by omega)
    · simpa only [bnum, Fin.val_succ, Nat.testBit_succ] using up (hl i.succ)
    · rcases i with ⟨_ | i, hi⟩
      · refine cast (congrArg _ (funext fun x => bit_congr ?_)) (up' (s _ (.inl rfl)))
        simp only [Nat.testBit_zero, decide_eq_true_eq]; split <;> omega
      · refine cast (congrArg _ (funext fun x => bit_congr ?_)) (s' _ ⟨⟨i, by omega⟩, rfl⟩)
        rw [Nat.testBit_succ]; refine iff_of_eq (congrArg (fun n : ℕ => n.testBit i = true) ?_)
        dsimp only; split <;> split <;> split <;> omega
variable [Fintype κ] [Fintype μ] [Fintype ρ]
/-- A fixed selection of the instance's columns, with their indices, costs no gates. -/
theorem has_cols {W : Wires X} {inst : X → Instance ρ μ t} (hb : HasM W fun x => view (inst x).2.1 id (inst x).1) (σ : κ ↪ μ) : HasV W fun x => cols (inst x) σ := by
  rintro ⟨j, i | i⟩
  · exact hb i (some (σ.1 j))
  · exact .const (unit (σ.1 j) i)
end ShannonKEM
