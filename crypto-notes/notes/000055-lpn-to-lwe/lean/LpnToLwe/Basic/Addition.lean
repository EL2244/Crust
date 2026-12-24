import Shared.Cryptography.Indist
import Shared.Cryptography.Spaces

/-! # The cost of adding vectors modulo a small number -/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography

/-- Addition in `G` takes `S` gates. -/
abbrev AddsIn (G : Type) [AddCommGroup G] [Bits G] (S : ℕ) : Prop := HasCirc (fun p : G × G => p.1 + p.2) S

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Bits G] [Bits H] {S T : ℕ}

theorem AddsIn.prod (hG : AddsIn G S) (hH : AddsIn H T) : AddsIn (G × H) (S + T) :=
  (HasCirc.comp_proj (f := fun p : (G × H) × G × H => (p.1.1, p.2.1)) hG (by fun_prop)).prodMk
    (HasCirc.comp_proj (f := fun p : (G × H) × G × H => (p.1.2, p.2.2)) hH (by fun_prop))

theorem AddsIn.vector (hG : AddsIn G S) (m : ℕ) : AddsIn (Fin m → G) (m * S) :=
  (HasCirc.pi_const fun i =>
    HasCirc.comp_proj (f := fun p : (Fin m → G) × (Fin m → G) => (p.1 i, p.2 i)) hG (by fun_prop)).mono (by simp)

/-- The sum of two residues is looked up in a table. -/
theorem addsIn_zmod {q n : ℕ} [NeZero q] (h : q ≤ n) : AddsIn (ZMod q) (4 * n ^ 3) := by
  have digits : Nat.clog 2 q ≤ n := (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans h
  refine (HasCirc.table _).mono ?_
  rw [Fintype.card_prod, ZMod.card, len_prod, len_zmod]
  calc _ ≤ n * n * (n + n + 2 * n) := by gcongr
    _ = _ := by ring

end LpnToLwe
