import RowVerifier.RowTestSpec
/-! One row under R as an oracle protocol: seeds, 52 + 2 LR rounds (message, cell), t columns, one test. -/
open Finset Classical
namespace TowerProofs.SlotPrograms
variable {K Qq Msg Cell S α : Type}
def seq : ℕ → (List (Msg × Cell) → IOP Msg Cell S α) → IOP Msg Cell S α
  | 0, k => k []
  | n + 1, k => .send 0 fun m => .coin 0 fun c => seq n fun l => k ((m, c) :: l)
variable [Field K]
/-- dA = this row's words in a joint message; co = the coin of a cell; cl = the last coin and mm -/
structure Row (K Qq Msg Cell S : Type) [Field K] where
  F : Fr K Msg Cell
  C : PC K Qq Msg Cell S
  dA : Msg → ℕ → K
  co : Cell → K
  cl : Cell → Option (K × K)
namespace Row
variable (R : Row K Qq Msg Cell S) (l : List (Msg × Cell))
def N : ℕ := 52 + 2 * R.F.LR
def q : List (Rv K) := (l.take (33 + R.F.LR)).map fun x => (R.F.dK x.1, R.co x.2)
def a : List (Rv K) := (l.drop (33 + R.F.LR)).map fun x => (R.dA x.1, R.co x.2)
/-- roots, as a power of 2, that round j grinds for -/
def gb (j : ℕ) : ℕ := if 24 ≤ j ∧ j < 31 ∨ 39 + R.F.LR ≤ j ∧ j < 46 + R.F.LR then 0 else if j = 31 + R.F.LR then 2 else 1
def Test (s : Fin (R.C.r + 1) → K × K) (w : Qq) (u : Fin R.C.t → S) : Prop := ∃ t mm, l[0]?.bind (R.F.cta ·.2) = some t ∧ (∃ x, l[R.N - 1]? = some x ∧ R.cl x.2 = some (R.co x.2, mm)) ∧
  (∀ j x, 0 < j → j ≠ 32 + R.F.LR → j + 1 < R.N → l[j]? = some x → R.F.ch (R.gb j) x.2 = some (R.co x.2)) ∧ R.F.Ari (R.F.ta t) (R.q l) (R.a l) ∧
  ∀ j, R.C.Jn s ((R.q l).getD 0 (0, 0)).1 ((R.q l).getD (32 + R.F.LR) (0, 0)).1 (R.F.co (R.F.coOf (R.F.ta t) (R.q l))) mm (R.C.ps w j) (u j)
noncomputable def fin (s : Fin (R.C.r + 1) → K × K) : IOP Msg Cell S R.C.O := (l[32 + R.F.LR]?.bind (R.C.qch ·.2)).elim .rej fun w =>
  readF 0 R.C.t (fun j => R.C.ps w j) fun u => if R.Test l s w u then .ret (s, cmb R.C.B (R.C.k + R.C.r) ((R.q l).getD 0 (0, 0)).1) else .rej
/-- after the commitment -/
noncomputable def V : IOP Msg Cell S R.C.O := .coin 0 fun c => seq R.N fun l => R.fin l (R.C.seed c)
variable [Fintype K] [Fintype Qq] [Fintype Cell]
structure OK (ε : ℝ) : Prop where
  F : R.F.OK ε
  C : R.C.OK ε
  e : R.C.w = R.F.w + 2 ∧ R.C.k = R.F.H + R.F.m
  dK : R.C.dK = R.F.dK
  m : R.F.m ≤ 64
  τ : ∀ b < 7, R.F.τ.getD ((b + 3) % 7) 0 ^ 2 ^ 2 ^ b = R.F.τ.getD ((b + 3) % 7) 0 + 1
  c1 : IP.Draw ε ((2 : ℕ) / Fintype.card K) fun c => (R.cl c).map (·.1)
  c2 : IP.Draw ε ((1 : ℕ) / Fintype.card K) fun c => (R.cl c).map (·.2)
end Row
end TowerProofs.SlotPrograms
