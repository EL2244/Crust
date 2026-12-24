import PrunedLedger.HidingBound
import Ledger.ToyRuns
/-! Indistinguishability in the either-order mode (Eo) with one linked token. The ideal proof box records statements.
The game differs from that of the parent folder only in the definitions slot, ots, jobS, steal and bd. -/
namespace PrunedLedger.LedgerResults
open Hide
theorem paired_game_eo {P : Rows} {S : Setup} {U N Q Z0 Z1 : Nat} (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (A : Adv2 U)
    (b0 : Bounded N Q Z0 (ideal (play P S (A.side P false)) .init) fun _ => none)
    (c0 : Counted N Q (ideal (play P S (A.side P false)) .init) fun _ => none)
    (b1 : Bounded N Q Z1 (ideal (play P S (A.side P true)) .init) fun _ => none)
    (c1 : Counted N Q (ideal (play P S (A.side P true)) .init) fun _ => none) : ∃ s₀, ∀ s, s₀ ⊆ s →
    |Ex N s (fun ω => if gameR P S (envR S ω) (A.side P false) ⟨[], [], []⟩ ⟨[], [], []⟩ then 1 else 0)
      - Ex N s (fun ω => if gameR P S (envR S ω) (A.side P true) ⟨[], [], []⟩ ⟨[], [], []⟩ then 1 else 0)|
      ≤ 2 * Q * (Z0 + Z1) / N := PrunedLedger.paired_game hP hS hN A b0 c0 b1 c1

/-- Paired moves that differ in account, payees, values, caps, inputs and kinds, z used twice; a stop would output false. -/
def pairs : Adv2 2 :=
  .move (.address fun s => if s then (1, 7) else (0, 0)) fun _ =>
  .move (.plan fun s => if s then (1, ⟨[], [(.addr 1 3, 7), (.addr 1 1, 30)], .addr 0 2, 3, 2, -40, 77, [4], 9, [1, 9]⟩, .chosen 5)
    else (0, ⟨[], [(.addr 0 1, 30), (.addr 0 0, 5)], .addr 0 2, 5, 3, -40, 77, [4], 8, [0, 9]⟩, .fresh 0)) fun _ =>
  .move (.release 0 [] 0 1) fun
  | .form Y _ =>
    .move (.opn 0 (some fun s => s.toNat) 0) fun _ =>
    .move (.credit fun s => if s then (1, 3, .out 0 0, [[Y]]) else (0, 2, .change 0 1, [[], [Y]])) fun
    | .words [1] =>
      .move (.list (fun s => if s then (1, 3, .out 0 0) else (0, 1, .out 0 0)) 5) fun _ =>
      .move (.plan fun s => if s then (1, ⟨[(3, .out 0 0), (1, .out 0 1)], [], .word 8, 37, 2, 0, 0, [], 9, []⟩, .chosen 5)
        else (0, ⟨[(1, .out 0 0)], [(.addr 1 0, 20)], .addr 0 2, 10, 3, 0, 0, [], 8, []⟩, .fresh 0)) fun _ =>
      .move (.release 1 [[Y]] 1 2) fun
      | .form Y' _ => .move (.credit fun s => if s then (1, 1, .out 0 1, [[Y], [Y']]) else (0, 1, .out 0 0, [[Y], [Y']])) fun
        | .words [0] => .out true
        | _ => .out false
      | _ => .out false
    | _ => .out false
  | _ => .out false
/-- account 0 is single; account 1 is 2 of 3, signed by places 0 or 1, and 2; branch 4 is spread over cells of one action -/
def toy (f : M.File) (lam : Nat) : Setup :=
  ⟨ToySizeRuns.S, 4, fun b => if b = 4 then 1 else lam, fun b => if b = 4 then .Sp else f, fun i => (i % 3, min i 1, i), fun a => if a = 0 then .single 0 else .shared 5 a 2 1 [2, 3],
    fun a c => if a = 0 then [0] else [c, 2], fun _ _ e => congrArg (·.2.2) e,
    fun a b e => by dsimp only at e; split at e <;> split at e <;> simp_all, fun a => by split <;> simp [Acc.mem]⟩
def rows : Rows := ⟨ToySizeRuns.P, fun b => (if b = 4 then 1 else 2, 5, 4)⟩
theorem rows_ok_eo : rows.Ok := ⟨ToySizeRuns.P_ok, fun e => by
  simp only [Rows.of, rows]; split <;> constructor <;> decide⟩
theorem paired_game_eo_run : ∀ x ∈ [(M.File.Eo, 16), (.Cy, 2), (.Q, 2)], ∀ s, gameR rows (toy x.1 x.2) (envR (toy x.1 x.2) fun | .atom i => 1000 + i | .call t a => ToySizeRuns.H t a)
    (pairs.side rows s) ⟨[], [], []⟩ ⟨[], [], []⟩ = true := by decide +kernel
end PrunedLedger.LedgerResults
