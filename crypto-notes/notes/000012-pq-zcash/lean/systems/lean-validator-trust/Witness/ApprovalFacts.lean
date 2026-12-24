import Witness.ApprovalForms
import Planted.KernelFacts
/-! The facts about the hints that the kernel computes. -/
namespace ByteValidator.ApprovalTable.Closed
open Hint
def z : Hint := hint%
noncomputable def same (a : Fm) : Fm → Bool := a.rec (fun b => b.rec true fun _ _ _ => false)
  fun x _ r b => b.rec false fun y b _ => (Nat.beq x.1 y.1 && Nat.beq x.2.1 y.2.1) && r b
theorem same_eq : ∀ {a b}, same a b = true → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    have ⟨u, v⟩ := Bool.and_eq_true_iff.1 (show ((Nat.beq x.1 y.1 && Nat.beq x.2.1 y.2.1) && same a b) = true from h)
    have ⟨s, t⟩ := Bool.and_eq_true_iff.1 u
    rw [same_eq v, Prod.ext (Nat.eq_of_beq_eq_true s) (Fin.ext (Nat.eq_of_beq_eq_true t))]
/-- p holds on s .. s + n - 1. -/
noncomputable def all (p : Nat → Bool) (s n : Nat) : Bool := n.rec true fun i r => r && p (s + i)
theorem all_ok {p s} : ∀ {n}, all p s n = true → ∀ u, s ≤ u → u < s + n → p u = true
  | 0, _, _, _, _ => by omega
  | n + 1, h, u, a, b => by
    have ⟨x, y⟩ := Bool.and_eq_true_iff.1 (show (all p s n && p (s + n)) = true from h)
    by_cases e : u = s + n
    exacts [e ▸ y, all_ok x u a (by omega)]
/-- Word i of the generator's key schedule. -/
noncomputable def keyG (k i : Nat) : Bool := if i < 32 then same (z.W k i) [(2112 + 32 * k + i, 1)] else
  let t := if i % 16 < 4 then out (slot (z.A (use k i))) else z.X k i
  (if i % 16 < 4 then same (z.X k i) (z.H (z.A (use k i))) else true) &&
    same (z.W k i) (xor (if i % 32 = 0 then xor t [(2176, .ofNat _ (2 ^ (i / 32 - 1)))] else t) (z.W k (i - 32)))
/-- Word 16 (r + 2) + i of the test's key schedule. -/
def col (k r : Nat) (t : Fm) (w c : Nat) : Fm := c.rec (xor (z.W k (16 * r + w)) t) fun c s => xor (z.W k (16 * r + (4 * (c + 1) + w))) s
def rcon (c : Byte) : Fm := if c = 0 then [] else [(2176, c)]
noncomputable def keyT (k n : Nat) : Bool := let r := n / 16; let i := n % 16
  same (z.W k (16 * (r + 2) + i)) (col k r (xor (out (slot (z.A (52 * k + 4 * r + i % 4))))
    (rcon (Fin.ofNat 256 (if i % 4 = 0 ∧ r % 2 = 0 then 2 ^ (r / 2) else 0)))) (i % 4) (i / 4))
/-- The shared boxes of the first two rounds. -/
noncomputable def early (n : Nat) : Bool := same (z.S (n / 32) (n % 32 / 16) (n % 16)) (z.H (z.A (104 + n)))
def order (t : Nat) : Bool := (Nat.ble (z.A t) (z.N t) && Nat.ble (z.A t) 192) && Nat.ble (z.N t) 193
/-- Gate u reads wires that are known earlier, and has the listed digest. -/
def gate (u : Nat) : Bool := let f := z.F u; let l := z.L u
  Nat.beq (digest f) (z.D u) && (Nat.ble 1 l && f.all fun t => Nat.ble t.1 2176 && Nat.blt (z.L t.1) l)
def last (n : Nat) : Bool := (z.S (n / 16) 14 (n % 16)).all fun t => Nat.ble t.1 2176
theorem keyG0 : all (keyG 0) 0 240 = true := by decide +kernel
theorem keyG1 : all (keyG 1) 0 240 = true := by decide +kernel
theorem keyT0 : all (keyT 0) 0 208 = true := by decide +kernel
theorem keyT1 : all (keyT 1) 0 208 = true := by decide +kernel
theorem early0 : all early 0 160 = true := by decide +kernel
theorem early1 : all early 160 160 = true := by decide +kernel
theorem order0 : all order 0 424 = true := by decide +kernel
theorem used : z.N 424 = 193 := by decide +kernel
theorem gates (q : Nat) (h : q < 11) : all gate (192 * q) 192 = true := by interval_cases q <;> decide +kernel
theorem last0 : all last 0 160 = true := by decide +kernel
theorem apart : Kernel.sep 32 ((List.range 2112).map fun u => (z.D u, u)) = true := by decide +kernel
end ByteValidator.ApprovalTable.Closed
