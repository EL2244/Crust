import Vrf.Lattice.Statement.Moves
/-! # The walk's end, the body's uniqueness and the body's length (proofs.md, sections 2, 5 and 7): definitions and statements -/
noncomputable section
namespace Vrf.Lattice
open Classical Common

/-! ## The calls of Cut, with masks -/
namespace Masked
variable (M : Masked) {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n)
/-- The running vector after `d` digits. -/
def running : ℕ → Vec n
  | 0 => 0
  | d + 1 => if h : d < M.ℓ then let y := running d; fun i => .of fun k => y i k + M.B ^ d *
      (((φ ⟨d, h⟩ i k - (M.q / M.B ^ (d + 1) : ℕ) * y i k) % M.q - m ⟨d, by omega⟩ i k) / (M.q / M.B : ℕ) % M.B) else running d
/-- The W and the argument of call number `d` of Cut. -/
def width (d : Fin (M.ℓ + 1)) : ℤ := if d.val < M.ℓ then (M.q / M.B : ℕ) else M.B ^ M.ℓ
def argument (d : Fin (M.ℓ + 1)) : Vec n := if h : d.val < M.ℓ then
  fun i => .of fun k => (φ ⟨d, h⟩ i k - (M.q / M.B ^ (d.val + 1) : ℕ) * M.running m φ d i k) % M.q else M.running m φ M.ℓ
end Masked
/-- The hint that makes the two forms of Cut(u, W) agree under the mask `a`. -/
def hint (W u a : ℤ) : ℤ := ((u - a) / W - u / W) * way W u
def HintExists (δ : ℕ) (W u a : ℤ) : Prop := hint W u a = 0 ∨ bucket δ W u < 32 ∧ hint W u a = 1
/-- The cost in bits of the symbol `s`. -/
def Table.cost (f : Table) (s : ℕ) : ℝ := Real.logb 2 (2 ^ 16 / f.getD s 0)
def hintCost (δ : ℕ) (W u a : ℤ) : ℝ := if bucket δ W u < 32 then (hintTable (bucket δ W u)).cost (hint W u a).toNat else 0
def Masked.Hints (M : Masked) {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n) : Prop :=
  ∀ d i k, HintExists M.step (M.width d) (M.argument m φ d i k) (m d i k)
def Masked.cost (M : Masked) {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n) : ℝ :=
  ∑ d, ∑ i, ∑ k, hintCost M.step (M.width d) (M.argument m φ d i k) (m d i k)

variable {P : Params}
/-- The input of layer 2, with the state's masks. -/
def State.middle (y : State P) (K : Head P) : Vec P.n1 :=
  ((P.L1.digits (masked y.2.2.1) (K.K1.phase (low y.1) y.2.1)).run ()).1
/-- The input of layer 2, as Verify reads it. -/
def middle (F : Tables) (K : Head P) (body : Bytes) : Vec P.n1 := Prod.fst <| StateT.run (m := Id) (s := le body) do
  let c ← inOrder P.T fun _ => (fun s : ℕ => (s : ℤ) - 8) <$> F.c.read
  let z ← eachCoef P.n0 fun _ _ => (fun s : ℕ => (s : ℤ) - P.Z) <$> F.z.read
  P.L1.digits (hinted P.L1.step) (K.K1.phase (low c) z)
/-- All hints of the state exist. -/
def State.Hints (y : State P) (K : Head P) : Prop :=
  P.L1.Hints y.2.2.1 (K.K1.phase (low y.1) y.2.1) ∧ P.L2.Hints y.2.2.2 (K.K2.phase (low y.1) (y.middle K))
/-- The sum of the costs of the state's symbols. -/
def State.cost (y : State P) (K : Head P) : ℝ :=
  ∑ j, P.tables.c.cost (y.1 j + 8).toNat + ∑ i, ∑ k, P.tables.z.cost (y.2.1 i k + P.Z).toNat +
    P.L1.cost y.2.2.1 (K.K1.phase (low y.1) y.2.1) + P.L2.cost y.2.2.2 (K.K2.phase (low y.1) (y.middle K))
abbrev State.encode (y : State P) (K : Head P) : Option Bytes := Lattice.encode P.tables K y.1 y.2.1 y.2.2.1 y.2.2.2

/-- The walk ends at y + γ·V, where γ has coefficients in {0, ±1} and is nonzero exactly at the challenge's bits. -/
def WalkEnd : Prop := ∀ (P : Params) (rule : Rule) (S : Secrets P) ch u y y', walk rule S ch u y = some y' →
  ∃ γ, y' = moved S γ y ∧ y'.1 = y.1 + γ ∧ ∀ j, |γ j| ≤ 1 ∧ (γ j ≠ 0 ↔ ch j ≠ 0)
/-- The result of a layer of Stretch, from the calls of Cut. -/
def DigitsResult : Prop := ∀ (M : Masked) (n : ℕ) (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n) i k,
  ((M.digits (masked m) φ).run ()).1 i k = M.running m φ M.ℓ i k - M.B ^ M.ℓ * ((M.running m φ M.ℓ i k - m (Fin.last _) i k) / M.B ^ M.ℓ)
/-- Writing a symbol multiplies M + 2^16 by at most 2^16/f(s). -/
def WriteGrows : Prop := ∀ (f : Table) (s M : ℕ), f.sum = 2 ^ 16 → 0 < f.getD s 0 →
  (f.write s M + 2 ^ 16) * f.getD s 0 ≤ (M + 2 ^ 16) * 2 ^ 16
/-- **The length, in Theorem 3:** the body needs at most 16 bits more than the cost. Without its hints a state has no body. -/
def BodyFits : Prop := ∀ (P : Params) (K : Head P) (y : State P), P.Sized → Bounded y →
  (y.Hints K → y.cost K ≤ 8 * P.body - 16 → (y.encode K).isSome) ∧ ((y.encode K).isSome → y.Hints K)
end Vrf.Lattice
