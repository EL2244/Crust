import RowVerifier.FieldConstants
/-! Tables, powers by squaring and eQ in a form that runs. -/
open Finset
namespace TowerProofs.SlotPrograms
section
variable {K : Type}
def tab (n : ℕ) (f : ℕ → K) : Array K := Array.ofFn (n := n) (f ·)
def rd (a : Array K) (f : ℕ → K) (i : ℕ) : K := if h : i < a.size then a[i] else f i
theorem rd_tab (n) (f : ℕ → K) : rd (tab n f) f = f := funext fun i => by unfold rd tab; split <;> simp
def un (m : ℕ) (f : ℕ → ℕ → K) (i : ℕ) : K := f (i / m) (i % m)
def rd2 (m : ℕ) (a : Array K) (f : ℕ → ℕ → K) (i j : ℕ) : K := if j < m then rd a (un m f) (j + m * i) else f i j
theorem rd2_tab (m n) (f : ℕ → ℕ → K) : rd2 m (tab n (un m f)) f = f := funext₂ fun i j => by
  unfold rd2; split; swap; rfl
  rw [rd_tab, un, Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left, Nat.div_eq_of_lt ‹_›, Nat.mod_eq_of_lt ‹_›, zero_add]
macro "m1% " n:term:max f:term : term => `(let f := $f; rd (tab $n f) f)
macro "m2% " n:term:max m:term:max f:term : term => `(let f := $f; rd2 $m (tab ($n * $m) (un $m f)) f)
end
attribute [local irreducible] instFintypeQ
@[reducible] def withPow {K : Type} [i : Field K] (p : ℕ → K → K) (h : ∀ n x, p n x = x ^ n) : Field K := { i with npow := p, npow_zero := fun x => (h 0 x).trans (pow_zero x), npow_succ := fun n x => (h _ x).trans ((pow_succ x n).trans (congrArg (· * x) (h n x).symm)) }
theorem withPow_eq {K : Type} [i : Field K] (p h) : withPow p h = i := by obtain rfl : p = fun n x => x ^ n := funext₂ h; rfl
/-- the same field, powers by squaring -/
@[reducible] def fQ : Field Q := withPow npowBinRec fun n x => by induction n <;> simp [npowBinRec_zero, npowBinRec_succ, pow_succ, *]
theorem fQ_eq : fQ = Q.instField := withPow_eq ..
end TowerProofs.SlotPrograms
namespace CompiledCircuits.BlakeRowVerifier
open TowerProofs TowerProofs.SlotPrograms
def thT : Array Q := tab 64 fun l => (· * CellTableRel.thQ)^[l] 1
def phQ (a : TowerField.K) : Q := Q.apl (thT.getD · 0) (Q.of a.toNat) 64
theorem phQ_eq : phQ = eQ.φ := funext fun a => by
  have : ∀ n ≤ 64, Q.apl (thT.getD · 0) (Q.of a.toNat) n = ∑ l ∈ range n, if a.getLsbD l then CellTableRel.thQ ^ l else 0 := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro l; rw [Q.apl, ih (by omega), sum_range_succ, show (Q.of a.toNat).bit n = a.getLsbD n by simp [Q.bit, Q.of, show n < 128 by omega], show thT.getD n 0 = CellTableRel.thQ ^ n by simp [thT, tab, show n < 64 by omega]]
      split; exacts [rfl, (add_zero _).symm]
  exact this 64 le_rfl
def eR : Emb Q := ⟨phQ, Q.of 0xb6f8a0321b6aeaac7a3d0c4972949d72, phQ_eq ▸ eQ.xor, phQ_eq ▸ eQ.mul, phQ_eq ▸ eQ.one, phQ_eq ▸ eQ.zz, phQ_eq ▸ eQ.f64, eQ.fr⟩
theorem eR_eq : eR = eQ := by unfold eR; congr; exact phQ_eq
end CompiledCircuits.BlakeRowVerifier
