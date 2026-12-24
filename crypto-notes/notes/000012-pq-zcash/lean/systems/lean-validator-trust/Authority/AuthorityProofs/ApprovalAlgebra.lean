import Authority.ApprovalTables.ApprovalPlaces
import Validator.ValidatorProofs.Coin
import Validator.ValidatorProofs.Appr
/-! Between the rows and the words. w k: word k of the approval; p j k: its word k of kind 5 for row j < 185.
rt = ports | tops; m2, m3 = m | message; col q = salt | 177 symbols, the column number q. -/
open Finset
namespace ByteValidator
variable (w : ℕ → F) (p : ℕ → ℕ → F) (rt m2 m3 : Str) (col : ℕ → Str)
structure ApLow (as m : Str) (g : ℕ) (pl : ℕ → ℕ) : Prop where
  d : ∀ i < 3, ∀ k < 4, w (4 * i + k) = F.word (sl as (60 * i) 60) k
  m : ∀ k < 2, w (12 + k) = F.word m k
  g : w 14 = F.ofNat (g * 2 ^ 36)
  pl : ∀ q < 37, (q ≤ pl q / 16 ∧ pl q / 16 ≤ q + 27) ∧ (∀ l < 4, w (16 + 4 * q + l) = F.ofBool ((pl q).testBit l)) ∧
    ∀ j < 28, w (164 + 28 * q + j) = if q + j = pl q / 16 then 1 else 0
/-- n symbols from byte o on, as one element. -/
def syms (s : Str) (o n : ℕ) : F := ∑ j ∈ range n, KA[j]! * sym s (o + 2 * j)
def apOwn (q e : ℕ) (u : Str) : F := if e < 4 then syms u (334 + 16 * e) (min 8 (26 - 8 * e)) else syms u 318 8 + w (1364 + q) * syms u 302 8
def apMsg (e i : ℕ) : F := if e < 4 then syms m2 (32 + 52 * i + 16 * e) (min 8 (26 - 8 * e)) else kw m3 i
/-- Parts are words 225 + 34 s + q, the tail words 361 .. 375. -/
structure ApAlg : Prop where
  e : ∀ s < 4, kw m2 (361 + s) + ∑ j ∈ range 2, kw m2 (225 + 34 * s + j) ^ 2 ^ (8 * j) = 0
  f : ∀ s < 4, kw m2 (365 + s) + ∑ j ∈ range 16, kw m2 (227 + 34 * s + j) ^ 2 ^ j = 0
  v : ∀ s < 4, kw m2 (369 + s) + ∑ j ∈ range 16, kw m2 (243 + 34 * s + j) ^ 2 ^ j + ∑ i ∈ range 7, w (1200 + 7 * s + i) * ckw rt i = 0
  h : ∀ z < 7, (∑ i ∈ range 4, (lag (wt z) 4)[i]! * kw m2 (361 + i)) * (∑ i ∈ range 4, (lag (wt z) 4)[i]! * kw m2 (365 + i)) + kw m2 (369 + z) = 0
  t : kw m3 31 + w 15 + ∑ i ∈ range 136, w (1228 + i) * kw m2 (225 + i) = 0
  c : ∀ q < 37, ∀ e < 5, apOwn w q e (col q) + (∑ q' ∈ range 37, ∑ r ∈ range 151, sym (col q') (32 + 2 * r) * p (5 * q + e) (256 * q' + r) +
    ∑ e' ∈ range 5, ∑ i ∈ range (if e' < 4 then 69 else 101), apMsg m2 m3 e' i * p (5 * q + e) (256 * (40 + e') + i)) = 0
end ByteValidator
