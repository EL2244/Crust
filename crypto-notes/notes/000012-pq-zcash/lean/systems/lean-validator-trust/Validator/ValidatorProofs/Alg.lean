import Validator.ValidatorParts.Lay
import Validator.ValidatorProofs.Sym
import Validator.ValidatorProofs.Const
import Validator.ValidatorProofs.Sponge
import Validator.ValidatorProofs.Kec
import Validator.ValidatorProofs.LedIface
/-! Between eq and leaf. w k is word k of a group (kinds 2, 4), p q k the word k of kind 5 for row q < 40. -/
open Finset Polynomial
set_option autoImplicit false
namespace ByteValidator
variable (T : Tables) (w : ℕ → F) (c1 rt : Str) (m : ℕ → Str)
/-- What the block proof's equations read of the public words 0..1446; pl q is opened position q. Proved as low in WordChecks (ver tests the ranges). -/
structure Low (x : Stmt) (pl : ℕ → ℕ) : Prop where
  d : ∀ i < 7, ∀ k < 4, w (4 * i + k) = F.word (sl x.stub (60 * i) 60) k
  a : ∀ k < 2, w (28 + k) = F.word x.a k ∧ w (42 + k) = F.word x.a' k
  nf : ∀ t < 4, ∀ k < 2, w (34 + 2 * t + k) = F.word (x.nf (t / 2) (t % 2)) k
  p : x.p = 1 → w 32 = 1
  g : ∀ h < 3, w (44 + h) = F.ofBool (x.g.testBit h)
  pl : ∀ q < 40, (q ≤ pl q / 1024 ∧ pl q / 1024 ≤ q + 24) ∧ (∀ l < 10, w (47 + 10 * q + l) = F.ofBool ((pl q).testBit l)) ∧
    ∀ j < 25, w (447 + 25 * q + j) = if q + j = pl q / 1024 then 1 else 0
def ent (s : Str) (n : ℕ) : F := (entIx n).elim 0 (kw s)
/-- The five checks, as the programs make them; m i is the string of round i (from 0). -/
structure Alg : Prop where
  c1 : kw (m 2) 63 + w 33 + ∑ j ∈ range 113, pw c1 rt j * w (1447 + j) = 0
  c2a : kw (m 3) 31 + ∑ j ∈ range 316, kw (m 2) j * w (1560 + j) = 0
  c2b : ∑ j ∈ range T.NP3, (∑ n ∈ range T.m3, aeval (wt n) (Xp j)) * kw (m 4) j + ∑ j ∈ range 156, kw (m 3) j * w (1876 + j) = 0
  c3 : ∑ n ∈ range 1664, ent (m 5) n * w (T.PAL + (n + 64) % 1664) +
    ∑ i ∈ range 112, w (T.PW + i) * Sym kp (ZE[·]!) (ent (m 5)) (fun n => w (T.PRC + n)) (i / 4) (i % 4) +
    ∑ j ∈ range T.NP3, kw (m 4) j * w (2032 + j) + ∑ j ∈ range T.DL, kw (m 5) (1624 + j) * w (T.PS + j) = 0
  c4 : ∑ i ∈ range 1752, (F.ofBool ((val (m 6)).testBit (256 + 64 * i + 48)) + if i < 1624 then kw (m 5) i else 0) * w (T.PT + i) +
    ∑ j ∈ range T.DL, kw (m 5) (1624 + j) * w (T.PU + j) = 0
/-- The test of a column u with weights W (by slot) and p. -/
def ColOk (W p : ℕ → F) (m1 m6 u : Str) : Prop := (phiInv (∑ j ∈ range T.ns, sym u (32 + 2 * j) * W (8 + j) +
  (∑ i ∈ range 7008, sym m6 (32 + 2 * i) * p i + ∑ i ∈ range 640, kw m1 i * p (7008 + i)))).toNat % 2 ^ 16 = 0
/-- The six words that Tie reads. -/
def portsAt : Ports := ⟨fun j => sl c1 (64 + 64 * j) 64, fun j => sl c1 (192 + 64 * j) 64, sl c1 320 64, sl c1 384 64⟩
end ByteValidator
