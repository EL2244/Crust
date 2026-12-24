import RowVerifier.FixedRowKeys
import RowVerifier.CheckerDefs
/-! The key proof's fixed program and shape. cidH is the word that names its format, with the fields prof = 1, sn = 1, dl = 0. -/
namespace CompiledCircuits.BlakeRowVerifier
open LedgerRules.ChainCircuits
def cidU (c : Par) (prof sn dl : Nat) (v : W4) : W4 := let p := fun a b => UInt64.ofNat (a + 2 ^ 32 * b); let s := c.s
  HPair 1 0 (HPair 0 0 (w4 (pid c.P)) ⟨p 0x67725057 s.d, p s.t s.w, p s.m (s.r + 1), p 1 s.gq⟩ ⟨p s.x 0, p 3 0, p 0 dl, p prof sn⟩) v .z
def cidH : W4 := cidU pin 1 1 0 vt
def l4 (x : W4) : List TowerField.K := [x.a.toBitVec, x.b.toBitVec, x.c.toBitVec, x.d.toBitVec]
def pinU (k : W4) : Par := { pin with DK := l4 k }
/-- the file with G records -/
def fileU (k : W4) (G : Nat) : Nat × List TowerField.K := (G, l4 (HPair 2 G k .z .z))
/-- lines 0-9: re, 10-13: the pay file, 14: the native verifier -/
def phiU (k : W4) (j : Nat) : (Nat × List TowerField.K) × Nat := if j < 10 then (fileU k 10, j) else (fileU k 4, j - 10)
end CompiledCircuits.BlakeRowVerifier
