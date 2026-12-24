import Vrf.Symmetric.Statement.Frame
import Vrf.Vole.Statement.Claims
/-! # The size of the slim proof (designs/d-symmetric/README.md, sections 2 and 6) -/
noncomputable section
namespace Vrf.Symmetric.Rows.Size
open Vole

/-- The masks of the degree check. With the four masks of the line check there are 4 at degree 2, and d + 3 otherwise. -/
def dm (d : ℕ) : ℕ := if d = 2 then 0 else d - 1
/-- The formula of the page, for commitments of c bytes. The value y and any further part m of the first message are in bytes. -/
def bytes (τ b c ℓ d y m : ℕ) : ℕ := 16 * b + τ * (c + (ℓ - 128) / 8) + 55 * (dm d + 4) + (b + 7) / 8 + 4 + y + m
/-- A proof of the slim shape: τ trees share b bits, a leaf's commitment has c bytes, the witness has 128 + 8 t bits and the first
message m further bytes. No salt is sent, and an opening has one seed for each bit of the challenge. -/
structure LeanForm (G : Gadget) (b c t d m : ℕ) {R : Rel G.K (Fin 128 ⊕ Fin (8 * t)) Empty} {Z : Type} {V : Z → Type}
    (O : Ops (S := G.lean (Fin 128) (Fin (8 * t)) Empty (Bits (Fin (8 * c))) (dm d) 4) R Z V) : Prop where
  (lead : ∀ i, G.lead i) (field : Nat.card G.K = 2 ^ 128) (products : Nat.card G.E = 312) (bits : Nat.card G.Pos = b)
  (sent : Nat.card O.Sent = 1) (opening : O.T.Open = (G.Pos → Bits (Fin 128))) (counters : O.C.counters = 2 ^ 32)
  (first : Nat.card R.M0 = 2 ^ (8 * m)) (second : Nat.card R.Msg = 1) (more : R.more = 0)
/-- **The count.** There are 2^n proofs, and n bits with a value of y bytes fill the bytes of the formula. -/
def Count : Prop := ∀ G b c t d m R Z V O, @LeanForm G b c t d m R Z V O →
  ∃ n, Nat.card (Proof O) = 2 ^ n ∧ ∀ y, (n + 7) / 8 + y = bytes G.τ b c (128 + 8 * t) d y m
/-- Hashed trees and AES trees have this opening, also where the hashes cover a name of the statement. -/
def Forms : Prop :=
  (∀ (F : Vole.LeanForm) name, (naming (S := F.S) F.ops name).T.Open = (F.G.Pos → Bits F.Head) ∧
    (naming (S := F.S) F.ops name).Sent = F.z.Sent ∧ (naming (S := F.S) F.ops name).C.counters = F.z.counters) ∧
  ∀ (P : Cipher.Params) name, let O := naming (R := P.R) (Cipher.ops P) name
    O.T.Open = (P.G.Pos → Bits (Fin 128)) ∧ Nat.card O.Sent = 1 ∧ O.C.counters = 2 ^ 32

/-- A design: committed bits, degree, bytes of the value, further bytes of the first message. -/
abbrev Design := ℕ × ℕ × ℕ × ℕ
def aesSum : Design := (1856, 15, 16, 0)
def aesMode : Design := (1152, 15, 16, 0)
def ascon : Design := (840, 9, 40, 0)
def short : Design := (832, 9, 40, 0)
def bare : Design := (128, 2, 16, 0)
/-- Each row gives τ, b, c and the bytes on the page. -/
def Design.Takes (x : Design) (l : List (ℕ × ℕ × ℕ × ℕ)) : Prop := ∀ s ∈ l, bytes s.1 s.2.1 s.2.2.1 x.1 x.2.1 x.2.2.1 x.2.2.2 = s.2.2.2
/-- **The tables:** the summary and section 6, at the sets that calc.py chooses. -/
def Table : Prop :=
  aesSum.Takes [(11, 114, 17, 5412), (7, 110, 17, 4415), (17, 121, 18, 6940), (9, 115, 17, 4962)] ∧
  aesMode.Takes [(10, 114, 17, 4299), (7, 110, 17, 3799), (14, 120, 17, 4975), (9, 115, 17, 4170)] ∧
  ascon.Takes [(9, 112, 17, 3464), (14, 117, 19, 4103), (7, 109, 17, 3204), (12, 118, 17, 3879)] ∧
  short.Takes [(14, 117, 17, 4061), (11, 115, 17, 3714), (9, 112, 17, 3455), (7, 109, 17, 3197), (12, 118, 17, 3867), (9, 114, 17, 3488)] ∧
  bare.Takes [(11, 113, 17, 2250), (10, 112, 17, 2216), (8, 110, 17, 2150), (7, 106, 17, 2069), (12, 116, 17, 2315),
    (9, 111, 17, 2183), (5, 104, 17, 2002)]
end Vrf.Symmetric.Rows.Size
