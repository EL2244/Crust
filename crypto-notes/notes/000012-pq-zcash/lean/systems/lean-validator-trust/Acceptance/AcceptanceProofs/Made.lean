import Validator.ValidatorProofs.Seals
import Validator.ValidatorProofs.RowsIface
import Validator.ValidatorProofs.FieldLayout
import Acceptance.WalletRows.HonestProver
import Authority.AuthorityProofs.ApprovalAlgebra
/-! The strings that an honest prover hashes (prog_done proves ProgDone). Rounds count from 0. -/
namespace ByteValidator
namespace GS
variable (b : GS) (x : Stmt)
structure Ok (T : Tables) : Prop where
  len : [b.key, b.po, b.pc].map List.length = [32, 1696, 112] ∧ (∀ i h, (b.sib i h).length = 64) ∧ ∀ i, b.no i < 2 ^ 32
  col : ∀ p, (b.col p).length = 32 + 2 * T.ns ∧ ∀ j < T.ns, j < 56 ∨ 56 + T.g.size ≤ j → sl (b.col p) (32 + 2 * j) 2 = zero 2
  m : ∀ i < 6, (b.m (i + 1)).length = 16 * [640, 316, 156, T.NP3, 1624 + T.DL, 876][i]!
  y1 : x.p ≠ 1 → sl b.po 128 128 = zero 128
  tie : Tie (fun _ => True) x (portsAt (b.c x 0))
  d : ∀ i < 7, sl x.stub (60 * i) 60 = (H (b.sh x i 3)).take 60
end GS
namespace AS
variable (a : AS) (pc : Str) (x : Stmt)
structure Ok : Prop where
  len : [a.key, a.m 1, a.m 2].map List.length = [32, 6016, 1616] ∧ (∀ p, (a.col p).length = 386) ∧ sl (a.m 1) 3588 12 = zero 12
  d : ∀ i < 3, sl x.as (60 * i) 60 = (H (a.c pc x i)).take 60
end AS
def Made (fl : Files Lib) (i : Item) : Prop := let T := fl.tb; let G := T.gw T.pre i; let x := i.st
  (T.okW i ∧ i.Ok T.nco ∧ ∀ q < 40, (i.pl T)[q]! < 2 ^ 16) ∧ ∃ b : GS, b.Ok x T ∧ Alg T (G.w[·]!) (b.c x 0) b.rt (b.ms x) ∧
    (∀ q < 40, ColOk T (fun j => G.w[T.PC + 64 * T.NB * q + j]!) (G.p q) (b.ms x 1) (b.ms x 6) (b.cs (i.pl T)[q]!)) ∧
    (i.pair → ∃ a : AS, a.Ok b.pc x ∧ let W := fl.x.ap.words x.as x.m x.g i.ac
      ApAlg (W.a2[·]!) W.p5 (a.rt b.pc) (a.ms x 1) (a.ms x 2) fun q => a.cs (apPlaces (i.ac.drop 1232))[q]!)
/-- Made, with the strings named. -/
def MadeBy (fl : Files Lib) (i : Item) (b : GS) (a : AS) : Prop := let T := fl.tb; let G := T.gw T.pre i; let x := i.st
  (T.okW i ∧ i.Ok T.nco ∧ ∀ q < 40, (i.pl T)[q]! < 2 ^ 16) ∧ b.Ok x T ∧ Alg T (G.w[·]!) (b.c x 0) b.rt (b.ms x) ∧
    (∀ q < 40, ColOk T (fun j => G.w[T.PC + 64 * T.NB * q + j]!) (G.p q) (b.ms x 1) (b.ms x 6) (b.cs (i.pl T)[q]!)) ∧
    (i.pair → a.Ok b.pc x ∧ let W := fl.x.ap.words x.as x.m x.g i.ac
      ApAlg (W.a2[·]!) W.p5 (a.rt b.pc) (a.ms x 1) (a.ms x 2) fun q => a.cs (apPlaces (i.ac.drop 1232))[q]!)
theorem MadeBy.made {fl i b a} (h : MadeBy fl i b a) : Made fl i := ⟨h.1, b, h.2.1, h.2.2.1, h.2.2.2.1, fun p => ⟨a, h.2.2.2.2 p⟩⟩
/-- What the honest prover of an item needs of rows, ports and keys. -/
structure Needs (fl : Files Lib) (x : Stmt) (bit : ℕ → ℕ → ℕ → Bool) (po : ℕ) (z k : Str) : Prop where
  off : ∀ j b i, j < 56 ∨ 56 + fl.tb.g.size ≤ j → bit j b i = false
  wit : ∀ o : fl.tb.Ok, (Tables.inner x po o).Wit fun j b => nvP 1624 fun i => b2 (bit j b i)
  lt : po < 2 ^ 14464 ∧ (x.p ≠ 1 → po / 2 ^ 1024 % 2 ^ 1024 = 0)
  tie : Tie (fun _ => True) x (portsOf po)
  pc : le 112 (po / 2 ^ 13568) = lk fl.x.ap.hm k (vk z) ∧ z.length = 32 ∧ k.length = 32
variable (Full : Files Lib → Prop)
/-- Made strings give calls on which the rows of the pair program vanish. -/
def ProgDone : Prop := ∀ fl i, Full fl → i.pair → Made fl i → ∃ In, SealFront.Item0 fl.W fl.x.pair i In 0
end ByteValidator
