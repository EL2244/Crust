import Acceptance.AcceptanceProofs.Made
/-! The strings of a group are made, with masks: only entry 55 and the tail of a column are 0. -/
namespace ByteValidator
structure GS.OkLens (b : GS) (x : Stmt) (T : Tables) : Prop where
  len : [b.key, b.po, b.pc].map List.length = [32, 1696, 112] ∧ (∀ i h, (b.sib i h).length = 64) ∧ ∀ i, b.no i < 2 ^ 32
  col : ∀ p, (b.col p).length = 32 + 2 * T.ns ∧ ∀ j < T.ns, j = 55 ∨ 56 + T.g.size ≤ j → sl (b.col p) (32 + 2 * j) 2 = zero 2
  m : ∀ i < 6, (b.m (i + 1)).length = 16 * [640, 316, 156, T.NP3, 1624 + T.DL, 876][i]!
  y1 : x.p ≠ 1 → sl b.po 128 128 = zero 128
  tie : Tie (fun _ => True) x (portsAt (b.c x 0))
  d : ∀ i < 7, sl x.stub (60 * i) 60 = (H (b.sh x i 3)).take 60
def MadeByStrings (fl : Files Lib) (i : Item) (b : GS) (a : AS) : Prop := let T := fl.tb; let G := T.gw T.pre i; let x := i.st
  (T.okW i ∧ i.Ok T.nco ∧ ∀ q < 40, (i.pl T)[q]! < 2 ^ 16) ∧ b.OkLens x T ∧ Alg T (G.w[·]!) (b.c x 0) b.rt (b.ms x) ∧
    (∀ q < 40, ColOk T (fun j => G.w[T.PC + 64 * T.NB * q + j]!) (G.p q) (b.ms x 1) (b.ms x 6) (b.cs (i.pl T)[q]!)) ∧
    (i.pair → a.Ok b.pc x ∧ let W := fl.x.ap.words x.as x.m x.g i.ac
      ApAlg (W.a2[·]!) W.p5 (a.rt b.pc) (a.ms x 1) (a.ms x 2) fun q => a.cs (apPlaces (i.ac.drop 1232))[q]!)
theorem MadeBy.two {fl i b a} (h : MadeBy fl i b a) : MadeByStrings fl i b a := let o := h.2.1
  ⟨h.1, ⟨o.len, fun p => ⟨(o.col p).1, fun j l u => (o.col p).2 j l (by omega)⟩, o.m, o.y1, o.tie, o.d⟩, h.2.2⟩
end ByteValidator
