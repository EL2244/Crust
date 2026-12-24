import Authority.AuthorityProofs.Tree
import Authority.AuthorityProofs.ApprovalRounds
import Authority.AuthorityProofs.SealItem
import Authority.AuthorityProofs.LedgerInterface
/-! What the join takes from the rest of the proof; Spend follows from these. -/
open Classical
namespace ByteValidator
open _root_.ByteValidator.Core
/-- For one coin r of W: Parts, and more; the glue. -/
structure PartsGlue (W : Warden) (c : Cfg) (fl : W.Files) (r : Coin) extends Parts W.toValidator c fl r where
  aty : Str
  T : ApTab
  ap : ApI T (W.hm fl)
  knowKeep : ∀ (h : Hd) (f : ℕ → Str), Core.Safe mL (L.ok h.xs) (fun ms as => ∀ T : Finset ℕ,
    (∀ p ∈ T, p < 2 ^ 16 ∧ L.keep (L.ctx h.xs as) ms[0]! ms[5]! p (f p)) → mL < (U Ans).P (fun a => L.ok h.xs 6 a ∧ ∀ p ∈ L.places a, p ∈ T) → L.chk h ms as →
    ∀ Kn : Str → Prop, (∀ s, Spelled 0 (Rows W.toValidator T f) s → Kn s) →
    ∃ w s, RelSeat c Kn (fun k Y pc => pc = lk (W.hm fl) k Y) h.xs[h.j]! (L.ports h.c1) (pcOf h.c1 h.rt) w s) 6 [] []
  pl : ∀ s, (apPlaces s).length = 37 ∧ ∀ p, (p ∈ aplaces s ↔ p ∈ apPlaces s) ∧ (p ∈ apPlaces s → p < 2 ^ 10)
  apps : ∀ g bs, W.run c fl r g bs ≠ none → ∀ o ∈ W.apps c fl g bs, ∃ x a, CallFormat.Wf aty x ∧ apx g aty x = some a ∧ o = a.pub
  /-- g0 is the log before blocks were set. -/
  glueParse : ∀ g bs R, W.run c fl r g bs = some R → ∃ ch ys tx, ∃ os : List Oc, (parse c bs = some ch ∧ c.Ok ∧ Valid c ch ys ∧ txs c bs = some tx ∧ Signs c ys tx) ∧
    R.octets = os.map L.pub ∧ (∀ o ∈ os, L.Der so g o) ∧ (∀ y ∈ ys, ∀ x ∈ y.st, ∃ o ∈ os, x ∈ o.xs) ∧
    ∀ n g0, I n g0 → (∀ p, (g0 p).map (· 0) = (g p).map (· 0)) → (∀ p, ¬ p[0]! < 32 → g0 p = g p) → ∀ o ∈ os, ∀ j < o.xs.length,
      let S := Spelled 3 fun a => ∃ z ∈ R.seals, z.Read W.toValidator g a; let x := o.xs[j]!
      ∃ b : Body, ((L.pub o).Sp S j b ∧ L.chk ⟨o.bare, j, b.c1, b.rt⟩ (b.ms 6) o.six ∧
        (∀ p ∈ L.places (o.an 6), L.keep (L.ctx o.bare o.six) (b.m 1) (b.m 6) p (b.col p)) ∧ Tie S x (L.ports b.c1)) ∧
        (x.g < x.R → ∃ a, CallFormat.Wf aty x ∧ apx g aty x = some a ∧ a.pub ∈ W.apps c fl g bs ∧ ap.Shows S x.as x.m x.g a.ac (pcOf b.c1 b.rt))
/-- The hops that are proved: modes 0 to 1, 2 to 3, 4 to 5 (the last from a property of the device). -/
def Hop01 (W : Warden) : Prop := ∀ U (X : World W U), X.thf 0 ≤ X.thf 1 + 20 * (X.T + U + 1) ^ 2 / 2 ^ 256
def Hop23 (W : Warden) : Prop := ∀ U (X : World W U), X.thf 2 ≤ X.thf 3 + 2 * X.pr 3 Play.Shade + 20 * X.T ^ 2 / 2 ^ 256
def Hop45 (W : Warden) : Prop := ∀ U (X : World W U), X.thf 4 = X.thf 5
end ByteValidator
