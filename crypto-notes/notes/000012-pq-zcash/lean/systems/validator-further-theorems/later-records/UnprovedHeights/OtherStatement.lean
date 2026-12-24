import Validator.Statement
import Authority.AuthorityProofs.LedgerInterface
import ClearCoins.ClearCoins
/-! Code for heights A: what suffices; not shown least. The model and assumptions of the validator's statement hold. At heights A, picked with the files, lax tests no proof, nor the digest of
columns; a verifier that keeps lax's tests (floor on the stub bytes of the direct stage, range of R, step K, time by group) takes less.
Read apart: Stmt, Wit, Rel, Tie, Derived, Seat, RelSeat, lax. The hypothesis Held says that every transaction at heights A comes with its witnesses and approvals. Lean gives no extractor for them and no instance with a real proof system.
Held already excludes theft at heights A; the theorem adds the bounds on the whole chain. If one transaction at heights A lacks its witnesses, neither bound says anything at any height. Heights A lie below the stop, on stage-1 files that
pass; frame, timing and ledger tests stay; no node, no Late. -/
open Classical
namespace ByteValidator
/-- Each group at heights A has a witness of the statement's clauses on named strings; no seat is on a clean word. -/
def Claims.Held (c : Cfg) (N : Claims) (ch : Chain) (A : ℕ → Bool) (Clean : Str → Str → Prop) : Prop := ∀ z ∈ ch.txs, A z.1.t → ∀ g < (z.1.n + 1) / 2,
  ∃ x i q w s, Derived c x ch ⟨z.1, i, []⟩ g ∧ (x.id = z.2.id ∧ x.l = z.1.l) ∧ Tie (· ∈ N.strs) x q ∧ RelSeat c (· ∈ N.strs) (fun _ Y _ => ¬ Clean Y z.2.m) x q [] w s
variable (W : Warden) (lax : Cfg → (ℕ → Bool) × W.Files → Coin → Log → List Str → Option Report)
abbrev Warden.other : Warden := {W with Files := _, run := lax, hm f := W.hm f.2, keep f := W.keep f.2}
def Play.Held {W : Warden} {lax U T} (b : Prop) (P : Play (W.other lax).1 U) (ω : Tape T) : Prop := ∃ o R, P.Ends ω o R ∧ ∀ ch ∈ parse o.c o.bs,
  o.N.Held o.c ch o.files.1 fun Y m => b ∧ ∃ u, Y = P.Y u ∧ ∀ n, P.Marks ω n → n.u ≠ u ∨ n.m ≠ m
/-- lax takes what V takes, and any shorter columns 8-10 at all heights A. With no proof tested: Always, Even, coins under a signing key alone. Under Held: Bounds. -/
def Other : Prop := let O := W.other lax; (∀ c A f r g bs, (W.run c f r g bs ≠ none → lax c (A, f) r g bs ≠ none) ∧
    (lax c (A, f) r g bs ≠ none → (∀ us : List (List Str), us.Forall₂ (fun u' z => ∃ u ∈ cols z.1, u'.Forall₂ (·.length ≤ ·.length) u ∧
      ∀ j, A z.2 ∧ j ∈ [8, 9, 10] ∨ u'[j]? = u[j]?) bs.zipIdx → ∃ bs', bs'.map cols = us.map some ∧ lax c (A, f) r g bs' ≠ none) ∧
      ∀ ch ∈ parse c bs, ch.Even ∧ ∀ N : Claims, N.Fits → (∀ a ∈ N.accts, a.t = 0) → N.Grab c bs ch ⊥ →
      Pair nmf fun s => N.Clear c bs s ∨ N.Pub c ch s)) ∧ Reals O.1 ∧ Always O.1 ∧ Listed O.1 ∧
  ∀ U (X : World O U) M, 0 < X.N → X.Z.Tries M → let T : ℝ := X.T; let p := fun n => X.pr n fun P ω => P.Thf ω ∧ P.Held True ω
  (X.reruns 0 false ≤ T / 4 ∧ X.reruns 6 true ≤ 1025 * T) ∧ X.pr 0 (fun P ω => P.Broken ω ∧ P.Held False ω) ≤
    T / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 110 + T / (4 * X.N) + X.short 0 + X.wide 0 false ∧
  p 0 ≤ |p 1 - p 2| + 2 * X.pr 3 Play.Shade + |p 3 - p 4| + |p 5 - p 6| + M * U / 2 ^ 119 + T / 2 ^ 125 + 128 * (T + U + 1) ^ 2 / 2 ^ 256 +
    1 / 2 ^ 110 + 1025 * T / X.N + X.short 6 + X.wide 6 true
end ByteValidator
