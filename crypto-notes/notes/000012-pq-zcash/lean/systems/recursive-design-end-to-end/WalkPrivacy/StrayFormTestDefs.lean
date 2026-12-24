import WalkPrivacy.CallListDefs
import Ledger.ToyRuns
/-! Tests for stray_form on the toy ledger: definitions. -/
namespace WalkPrivacy.StrayFormTests
open PrunedLedger PrunedLedger.ToySizeRuns
def env (G : Hash ℕ) : Env 2 ℕ := envR S fun | .atom i => 1000 + i | .call t a => G t a
/-- record and wallets after pairs of moves, the newest first -/
def after (E : Env 2 ℕ) (s : Bool) : List (Pair 2) → Rec 2 × Hon 2 ℕ
  | [] => (.init (·.tx E.H), ⟨[], [], []⟩)
  | m :: l => let x := after E s l; let r := moveR P S E x.2 ⟨[], []⟩ (m.move s); (x.1.after m r.1, r.2.1)
/-- plan on the input 77, release it at fee 1, list a nullifier of the change, plan to spend the change -/
def moves : List (Pair 2) := [
  .plan fun s => (1, ⟨[(if s then 2 else 5, .change 0 1)], [], .word 8, 9, 2, 0, 0, [], 9, []⟩, .fresh 1),
  .list (fun s => (1, if s then 2 else 5, .change 0 1)) 0, .release 0 [] 0 1,
  .plan fun s => if s then (1, ⟨[], [(.addr 1 3, 30)], .addr 1 2, 10, 2, -40, 77, [4], 9, [9]⟩, .fresh 3)
    else (0, ⟨[], [(.addr 0 1, 30)], .addr 1 5, 10, 3, -40, 77, [4], 8, [9]⟩, .fresh 0)]
/-- the form of plan p on the chain ch, with the signing key r and its avk in place of the account's -/
def form (E : Env 2 ℕ) (s : Bool) (p : ℕ) (r : Entry 2 ℕ → ℕ) (ch : Chain) (fee : ℕ) : WForm :=
  let e := (after E s moves).2.plans.getD p ⟨0, ⟨[], [], 0, 0, 0, 0, 0, [], 0, []⟩, 0, id⟩
  pform P E.H S {E.K e.a with avk := S.pub (r e)} (r e) e.q e.z e.q.text ch ch.length fee
def own (E : Env 2 ℕ) (e : Entry 2 ℕ) : ℕ := sigKey E.H (E.sk e.a)
/-- all nullifiers collide -/
def HConst : Hash ℕ := fun t a => if t = .nf then 5 else H t a
/-- a stranger's payment -/
def strange (G : Hash ℕ) : WForm := let K := keys G S 3
  pform P G S K (sigKey G 3) ⟨[(0, ⟨(K.full G 0 .zero).pk G, 4, 1, 2⟩)], [], 8, 4, 0, 0, 0, [], 0, []⟩ 1 [] [] 0 0
/-- the premises of stray_form and the two ends, one by one -/
structure Case (E : Env 2 ℕ) (s : Bool) (W : WForm) (b v sg st brk forged : Prop) : Prop where
  reach : Reach P S s E (after E s moves).1 (after E s moves).2
  n1 : N1 P W.toForm
  b : (after E s moves).1.Admits ⟨[], []⟩ W.toForm ↔ b
  v : (∀ j < W.eff.c, VCell P E.H (W.inst P 0 j) (W.v j)) ↔ v
  sg : W.WitS P E.H S ↔ sg
  st : stray P s (host E) (after E s moves).2 (after E s moves).1 (fun x => (x.tri E.H).cm E.H) W.toForm ↔ st
  brk : (finder E.H (calls P (host E) (after E s moves).2 (after E s moves).1 s W)).isSome ↔ brk
  forged : (∃ a, ¬ NoForgery E.H S (signed P (host E) (after E s moves).2 (after E s moves).1) (E.K a).avk W) ↔ forged
end WalkPrivacy.StrayFormTests
