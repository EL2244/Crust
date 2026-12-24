import ShieldedLedger.ComposedChainExample
import ShieldedLedger.PrunedValidatorExamples
import ShieldedLedger.SingleRuleOff
namespace ShieldedLedgerModel
open Tm (z H)

/-! the composed validator never reads the set of filed nullifiers, nor the log of accepted transactions, which also holds that set -/
theorem ghost1 (E s e f g) : CoreOK rulesQT E {s with filed := f, acc := g} e ↔ CoreOK rulesQT E s e := by cases e <;> exact Iff.rfl
theorem ghost2 (P E s q x f g) : qstep P E {s with filed := f, acc := g} q x = qstep P E s q x := rfl
theorem ghost3 (E s e f g) :
    {apply {} E {s with filed := f, acc := g} e with filed := [], acc := []} = {apply {} E s e with filed := [], acc := []} := by
  cases e <;> rfl
/-- a test of freshness against the log does not depend on filed, and still reads the full set: both fields have to be erased -/
theorem log_holds_set {E s} (h : Reach {} E s) : ({s with filed := []} : Led).acc.flatMap (·.2.2.nfs) = s.filed := (linv h).log.symm

/-! supply with its one extra hypothesis, on the transparent counter ext -/
def XIn (s : Led) : Evt → Prop
  | .tx tx => (tx.xin : Int) ≤ s.ext
  | .transparent xin _ => (xin : Int) ≤ s.ext
  | _ => True
inductive XReach (P : Params) (E : Env) : Led × QS → Prop
  | init : XReach P E ({}, QS.init)
  | step {s q q'} (x : QEvt) : XReach P E (s, q) → CoreOK rulesQT E s x.e → XIn s x.e → qstep P E s q x = some q' →
      XReach P E (apply {} E s x.e, q')
theorem xreach {P E s} (h : XReach P E s) : QReach P E s ∧ 0 ≤ s.1.ext := by
  induction h with
  | init => exact ⟨.refl _, Int.le_refl _⟩
  | @step s _ _ x _ hc hx hq ih =>
    refine ⟨.step x ih.1 hc hq, ?_⟩
    have : 0 ≤ s.ext := ih.2
    obtain ⟨e, _, _⟩ := x
    cases e <;> simp only [apply, XIn, Tx.pub] at hx ⊢ <;> omega
/-- every account of value is >= 0 and they sum to the subsidies -/
theorem total_supply {P E s} (hP : P.ok) (h : XReach P E s) :
    0 ≤ s.1.ext ∧ 0 ≤ s.1.burnt ∧ 0 ≤ s.1.bburn ∧ 0 ≤ s.1.fees ∧
    ((s.1.unspent.map valOf).sum : Nat) + s.1.ext + s.1.burnt + s.1.bburn + s.1.fees
      = (((List.range s.1.ctx.length).map E.subsidy).sum : Nat) := by
  have r := refine hP (xreach h).1
  have b := burn_nonneg r
  exact ⟨(xreach h).2, b.2.1, b.2.2.1, b.2.2.2, issued_eq r ▸ no_inflation r⟩
/-! no truncation happens, and a leaf with an opening passes the opening rules -/
theorem cells_v {E P m} : ∀ (l : List Cell) i, CellsOK {} E P m i l → ∀ x ∈ actsOf l, x.v' < 2^51
  | [], _, _, _, hx => by simp [actsOf] at hx
  | c :: l, i, h, x, hx => by
    simp only [actsOf, List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl) | hx
    · exact h.1.2.2.2.1.2.2.1.2
    · exact h.1.2.2.2.2.1.2.2.1.2
    · exact cells_v l _ h.2.2 x hx
theorem mint_mu (t) : ∀ (l : List (Nat × Tm)) j, ∀ x ∈ mintLeaves {} t j l, ∃ m ∈ l, ∃ k, x = leafT m.2 1 m.1 t k
  | [], _, _, hx => by simp [mintLeaves] at hx
  | (mu, c) :: l, j, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨(mu, c), by simp, j, rfl⟩
    · obtain ⟨m, a, b⟩ := mint_mu t l _ x hx; exact ⟨m, by simp [a], b⟩
theorem leaf_range {E s} (h : Reach {} E s) : ∀ l ∈ s.leaves,
    (∃ v rho rcm pk amt, l = leafT (cmT v rho rcm pk) 0 amt 0 0 ∧ amt ≤ v ∧ v < 2^51) ∨
    (∃ c mu t k, l = leafT c 1 mu t k ∧ 0 < mu ∧ mu < 2^51) := by
  induction h with
  | refl => simp
  | @step s e _ hs ih =>
    intro l hl
    cases e with
    | transparent => exact ih l hl
    | close mints xout lay b cl =>
      rcases List.mem_append.1 hl with hl | hl
      · exact ih l hl
      · obtain ⟨m, a, k, e⟩ := mint_mu _ _ _ l hl
        exact .inr ⟨_, _, _, _, e, hs.1.2.1 m a⟩
    | tx tx =>
      rcases List.mem_append.1 hl with hl | hl
      · exact ih l hl
      · left
        have F := core_facts hs.1
        have V : ∀ x ∈ tx.acts, x.v' < 2^51 := cells_v _ _ hs.1.2.2.2.2
        obtain ⟨sc, T⟩ := F.tile
        have fee : tx.phi E (s.c tx.h).2 ≤ tx.acts[0]!.v' := Nat.le_trans T.fee.1 T.fee.2
        have L := F.loc
        simp only [Tx.cms] at hl
        generalize tx.acts = A at *
        cases A with
        | nil => simp [outLeaves] at hl
        | cons x A =>
          rcases List.mem_cons.1 hl with rfl | hl
          · exact ⟨_, _, _, _, _, congrArg (leafT · 0 _ 0 0) (L x (by simp)).cm, by simpa using fee, V x (by simp)⟩
          · obtain ⟨_, hc, rfl⟩ := List.mem_map.1 hl
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
            exact ⟨_, _, _, _, _, by rw [(L y (by simp [hy])).cm], Nat.zero_le _, V y (by simp [hy])⟩
/-- nf stays unfiled until an honest member logs a message on a transaction that shows it, under a scope that holds it -/
theorem stays_unspent' {E s} (h : Reach {} E s) (W : Acct E) (hon : W.leaked.length < W.t) {g} {o : Opening}
    (ho : W.owns g o) (quiet : ∀ k (tx : Tx) (sc : Sc) a, k ∉ W.leaked → sc.ok → W.log k (msgT (tx.sh E) sc) →
      sc.lo ≤ a → a ≤ sc.hi → tx.nfs[a]? ≠ some (o.nf g)) : o.nf g ∉ s.filed := fun hf => by
  obtain ⟨r, _, a, sc, e, a1, a2, a3, _, _, ap⟩ := no_burn h W ho hf
  obtain ⟨k, _, k2, k3⟩ := approved_one W hon ap
  exact quiet k _ sc a k2 a1 k3 a2 a3 e
end ShieldedLedgerModel

/-! examples -/
namespace ShieldedLedgerModel.SanityChains
open ShieldedLedgerModel Tm
-- amt = v dummy of a real proved cm does not burn it
def c0 := outNote p1.acts[0]! V 700
def pa : Plan := { acts := [ac v2 900 V s01' true sigV, ac c0 0 V s01' false none] }
theorem amt_eq_v : Holds {} (l1 ++ [(a 11, pa.msg s01')]) (funding ++ [p1.at 0] ++ wait 16 ++ [pa.at 16]) fun s => sound s && !spent c1 s && decide (c1.lam 7 ∈ s.unspent) := by decide +kernel
-- a mint copies a proved cm, or has a nonzero first word in cm
theorem mint_copy : Holds {} lClaim (funding ++ [p1.at 0, close [(4, c1.cm 7), (4, H .cm (n 1 ∥ n 9000 ∥ z))]] ++ wait 15 ++ [pClaim.at 16]) fun s => sound s && spent c1 s := by decide +kernel
-- output 0's nf depends on the version
theorem nf_version : (outNote p1.acts[0]! V 16).nf 7 ≠ (outNote p1.acts[0]! V 48).nf 7 := by decide +kernel
-- two versions of one txid
theorem two_versions : (play {} (env lAnchor) {} (funding ++ [pAnchor.at 0] ++ wait 8 ++ [pAnchor.at 8])).isNone = true := by decide +kernel
-- burn of a dummy by a viewer, with rule hiNeed off
def pb : Plan := { acts := [ac a1 700 A (sc 0 0 64 16) true sigA, ac (dummy V 1) 0 A (sc 1 1 64 0) true none] }
theorem dummy_block : Attack { hiNeed := false } [] (funding ++ [pb.at 0]) (spent (dummy V 1)) := by decide +kernel
-- xout with nX = 0
def pn : Plan := { xout := 600, acts := [ac a1 100 A r01 true sigA, ac (dummy A 2) 0 A r01 false none] }
theorem nx0 : Holds {} [] (funding ++ [pn.at 0]) sound := by decide +kernel
end ShieldedLedgerModel.SanityChains
