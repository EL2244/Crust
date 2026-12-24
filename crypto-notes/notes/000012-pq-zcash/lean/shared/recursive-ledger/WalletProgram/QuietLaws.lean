import WalletProgram.OnceLaws
/-! What QUIET's clauses on requests, forms and jobs need beyond LawO. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore LedgerRules.HushGames
variable {N : Net} {E : ConsentProgram.Env} (L : Link N E) (S : Read (N := N) (E := E)) (U : Univ L.prog) (G : HushGames.Env N)
inductive Fee (p : E.P) : Nat → Prop
  | first {a k ch an} : Fee p (E.fee0 a k ch p an)
  | bump {f cs l s an y} : (f ≠ 0 → Fee p f) → E.retry p f cs l s an = .bump y → y ≠ 0 → Fee p y
/-- enough answers, each tested under true pairs B on a card of the account -/
def Sgd (B : N.I × N.I → Prop) (k : E.K) (p : E.P) (l : List (Nat × E.G)) : Prop := E.need k p ≤ l.length ∧ (l.map (·.1)).Nodup ∧ ∀ y ∈ l, ∃ e sg pf rd d g m, ∃ h : Host L g, (∀ z ∈ sg, B z) ∧ E.good (L.ora e [] sg pf) k p rd d y.2 = true ∧
  E.place d = y.1 ∧ U.st ⟨g, h⟩ ∧ (∃ c ∈ h.s.core, c.k = k) ∧ (m, d) ∈ h.s.cards ∧ (L.fn g).cdAcct d = E.acct p
/-- prove gave f on a true chain, under its anchor, on any advice -/
def Prv (k : E.K) (p : E.P) (sg : List (Nat × E.G)) (fee an : Nat) (f : E.F) : Prop := ∃ g a c, U.host g k ∧ U.ch c ∧ (L.fn g).prove a k ((keptOf L S g k c).map (·.2)) p sg fee an = some f
/-- bytes from the own prover, for a plan of which Z holds -/
def Wire (B : N.I × N.I → Prop) (k : E.K) (Z : E.P → Prop) (w : E.Wi) : Prop := ∃ (q : E.Q) (a f b rd co an : _), (L.make a k q f b rd co).1 = some w ∧ Z q.plan ∧ Prv L S U k q.plan q.sigs q.fee an f ∧ Sgd L U B k q.plan q.sigs ∧ Fee q.plan q.fee
structure LawQ : Prop where
  src : ∀ {g a k ch x ins pl co p}, (L.fn g).build a k ch x ins pl co = some p → E.acct p = E.src x
  most : ∀ {k i y ln lg v x g a ch ins pl co p}, Is L k i y ln lg v x → (L.fn g).build a k ch x ins pl co = some p → (E.ins p).length ≤ N.maxIn
  /-- any approved pages on the txid end no sooner than the plan -/
  ends : ∀ {k p u q z y l}, U.plan k p → Drew U G u q (.pay z 0) y → L.prog.about q = L.up (E.txid p) → Alive p l → l ≤ z.till
  /-- a txid that spends notes has one account -/
  own : ∀ {k i y lg v x g a ch ins pl co p k' i' y' ln' lg' v' x' g' a' ch' ins' pl' co' p'}, (∀ z ∈ S.ks k ++ S.ks k', Hon U G z) → Is L k i y false lg v x → (L.fn g).build a k ch x ins pl co = some p → U.plan k p → FndA L S U k p →
    Is L k' i' y' ln' lg' v' x' → (L.fn g').build a' k' ch' x' ins' pl' co' = some p' → U.plan k' p' → FndA L S U k' p' → E.txid p = E.txid p' → y.src = y'.src
/-- what leaves is relayed and valid in the next block, and spends the plan's inputs -/
def LawV (Z : E.P → Prop) : Prop := ∀ {B g k c w an f sg fee pv} {q : E.Q}, Z q.plan → U.host g k → (∀ z ∈ S.ks k, Hon U G z) → U.ch c → Born S g k c → U.plan k q.plan → FndA L S U k q.plan → (L.env g).known (c.length + 1) = true →
  (viewOf (S := (L.env g).sys) k (keptOf L S g k c)).due q = true → E.may q.plan q.first c.length an = true → E.leave c.length q.plan pv an = true → an ≠ 0 → (c.reverse[an - 1]?).map S.anc = some (E.anc f) →
  Prv L S U k q.plan sg fee an f → Sgd L U B k q.plan sg → E.is w f = true → Wire L S U B k (U.plan k) w → (∃ g s, ∃ h : Host L g, U.st ⟨g, h⟩ ∧ .send s (L.form w) ∈ h.out) →
  (∃ s, N.takes c (L.form w) = some s ∧ ∀ z ∈ s, B z ∨ ∀ sd ∈ G.seeds, N.mine sd (G.grps.map (·.label)) z.1 = false) ∧ (N.spends (L.form w)).Perm ((E.ins q.plan).map L.up)
end LedgerRules.ConsentProgram
