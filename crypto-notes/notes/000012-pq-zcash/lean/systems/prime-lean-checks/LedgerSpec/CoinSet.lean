import LedgerSpec.Completeness
/-! A coin set in place of the list of all input ids (ripeness, the exact coinbase and refusing a new id while held
only narrow it). LIMITS. A key is the whole opening of an owner word; vf checks its t signatures, off the log, so ONE safe
member's press is claimed, not t; a coinbase is an input that vf passes. iss is ANY bound on what a height adds (issuance). Not joined to
Live. Ids and Surplus fix ids and surplus. Transparent change counts as leaving. -/
namespace PrimeDesign
/-- id, owner, value. -/
abbrev Coin := W × W × Nat
def owner (k : Nat × Str) : Pg W := do need (k.1 < 256); h .ow [num k.1, ← h .kd (pack k.2)]
def Body.surplus (b : Body) : Int := amts b.eff.ins + b.eff.vb + b.fee - ((b.eff.outs.map (·.2)).sum : Nat)
/-- One block on (held, ever made; no test reads the second): inputs are distinct coins held before it, or its coinbase id within iss and surplus sums. -/
def take (iss : Nat → Nat) (s : List Coin × List Coin) (b : List Body × Nat) : Pg (List Coin × List Coin) := do
  let cb ← h .id [2, num b.2]; let is := b.1.flatMap (·.eff.ins)
  let ins ← (is.filter (·.id ≠ cb)).mapM fun i => do pure (i.id, ← owner (i.alg, i.key), i.amt)
  let new := (← b.1.mapM fun u => do let t ← u.eff.txid; u.eff.outs.zipIdx.mapM fun o => do pure (← h .id [1, t, num o.2], o.1)).flatten
  need (ins ⊆ s.1 ∧ (is.map (·.id)).Nodup ∧ (∀ k ∈ new, 0 < k.2.2) ∧
    amts (is.filter (·.id = cb)) ≤ iss b.2 + ((b.1.filter (·.eff.pick [cb] = [])).map (·.surplus)).sum)
  pure (s.1.filter (· ∉ ins) ++ new, s.2 ++ new)
def coins (iss : Nat → Nat) (bs : List Str) (safe : List (Nat × Str)) : Pg ((List Coin × List Coin) × List W) := do
  pure (← (bs.map fun s => ((parse s).getD []).map (·.body)).zipIdx.foldlM (take iss) ([], []), ← safe.mapM owner)
/-- No id is made twice, no held id was used; coins and pool stay within iss (take's tests, summed); a coin of a safe key leaves only by
a press that listed it at its true value. -/
def Coined (hist : Cfg → Hist) : Prop := ∀ c E acc bs D N r iss s ws, c.Ok → (world c (hist c) acc bs D N).run E = some r → Extracted r acc bs →
  (coins iss bs N.safe).run E = some (s, ws) → let L := (world c (hist c) acc bs D N).log E ++ (coins iss bs N.safe).log E
  Pair E L ∨ Slip L ∨ (s.2.map (·.1)).Nodup ∧ (∀ k ∈ s.1, ∀ b ∈ r.ch.all, b.2.eff.pick [k.1] = []) ∧
    ((s.1.map (·.2.2)).sum : Nat) + r.ch.pool ≤ (((List.range r.ch.len).map iss).sum : Nat) ∧ (Forge L r N.safe ∨
    ∀ k ∈ s.2, k.2.1 ∈ ws → k ∈ s.1 ∨ ∃ p ∈ r.shown, ∃ b ∈ r.ch.all, p.eff = b.2.eff ∧ ∃ i ∈ p.eff.pick p.grp.ins, (i.id, i.amt) = (k.1, k.2.2))
/-- A chain taken by the validator that forgets old inputs and by the coin set, an extractor handing over D for its stamps, is taken by validate:
so Safe applies (not Keys, nor Live on chains with no such D). Forgets: what validate takes, forget takes, to the same state. -/
def Free (hist : Cfg → Hist) : Prop := ∀ c E acc bs D v got iss, c.Ok → (forget c (hist c) acc bs).run E = some v → (stamps c _ D).run E = some got →
  (∀ s ∈ v.owed, ∀ t ∈ mined bs, ∀ z ∈ t.2.stamp, acc s.1 s.2 z.proof → s ∈ got) → ((coins iss bs []).run E).isSome →
  let L := (forget c (hist c) acc bs).log E ++ (stamps c (hist c) D).log E ++ (coins iss bs []).log E
  Pair E L ∨ Slip L ∨ ((validate c (hist c) acc bs).run E).isSome
def Forgets (hist : Cfg → Hist) : Prop := ∀ c E acc bs u, (validate c (hist c) acc bs).run E = some u →
  ∃ v ∈ (forget c (hist c) acc bs).run E, v.st = u.st ∧ v.owed = u.owed ∧ v.ch.pool = u.ch.pool
/-- Held coins and a coinbase within iss and surplus sums are taken, and all outputs are then held. -/
def Spends : Prop := ∀ E iss s (b : List Body × Nat), let is := b.1.flatMap (·.eff.ins); let cb := E.H (.id, [2, num b.2])
  (∀ u ∈ b.1, (u.eff.txid.run E).isSome ∧ ∀ o ∈ u.eff.outs, 0 < o.2) → (is.map (·.id)).Nodup →
  amts (is.filter (·.id = cb)) ≤ iss b.2 + ((b.1.filter (·.eff.pick [cb] = [])).map (·.surplus)).sum →
  (∀ i ∈ is, i.id = cb ∨ (i.id, E.H (.ow, [num i.alg, E.H (.kd, pack i.key)]), i.amt) ∈ s.1) →
  ∃ u ∈ (take iss s b).run E, b.1.flatMap (·.eff.outs) <:+ u.1.map (·.2)
/-- take reads neither order nor history; with distinct ids, dropping a block's new coins and restoring its inputs, from the block alone (ripe heights
apart), undoes it. -/
def Undo : Prop := ∀ E iss s (b : List Body × Nat) u, (take iss (s, []) b).run E = some u →
  (∀ s' e, s'.Perm s → ∃ v ∈ (take iss (s', e) b).run E, v.1.Perm u.1 ∧ v.2 = e ++ u.2) ∧ (((s ++ u.2).map (·.1)).Nodup →
    (u.1.filter (·.1 ∉ u.2.map (·.1)) ++ ((b.1.flatMap (·.eff.ins)).filter (·.id ≠ E.H (.id, [2, num b.2]))).map fun i =>
      (i.id, E.H (.ow, [num i.alg, E.H (.kd, pack i.key)]), i.amt)).Perm s)
/-- The coins made are the outputs mined, with owners and values; one leaves only as an input; ws are the safe keys' owner words. -/
def Owned : Prop := ∀ E iss bs safe s ws, (coins iss bs safe).run E = some (s, ws) →
  s.2.map (·.2) = (mined bs).flatMap (·.2.body.eff.outs) ∧ s.1 ⊆ s.2 ∧ (∀ k ∈ s.2, k ∈ s.1 ∨ ∃ t ∈ mined bs, t.2.body.eff.pick [k.1] ≠ []) ∧
  ws = safe.map fun k => E.H (.ow, [num k.1, E.H (.kd, pack k.2)])
end PrimeDesign
