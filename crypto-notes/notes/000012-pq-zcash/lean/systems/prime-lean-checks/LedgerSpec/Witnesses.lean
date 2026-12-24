import LedgerSpec.SyncStale
import LedgerSpec.NonEmptyClauses
import LedgerSpec.PrunedValidator
/-! Runs that meet the hypotheses of the conditional claims, with no break in their logs. Met and Cashed do this for Safe, the payments of Live, and Coined. -/
namespace PrimeDesign
variable (c : Cfg)
/-- Free: a chain with stamps, on which a coin is made and spent. -/
def Replayed : Prop := ∃ E acc bs D v got iss s,
  let L := (forget c (histFile c) acc bs).log E ++ (stamps c (histFile c) D).log E ++ (coins iss bs []).log E
  (forget c (histFile c) acc bs).run E = some v ∧ (stamps c (histFile c) D).run E = some got ∧ v.owed ⊆ got ∧ (coins iss bs []).run E = some s ∧
  ¬ Pair E L ∧ ¬ Slip L ∧ v.owed ≠ [] ∧ ∃ k ∈ s.1.2, k ∉ s.1.1
/-- Stands: the node has undone a block (k < d) and has dropped the records of m blocks or more; a named note is spent on its chain. -/
def Stood (m : Nat) : Prop := ∃ E acc d bs k n D N q iss r,
  let K := (forget c (histFile c) acc bs).log E ++ (stamps c (histFile c) D).log E ++ (coins iss bs []).log E; let L := (world c (histFile c) acc bs D N).log E
  PrunedValidator.Reach c acc d E bs k n ∧ (world c (histFile c) acc [] D N).run E = some q ∧
  (∀ v ∈ (forget c (histFile c) acc bs).run E, v.owed ⊆ q.got) ∧ ((coins iss bs []).run E).isSome ∧ ¬ Pair E K ∧ ¬ Slip K ∧ ¬ Pair E L ∧ ¬ Slip L ∧
  k < d ∧ d < bs.length ∧ n.log.length + m ≤ bs.length + 1 ∧
  (world c (histFile c) acc bs D N).run E = some r ∧ ¬ Forge L r N.safe ∧ ∃ x ∈ r.looks, 0 < x.o.v ∧ ∃ b ∈ r.ch.bodies, x.hit b.2
/-- Keys: a note is made before the height t at which the key changes, and spent after it. -/
def Rekeyed : Prop := ∃ E br acc bs, ∃ Ds : List (Dag (histFile c)), ∃ N r ow got t, let sch := fun h => (if h < t then 0 else 1, 0)
  let L := (world c (histFile c) all bs [] N).log E ++ (Ds.mapM (stamps c _)).log E
  (later c (histFile c) sch br acc bs).run E = some ow ∧ (Ds.mapM (stamps c _)).run E = some got ∧ (world c (histFile c) all bs [] N).run E = some r ∧
  (∀ s ∈ ow, s.2 ∈ got.getD s.1 []) ∧ ¬ Pair E L ∧ ¬ Slip L ∧ ¬ Forge L r N.safe ∧
  ∃ x ∈ r.looks, 0 < x.o.v ∧ (∃ b ∈ r.ch.bodies, b.1 < t ∧ x.cm ∈ b.2.words) ∧ ∃ b ∈ r.ch.bodies, t ≤ b.1 ∧ x.hit b.2
/-- Ready: a note is owned, and its sweep reaches the test of the signature, so the new commitment is not on chain. -/
def Sweepable : Prop := ∃ E bs v s j o e0 R r fee fm em sg,
  let p := owned c (histFile c) v s j o e0 R; let q := sweep c (histFile c) v s j o e0 R r fee fm em sg
  (validate c (histFile c) all bs).run E = some v ∧ (∀ m, E.vf s.alg s.key.1 m (sg m)) ∧
  (1 ≤ fee ∧ fee ≤ fm ∧ fm ≤ o.v ∧ c.ep v.ch.len ≤ em ∧ em < 2 ^ 64) ∧ p.run E = some () ∧ ¬ Pair E (p.log E ++ q.log E) ∧ ∃ m, .sig s.alg s.key.1 m ∈ q.log E
/-- Synced: a note of value is three epochs old and unspent. -/
def Dormant : Prop := ∃ E bs v R x, (validate c (histFile c) all bs).run E = some v ∧ (stale c v R x).run E = some () ∧ 0 < x.o.v ∧
  ¬ Pair E ((validate c (histFile c) all bs).log E ++ (stale c v R x).log E)
/-- Live, on merging and packing: two stamps on different words, all of them kept; two bundles under one stamp. -/
def Merged : Prop := ∃ E bs v D e p q k u, let L := (validate c (histFile c) all bs).log E
  (validate c (histFile c) all bs).run E = some v ∧ (two c v D e p q k).run E = some () ∧ p.2.2 ≠ [] ∧ q.2.2 ≠ [] ∧ k.Perm (p.2.2 ++ q.2.2) ∧
  ¬ Pair E (L ++ (two c v D e p q k).log E) ∧ (pile c v [u]).run E = some () ∧ u.on.length = 2 ∧ ¬ Pair E (L ++ (pile c v [u]).log E)
/-- Sweeps: a whole request with a spend, an output and an input; a joint one with a foreign output and a foreign spend. These tests make no call. -/
def Asked : Prop := ∃ E s G x, (∀ r, ∃ y ∈ G.items, y.role = r) ∧ x.ins ≠ [] ∧ 
  (∃ fee, (mine s G x fee).run E = some () ∧ (mine s G x fee).log E = []) ∧
  ∃ seen far, seen ≠ [] ∧ far ≠ [] ∧ (part s G x seen far).run E = some () ∧ (part s G x seen far).log E = []
def Witnessed : Prop := Met .real histFile ∧ Cashed .real ∧ Replayed .real ∧ Stood .real 0 ∧ Stood { Cfg.toy with X := true } 2 ∧ Rekeyed .real ∧
  Sweepable .real ∧ Dormant .real ∧ Merged .real ∧ Asked
end PrimeDesign
