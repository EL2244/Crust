import LedgerSpec.Consensus
/-! The device: seed only, one press, one group. All but the seed comes from a host that may lie. -/
namespace PrimeDesign
/-- What a seed gives: scheme, spend key with its upgrade word, viewing root, transparent keys (one account; a seed with more is several of these). -/
structure Seed where (alg : Nat) (key : Str × W) (vr : W) (tks : List (Nat × Str))
def Seed.acct (s : Seed) : Acct := ⟨s.alg, 1, [s.key], s.vr⟩
inductive Role | spend | out | fee deriving DecidableEq
/-- A note of the group; own is the index of the account's address that it pays, if the host claims one; theta and k are ANY words;
em, fm: the fee note's bound and cap. A new note's psi is not read. -/
structure Item where (role : Role) (o : Note) (own : Option W) (theta k : W) (em fm : Nat) deriving DecidableEq
/-- ins: ids of own transparent inputs. -/
structure Group where (acct : Acct) (items : List Item) (ins : List W) deriving DecidableEq
def Eff.pick (x : Eff) (ids : List W) : List TIn := x.ins.filter (·.id ∈ ids)
/-- The word of item y; fcw alone hashes the ids. -/
def Group.link (G : Group) (y : Item) : Pg Link := do
  need (y.o.v ≤ MAX ∧ (y.role = .spend → y.own ≠ none) ∧ (y.role = .fee → y.own = none → y.o.v = y.fm))
  let ak ← y.own.toList.mapM fun j => do let q ← G.acct.addr j; need (q.2.2 = y.o.pk); pure q.1
  let au ← if y.role = .spend then pure (ak.headD 0) else do h .ak [← G.acct.avk, ← h .be (y.k :: if y.role = .fee then G.ins else [])]
  if y.role = .fee then do pure (true, ← y.o.fcw au y.em y.fm) else do pure (false, ← Act.rk ⟨y.role = .spend, y.o, y.theta, au⟩)
def Eff.links (x : Eff) : List Link := if x.on then (true, x.fcw) :: x.rks.map (false, ·) else []
/-- The message on which account a approves the words l, chained on c0, in x. -/
def approval (a : Acct) (x : Eff) (c0 : W) (l : List Link) : Pg W := do h .msg [← x.m, ← links c0 l, ← a.avk]
/-- A foreign spend opened to (theta, cm, ak) = (a, b, au), or a foreign fcw to (pk, rcm, au), worth, cap and bound. -/
structure Far where (fee : Bool) (a b au : W) (w fm em : Nat)
def Far.link (y : Far) : Pg Link := do
  need (y.fee → y.fm ≤ y.w ∧ y.w ≤ MAX ∧ y.em < 2 ^ 64)
  pure (y.fee, ← if y.fee then do h .fcw [← h .fm [num y.w, ← h .fb [y.a, y.b], num y.em, num y.fm], y.au] else rkIn y.a y.b y.au)
/-- A press: seed, mode, the group, the effecting data, foreign words that the host opened; the group's words; what was signed (scheme, key, message). -/
structure Shown where
  (seed : Seed) (whole : Bool) (grp : Group) (eff : Eff) (seen : List (Act × W)) (far : List (Far × Link)) (words : List Link) (signed : List (Nat × Str × W))
/-- A roster other than the seed's own account is the host's copy: the user compares its avk (outside). Mode whole refuses
foreign words; who sets the mode is outside. Foreign inputs (shown) need a bundle. -/
def press (s : Seed) (whole : Bool) (G : Group) (x : Eff) (seen : List Act) (far : List Far := []) : Pg Shown := do
  need (G.acct.alg = s.alg ∧ s.key ∈ G.acct.ks ∧ (∀ i ∈ x.pick G.ins, (i.alg, i.key) ∈ s.tks) ∧
    G.ins ⊆ x.ins.map (·.id) ∧ (∀ y ∈ seen, y.spend = false) ∧
    (G.ins ≠ [] → G.acct = s.acct ∧ (x.on → ∃ y ∈ G.items, y.role = .fee)))
  let ws ← G.items.mapM G.link; let fs ← seen.mapM (·.rk); let gs ← far.mapM (·.link); let l := ws ++ fs.map (false, ·) ++ gs
  need (l.Nodup ∧ l ⊆ x.links ∧ (whole → x.links ⊆ ws) ∧ (x.on ∨ x.pick G.ins = x.ins))
  let m ← x.m; let M ← approval G.acct x (← h .c0 []) ws
  pure ⟨s, whole, G, x, seen.zip fs, far.zip gs, ws, (s.alg, s.key.1, M) :: (← (x.pick G.ins).mapM fun i => do pure (i.alg, i.key, ← h .tsig [m, i.id]))⟩
/-- The sums on the screen, beside avk, payees, counts, expiry and em. out is all that leaves if the fee reaches its cap;
rest is the part of it that no payee, transparent output (shown only with fcw or with no bundle) or cap explains; only an own fee note may be
worth more than its cap, and that part is kept (a default of 0 is not enforced). -/
def Item.kept (y : Item) : Nat := if y.own = none then 0 else match y.role with | .spend => 0 | .out => y.o.v | .fee => y.o.v - y.fm
def Group.out (G : Group) (x : Eff) : Int :=
  (((G.items.filter (·.role = .spend)).map (·.o.v)).sum : Nat) + (((x.pick G.ins).map (·.amt)).sum : Nat) - ((G.items.map (·.kept)).sum : Nat)
def Group.rest (G : Group) (x : Eff) : Int := G.out x - (((G.items.filter (·.role ≠ .spend)).map fun y => y.o.v - y.kept).sum : Nat) -
  if x.on → ∃ y ∈ G.items, y.role = .fee then ((x.outs.map (·.2)).sum : Nat) else 0
end PrimeDesign
