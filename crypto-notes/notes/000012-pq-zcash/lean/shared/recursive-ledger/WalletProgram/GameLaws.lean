import WalletProgram.ShellAdapter
import HostLayer.ShellParts
import WalletProgram.RunUniverse
/-! What the games need of node, instance and device. Laws speak of a universe U (what a run touches); off a clash they hold of it. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore LedgerRules.HushGames
variable {N : Net} {E : ConsentProgram.Env} (L : Link N E)
/-- proof-side readings -/
structure Read where
  (ks : E.K → List N.Key) (blk : Cfg N → Chain N → N.Blk → E.B) (anc : N.Blk → E.I)
variable (S : Read (N := N) (E := E)) {L} (U : Univ L.prog)
def _root_.LedgerRules.HushGames.Univ.host (g : Cfg N) (k : E.K) : Prop := ∃ h : Host L g, U.st ⟨g, h⟩ ∧ (∃ c ∈ h.s.core, c.k = k) ∧ ((∃ l, (L.fn g).keys1 l = some k) ∨ ∃ r, k = (L.fn g).keysR r)
def _root_.LedgerRules.HushGames.Univ.plan (k : E.K) (p : E.P) : Prop := ∃ g, ∃ h : Host L g, U.st ⟨g, h⟩ ∧ (∃ c ∈ h.s.core, c.k = k) ∧ (∃ q ∈ h.s.pend, q.plan = p) ∧
  ∃ g a ch x ins pl co, (L.fn g).build a k ch x ins pl co = some p
def _root_.LedgerRules.HushGames.Univ.raw (x : E.Hx) (b : E.Raw) : Prop := (∃ f bs t, U.msg (.blocks f bs t) ∧ (x, b) ∈ bs) ∨
  ∃ g, ∃ h : Host L g, U.st ⟨g, h⟩ ∧ ∃ t m f z, (∀ y ∈ m, U.msg (.eng y.2)) ∧ (f, x, b, z) ∈ (L.lane h.e t m).2.2
variable (L)
def chOf (g : Cfg N) : Chain N → Ch (L.env g).sys | [] => [] | b :: c => (⟨L.dn (N.id b), L.dn (tipOf c), S.anc b, N.time b⟩, S.blk g c b) :: chOf g c
def keptOf (g : Cfg N) (k : E.K) (c : Chain N) : Ch (L.env g).sys := if E.stream then thinCh (S := (L.env g).sys) k (E.thin k) (chOf L S g c) else chOf L S g c
def ids (k : E.K) (born : Nat) (a : N.I) (c : Chain N) : List (N.I × Nat) := ((S.ks k).filter (N.avk · == a)).flatMap fun y => (credit y born c).map fun e => (e.1.id, e.1.to.2.1)
/-- x is act i as the program reads it, or a bump of it -/
inductive Is (k : E.K) (i : Nat) (y : Pay N.I) (ln lg v : Bool) : E.Act → Prop
  | act {x} : L.act k i y ln lg v = some x → Is k i y ln lg v x
  | redo {x x' g a ch ins pl co p f} : Is k i y ln lg v x → (L.fn g).build a k ch x ins pl co = some p → E.redo p f = some x' → Is k i y ln lg v x'
  | same {x x' g a ch ins pl co p} : Is k i y ln lg v x → Is k i y ln lg v x' → (L.fn g).build a k ch x ins pl co = some p → Is k i y ln lg v (E.same p x')
/-- the birthday duty: nothing of these keys lies below it -/
def Born (g : Cfg N) (k : E.K) : Chain N → Prop
  | [] => True | b :: c => Born g k c ∧ (c.length < g.born → ∀ y ∈ S.ks k, ∀ x ∈ N.txs b, N.made y c b x = [])
/-- words, headers, blocks, the reader -/
structure LawC : Prop where
  (du : ∀ x, L.dn (L.up x) = x) (ud : ∀ x, L.up (L.dn x) = x) (gen : L.up E.gen = N.gen) (aid : ∀ {i a}, U.act i a → L.unaid (L.aid i) = i)
  (fin : E.fin = N.fin) (gap : E.gap ≤ 1000 * N.gap) (accts : E.accts = N.accts)
  work : ∀ e hs sg pf h, E.work (L.ora e hs sg pf) h = hs.contains (L.hx h)
  hd : ∀ {b c h x}, U.ch (b :: c) → U.raw h x → L.hx h = N.hdr b → E.hd h = (L.dn (N.id b), L.dn (tipOf c), S.anc b, N.time b)
  read : ∀ {g k b c h x B}, U.host g k → U.ch (b :: c) → U.raw h x → L.hx h = N.hdr b → (L.fn g).read h x ((keptOf L S g k c).map (·.2)) = some B → B = S.blk g c b
  kid : ∀ {g g' k k'}, U.host g k → U.host g' k' → L.kid k = L.kid k' → k = k'
  thin : ∀ {g k c}, E.stream = true → U.host g k → U.ch c → Thin (S := (L.env g).sys) k (E.thin k) ∧ Late (S := (L.env g).sys) k (chOf L S g c)
  held : ∀ {g k c}, U.host g k → U.ch c → Born S g k c → c ≠ [] → let l := ((viewOf (S := (L.env g).sys) k (chOf L S g c)).held.map (·.x))
    ((L.held k l).map (·.1)).Perm ((S.ks k).map N.avk) ∧ ∀ y ∈ L.held k l, sub (ids S k g.born y.1 c) y.2 = true ∧ sub y.2 (ids S k 0 y.1 c) = true
  sent : ∀ {g k c}, U.host g k → U.ch c → Born S g k c → let l := L.sent k ((keptOf L S g k c).map (·.2)); (∀ y ∈ S.ks k, spentBy y g.born c ⊆ l) ∧ ∀ x ∈ l, ∃ y ∈ S.ks k, x ∈ spentBy y 0 c
  txid : ∀ {g k c p}, U.host g k → U.ch c → Born S g k c → U.plan k p → (∃ g' c', U.ch c' ∧ ∀ i ∈ E.ins p, ∃ z ∈ chOf L S g' c', ∃ n ∈ E.scan k z.2, E.nid n = i) → ((∃ y ∈ keptOf L S g k c, E.txid p ∈ E.txids y.2) → L.up (E.txid p) ∈ mined c) ∧ (L.up (E.txid p) ∈ mined (c.take (c.length - g.born)) → (∃ y ∈ keptOf L S g k c, E.txid p ∈ E.txids y.2))
/-- plans and forms -/
structure LawP (G : HushGames.Env N) : Prop where
  aid : ∀ {k i y ln lg v x}, Is L k i y ln lg v x → E.aid x = L.aid i ∧ (E.deleg x = true → v = true)
  about : ∀ a k p rd d, L.about (E.req a k p rd d) = L.up (E.txid p) ∧ L.ins (E.req a k p rd d) = (E.ins p).map L.up
  ins : ∀ {g a k ch x ins pl co p}, (L.fn g).build a k ch x ins pl co = some p → (E.ins p).Perm (ins.map E.nid) ∧ ins ≠ []
  fits : ∀ {g a k ch i y ln lg v x ins pl co p a' rd d u r z y' g'}, U.act i (.pay y ln lg v) → Is L k i y ln lg v.isSome x → (L.fn g').build a k ch x ins pl co = some p → U.plan k p →
    ((∃ R, (L.fn g).fit R d = true ∧ k = (L.fn g).keysR R) ∨ (∃ l, (L.fn g).keys1 l = some k ∧ ∀ e ∈ l, (L.fn g).cdAcct e = (L.fn g).cdAcct d → e = d) ∧ ∃ q s y, Drew U G u q s (.card d, y)) →
    (L.fn g).cdAcct d = E.acct p → Drew U G u (g.grp, .press r (E.req a' k p rd d)) z y' → ∃ s, z = .pay s 0 ∧ s.fits y = true ∧ (lg = false → s.till ≤ ch.length + N.life + 8) ∧
      ∀ l, (E.till p = 0 ∨ l ≤ E.till p) ∧ E.lives p l = true → l ≤ s.till
  form : ∀ {g a k ch p sg fee an f w}, (L.fn g).prove a k ch p sg fee an = some f → E.is w f = true →
    N.txid (N.tx (L.form w)) = L.up (E.txid p)
  lives : ∀ p l, E.lives p (l + 1) = true → E.lives p l = true
  /-- void and unmined: mined on no extension -/
  void : ∀ {g k c d} {q : E.Q}, U.host g k → U.plan k q.plan → U.ch (d ++ c) → (viewOf (S := (L.env g).sys) k (keptOf L S g k c)).void q = true →
    L.up (E.txid q.plan) ∈ mined (d ++ c) → L.up (E.txid q.plan) ∈ mined c
  meet : ∀ {k p p' c i}, U.plan k p → U.plan k p' → U.ch c → i ∈ E.ins p → i ∈ E.ins p' → L.up (E.txid p) ∈ mined c → L.up (E.txid p') ∈ mined c → E.txid p = E.txid p'
  rid : ∀ {g g' k} {h : Host L g} {h' : Host L g'}, U.st ⟨g, h⟩ → U.st ⟨g', h'⟩ → ∀ q ∈ h.s.pend, ∀ y ∈ h'.s.pend, (E.sys.rid q = E.sys.rid y → q.rid = y.rid ∧ E.txid q.plan = E.txid y.plan) ∧
    (U.plan k q.plan → U.plan k y.plan → E.txid q.plan = E.txid y.plan → (E.ins q.plan).Perm (E.ins y.plan))
/-- cards, rosters, keys -/
structure LawK (G : HushGames.Env N) : Prop where
  one : ∀ {b u e p sd l k}, G.seeds[p]? = some sd → (∀ d ∈ l, ∃ q s g, Drew U G p q s (.card d, g)) → (L.fn0 none b).keys1 l = some k → U.host ⟨none, b, u, e⟩ k → S.ks k = (List.range N.accts).map (N.one sd)
  many : ∀ g r, g.grp.isSome → S.ks ((L.fn g).keysR r) = [N.many (L.ro g.grp r)]
  fit : ∀ {g l t n r d p q s y}, g.grp = some (l, t, n) → (L.fn g).fit r d = true → Drew U G p q s (.card d, y) → U.host g ((L.fn g).keysR r) → let k := N.many (L.ro g.grp r); let J (q s) := s = Scr.enrol l (N.avk k) t n ∧ (L.prog.ros q).map N.many = some k
    J q s ∨ ∃ x ∈ L.tags q, (∀ sd ∈ G.seeds[p]?, x.2 = N.mac sd x.1) ∧ ∀ q s y, Drew0 U G p q s y → x.2 ∉ (L.tags q).map (·.2) → x.2 ∈ L.gave y.1 → J q s      -- new, or sealed
  free : ∀ {p q s y sd co}, Drew0 U G p q s y → G.seeds[p]? = some sd → ((L.dev sd q co).bind (N.read ·.1)) = some s
  kind : ∀ {p g x s y}, Drew U G p (g, x) s y → match x, s with
    | .one i, .one j a => i = j ∧ ∀ sd ∈ G.seeds[p]?, a = N.avk (N.one sd i) | .leaf, .part _ | .share _, .part _ | .enrol _, .enrol .. | .enrol _, .view _ | .shw .., .addr .. | .press .., .pay .. => True | _, _ => False
  addr : ∀ {p q a f s l y k}, Drew U G p q (.addr a f s l) y → Hon U G k → N.avk k = a → N.fpOf s = f ∧ N.owns k s = true
  shw : ∀ {g k a j x l tip co i z d p s y}, U.host g k → L.choice k a j = some x → E.addr k l tip x co = some (i, z) → (L.fn g).cdAcct d = i → (∃ q s y, Drew U G p q s (.card d, y)) →
    ((∃ R, (L.fn g).fit R d = true ∧ k = (L.fn g).keysR R) ∨ ∃ l, (L.fn g).keys1 l = some k ∧ ∀ e ∈ l, (L.fn g).cdAcct e = (L.fn g).cdAcct d → e = d) →
    Drew U G p (g.grp, .shw d z) s y → ∃ e f n, s = .addr a e f n ∧ N.cur l f = true
end LedgerRules.ConsentProgram
