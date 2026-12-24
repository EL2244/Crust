import FeeChannel.LightReader
/-! MODEL: a wallet's facts and a lookup with void and over, abstractly. -/
namespace LedgerRules.LookupSessions
open List
/-- a reply to one Look round: for each need its places (rank of the row in chain order, number of the entry, tag of the last stage) -/
abbrev Pl := Nat × Nat × Nat
inductive Rep (Q : Type) | void | over | out (f : Q → List Pl)
/-- over: the round is run again at 2t. The wallet gives up after n replies; ask takes one more than the number of needs, which a true lookup never exhausts (again_some). -/
def again (look : Nat → Rep Q) : Nat → Nat → Option (Q → List Pl)
  | 0, _ => none
  | n + 1, t => match look t with | .void => none | .over => again look n (2 * t) | .out f => some f
/-- blocks lo .. hi - 1 -/
abbrev Tab := Nat × Nat
/-- I facts, R rows, K keys, V words, N names; name b r n: Index files entry r of b under n. lazy facts are tried on own rows: those marked, or hit by a fact that opens.
    pg: places a page; t0: first t; tag, pass: the last stage of Nm; off: tests switched off (mutants) -/
structure Sy (I R K V N : Type) extends LightReaderBox.Sys I R K where
  word : K → Nat → V
  filed : R → List V
  ents : R → List Nat
  name : R → Nat → N → Bool
  seed : R → Nat → List I
  marks : R → Nat → Bool
  (lazy opens : I → Bool)
  (pg t0 : Nat)
  tag : Tab → R → Nat → Nat
  pass : Tab → N → Nat → Bool
  off : Nat → Bool := fun _ => false
/-- what was met, with ALL its rows: row b of rank i, read for an entry or a word; or a fact from outside (a mint) -/
inductive Job (I R V : Type) | row (i : Nat) (b : R) (w : Nat ⊕ V) | ext (x : I)
  deriving DecidableEq
/-- needs: (name, page) on Nm, a word on Wd -/
abbrev Need (V N : Type) := N × Nat ⊕ V
/-- servers of one session, by turn: Look (table, needs, t); Get (all rows of a job, under paths; none = void); the mint rule -/
structure Srv (I R V N : Type) where
  look : Nat → Tab → List (Need V N) → Nat → Rep (Need V N)
  get : Nat → Nat × (Nat ⊕ V) → Option R
  ext : Option (List I)
/-- The public description of one name step. It uses headers up to h and ends at height b. Rows whose rank satisfies ra are skipped. tabs are its tables, and names gives the tags to ask in each. -/
structure Job.Unit (N : Type) where
  (h b : Nat)
  ra : Nat → Bool
  tabs : List Tab
  names : Tab → List N
variable {I R K V N : Type} [DecidableEq I] [DecidableEq V] [DecidableEq N] (Y : Sy I R K V N)
namespace Sy
def jh : Job I R V → Nat | .row _ b _ => Y.ht b | .ext x => Y.t x
def wd (x : I) (h : Nat) : V := Y.word (Y.key x) (h / Y.E)
def tried (S : List I) (b : R) : List I := (S.filter fun x => Y.lazy x && Y.hit x b).flatMap (Y.next · b)
def gives (S : List I) : Job I R V → List I
  | .row _ b (.inl r) => Y.seed b r ++ if Y.marks b r then Y.tried S b else []
  | .row _ b (.inr v) => let l := S.filter fun x => Y.wd x (Y.ht b) == v && Y.hit x b
    l.flatMap (Y.next · b) ++ if l.any Y.opens then Y.tried S b else []
  | .ext x => [x]
/-- facts below height n, folded by height: a hit counts only above its key's birth -/
def close (met : List (Job I R V)) : Nat → List I
  | 0 => []
  | n + 1 => let S := close met n; S ++ ((met.filter (Y.jh · == n)).flatMap (Y.gives S)).eraseDups
variable (s : Srv I R V N) (b : Nat) (ra : Nat → Bool) (met : List (Job I R V))
/-- no job: the row lies outside the unit (by its rank), or was met by place below b -/
def has (w : Nat × (Nat ⊕ V)) : Bool := ra w.1 || met.any fun | .row i r u => (Y.off 1 || Y.ht r < b) && i == w.1 && (Y.off 2 || decide (u = w.2)) | _ => false
/-- a key is asked only under salts above its birth -/
def words (xs : List I) (T : Tab) : List (Need V N) := (xs.filter fun x => Y.t x + 1 < T.2 && Y.lim x (T.1 / Y.E)).map fun x => .inr (Y.wd x T.1)
def fits (r : R) : Nat ⊕ V → Bool | .inl _ => true | .inr v => Y.off 4 || (Y.filed r).contains v
def ask (n : Nat) (r : Tab × List (Need V N)) : Option (List (Tab × Need V N × List Pl)) :=
  (again (s.look n r.1 r.2) (r.2.length + 1) Y.t0).map fun f => r.2.map fun q => (r.1, q, f q)
def wants (y : Tab × Need V N × List Pl) : List (Nat × (Nat ⊕ V)) := match y.2.1 with
  | .inl q => (y.2.2.filter (Y.pass y.1 q.1 ·.2.2)).map fun p => (p.1, .inl p.2.1)
  | .inr v => y.2.2.map fun p => (p.1, .inr v)
def more : Tab × Need V N × List Pl → Option (Tab × N × Nat)
  | (T, .inl q, l) => if !Y.off 6 && l.length == Y.pg then some (T, q.1, q.2 + 1) else none
  | _ => none
/-- Index: a total function of any rows -/
def rowsT (bs : List R) (T : Tab) : List (R × Nat) := bs.zipIdx.filter fun y => T.1 ≤ Y.ht y.1 && Y.ht y.1 < T.2
def plc (bs : List R) (T : Tab) (nm : N) : List Pl := (Y.rowsT bs T).flatMap fun y => ((Y.ents y.1).filter (Y.name y.1 · nm)).map fun r => (y.2, r, Y.tag T y.1 r)
def cont (bs : List R) (T : Tab) : Need V N → List Pl
  | .inl q => ((Y.plc bs T q.1).drop (Y.pg * q.2)).take Y.pg
  | .inr v => (((Y.rowsT bs T).reverse.find? fun y => (Y.filed y.1).contains v).map (·.2, 0, 0)).toList      -- one place; the last, if a word recurs
/-- F_LK on rows bs; vd: the rounds that the adversary voids -/
def ideal (bs : List R) (ex : List I) (vd : Nat → Tab → Nat → Bool := fun _ _ _ => false) (vg : Nat → Nat → Bool := fun _ _ => false) : Srv I R V N where
  look n T S t := if vd n T t then .void else if t < S.countP (Y.cont bs T · != []) then .over else .out (Y.cont bs T)
  get n w := if vg n w.1 then none else bs[w.1]?
  ext := some ex
end Sy
end LedgerRules.LookupSessions
