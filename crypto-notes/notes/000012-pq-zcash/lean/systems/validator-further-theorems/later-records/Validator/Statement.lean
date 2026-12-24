import Mathlib.Tactic.DeriveFintype
import Validator.ValidatorProofs.Field
import Validator.ValidatorParts.Sig
/-! The game, the finder, the claim. The subsidy is the records' word, under the cap.
F has its instances Field and Fintype, on Prim's add and mul.
MODEL. Parties are classical: quantum queries to G are not covered. G is ideal; the code of V, node and device is fixed before it, nets and files may be made from its answers,
V's coins are drawn after the files that they test. Code that knew the real G, by a literal or by running its input as code, could meet
the claim and yet take anything: its literals and its uses of the log must be read. The claim is on the c given.
Collisions (pairs) of H exist by counting, so the claim is informative for programs, files and code that hold none as advice. Keys are uniform and never revealed.
TIME is not modelled. The claim bounds reruns and the finder's lists. A run costs the time of the program, V's (a program may clock
V, and on overrun output a block that does not parse), the WORST time of pass and keep at all places, of dev (code that searched
could plant a pair or fill a gap: their loops must be read), and the decodings below.
The pseudorandomness terms (gaps) stay in the bound: each is the advantage, at all requests or keys at once, of the program that runs the whole game (Authority/GapGames).
Modes 1, 2 and 3, 4 and Shade (a chance: advantage plus T²/2^480): H behind uniform 32-byte prefixes (tk; salts; key') that press reads
nowhere else. Modes 5, 6: AES-256 on three fixed blocks, under keys z read nowhere else, against uniform words (prp plus 3U/2^128).
A press logs (key, txid) and consents to all that it covers. LATER RULES are data for this code: pid, timing, c's caps, notice, matrix, approval and
seal entries stay; sizes, circuits that pass, prices, block caps (to 2^28 B), subsidy, dates are free; anyone may load them.
Late reads the last net and chain, prices and gaps world by world. After notice, under the caps (2^128: none), a later record may raise prices
and subsidy, shut routes, or fall to an undo below its word; 4,095 branches end new records.
Stops are in no name. A boot names any net, resets top, undoes any depth.
NOTICE IS WEAK. It counts blocks, which cost nothing here (0: none); nodes load by then or stall; undo takes δ off it, V tests no rest, so a record may start below the top. A stop's
word gives a date only; δ deep no load lifts it. Words lie in no root, txid or proof: a boot on relinked headers back-dates a record or lifts a
stop, all payments kept. From a word to its start payments replay between nodes that loaded and nodes that did not. That notice protects holders is unclaimed.
Kept speaks between moves; net and ALL files are held apart; compiled code may run out of stack or memory.
No clause here or in Thaws forces V to accept anything (see q_void and none_thaws). So these rest on tests: V and node take the prototype's nets, chains,
undos, late loads; notes, accounts, plans are the wallets'; press, mode 0, is the prototype's prover.
OUTSIDE: the bytes of the written design (these are the prototype's), the prototype's nodes, wallets and firmware, seeds, what a device tests and shows before it logs, other programs on z or tn, faults, timing, clear coins' owners and ripeness,
finding one's notes, hiding, moved timing, all from the stop on, bare payments,
fork choice, deeper undo, payments undone, two nodes on rival records. Any list of blocks counts. -/
open Finset Polynomial Classical
namespace ByteValidator
noncomputable section
example (a b : F) : let f : Field F := inferInstance; f.add a b = ⟨a.lo ^^^ b.lo, a.hi ^^^ b.hi⟩ ∧ f.mul a b = a.mul b ∧
  a * b = a.mul b := ⟨rfl, rfl, rfl⟩
instance wdFin (n : ℕ) : Fintype (Wd n) := inferInstanceAs (Fintype (List.Vector Byte n))
deriving instance Fintype for Req
instance : Fintype Luck := let _ : Fintype (Fin 3 → Ans) := inferInstance; set_option synthInstance.maxSize 999 in derive_fintype% _
def mean {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω
def Pr {Ω : Type} [Fintype Ω] (E : Ω → Prop) : ℝ := mean fun ω => if E ω then 1 else 0
/-! ## Decoding. Each object is the one solution of linear systems (Few). The page gives the decoders and their cost. -/
/-- The sum of β_i over the bits of n; X_I = Π s^i(X) over the bits of I, s = X² + X; Σ (coordinates φ I on β) X_I. -/
def sp (β : List F) (n : ℕ) : F := ∑ i ∈ range β.length, if n.testBit i then β.getD i 0 else 0
def nov (I : ℕ) : F[X] := ∏ i ∈ range 32, if I.testBit i then (fun p => p ^ 2 + p)^[i] X else 1
def poly (β : List F) (k : ℕ) (φ : ℕ → ℕ) : F[X] := ∑ I ∈ range k, C (sp β (φ I)) * nov I
/-- w is the polynomial part, mod M, of the one fraction P/D through the values u at the points x of S: a linear system. -/
def Frac (d : ℕ) (S : Finset ℕ) (x u : ℕ → F) (M w : F[X]) : Prop := ∃ (b : ℕ) (D P : F[X]), D ≠ 0 ∧ D.natDegree ≤ b ∧
  P.natDegree ≤ d + b ∧ d + 2 * b < #S ∧ (∀ q ∈ S, D.eval (x q) * u q = P.eval (x q)) ∧ w = P / D % M
def St.bit (a : St) (n : ℕ) : Bool := ubit a[n / 64]! (n % 64)
variable (V : Validator)
/-- Word r of a seal's column: bytes lie by planes, in runs of 16 words. -/
def Tree.word (z : Tree) (u : Str) (r : ℕ) : F := let j := r % 16; let e := min 16 (z.w - (r - j)) / 2 * 2
  sp V.tf (val ((List.range 16).map fun t =>
    u.getD (16 * (r - j) + t / 4 + if j < e then 4 * e * (t % 4) + 4 * j else 16 * e + 4 * (t % 4)) 0))
/-- φ is THE table of the first tree (word I of row r at k r + I), read from the last tree back: the table ψ of the next tree holds a polynomial p, four 32-bit coefficients a word; the rows of φ are the fractions through the columns that pass, given p there. U i: columns of tree i. -/
def Table : List Tree → (ℕ → ℕ → Str) → (ℕ → ℕ) → Prop
  | [], _, φ => φ = 0
  | z :: l, U, φ => let k := 2 ^ z.lm * z.H; z.n ≤ 2 ^ 26 ∧ z.w ≤ 64 ∧ (∀ J, φ J < if J < k * z.w then 2 ^ 128 else 1) ∧
    ∃ ψ, Table l (U <| · + 1) ψ ∧ let p := poly (V.tf.take 32) (k + 4 * 2 ^ z.lm + 8) fun c => ψ (c / 4) >>> (32 * (c % 4))
      ∀ r < z.w, Frac (k - 1) {q ∈ range z.n | V.pass z (p.eval (sp V.om q)) q (U 0 q)} (sp V.om) (fun q => z.word V (U 0 q) r)
        (nov (2 ^ z.lm) ^ z.H) (poly V.tf k fun I => φ (k * r + I))
/-- a is a state of the table: byte i of state 16 h + u is byte u of cell (h, i). -/
def Seal.Holds (z : Seal) (U : ℕ → ℕ → Str) (a : St) : Prop := z.trees.length ≤ 3 ∧ ∃ φ, Table V z.trees U φ ∧ ∃ t ∈ z.trees.head?,
  let k := 2 ^ t.lm * t.H; let hp := k / 2 ^ z.g; ∃ h < 2 ^ 17, ∃ u < 16, ∀ n < 1600, let m := 200 * (h / hp) + n / 8
    a.bit n = (φ (k * (m / 2 ^ z.g) + (2 ^ z.g * (h % hp) + m % 2 ^ z.g))).testBit (8 * u + n % 8)
/-- a is a bit row of a group, decoded from its columns U at the places S: row j is the symbol at byte 16 + 2j, and holds 64 bit rows. -/
def Rows (S : Set ℕ) (U : ℕ → Str) (a : St) : Prop := ∃ j < 2048, ∃ φ : ℕ → ℕ,
  Frac 6496 {p ∈ range (2 ^ 16) | p ∈ S} (sp V.wt) (fun p => sp V.ze (val (((U p).drop (16 + 2 * j)).take 2))) (nov 4 ^ 1624)
    (poly V.ze 6496 φ) ∧
  ∃ p < 4, ∃ b < 16, ∀ n < 1600, a.bit n = (φ (4 * (if n < 1560 then n + 64 else n - 1539) + p)).testBit b
/-- Every permutation call on s passes, after chi of round r, through a known state. The page shows how to find two such strings that collide. -/
def Spelled (r : ℕ) (Kn : St → Prop) (s : Str) : Prop := ∀ a ∈ (sponge s).1, Kn (mid a r)
/-- Open the digest d, read the next digest (w bytes) at the next offset, and so on down to s; the low n bits of x, top first. -/
def Path (Op : Str → Str → Prop) (w : ℕ) : List ℕ → Str → Str → Prop
  | [], d, s => Op d s
  | o :: os, d, s => ∃ s', Op d s' ∧ Path Op w os ((s'.drop o).take w) s
def down (n x : ℕ) : List ℕ := (List.range n).reverse.map fun i => x / 2 ^ i % 2
/-- The call p of the log has digest d. Column q of a tree is a chain of calls, 88 bytes each, below its root; else it is empty. -/
def Gave (g : Log) (d : Str) (p : Pt) : Prop := ∃ a ∈ g p, (a 0).1.take 32 = d
def Tree.Found (z : Tree) (g : Log) (root : Str) (q : ℕ) (u : Str) : Prop := let m := (16 * z.w + 87) / 88; ∃ p : ℕ → Pt,
  (∀ j < m, Path (Gave g) 32 ((down (Nat.clog 2 z.n) q).map (40 + 32 * ·) ++ .replicate (m - 1 - j) 8) root (p j)) ∧
  u = (List.range m).flatMap fun j => (p j).drop 40
/-- a is a state that the log names under the seal's roots; logs in which two calls share a digest name none. -/
def Seal.Read (z : Seal) (g : Log) (a : St) : Prop := (∀ d p p', Gave g d p → Gave g d p' → p = p') ∧ ∃ U : ℕ → ℕ → Str,
  (∀ i q, ∀ t ∈ z.trees[i]?, let x := t.Found g (z.roots.getD i []) q; x (U i q) ∨ U i q = [] ∧ ∀ u, ¬ x u) ∧ z.Holds V U a
/-- Among strings S, below the digest of round i (bytes 64-123 of its point): column p and message i + 1 of group g. -/
def Octet.Under (o : Octet) (S : Str → Prop) (i g : ℕ) (os : List ℕ) : Str → Prop :=
  Path (fun d s => S s ∧ 60 ≤ d.length ∧ d <+: H s) 64 ((down 3 g).map (64 * ·) ++ os) (((o.pts.getD i []).drop 64).take 60)
def Octet.Col (o : Octet) (S : Str → Prop) (g p : ℕ) := o.Under S 0 g (1760 :: (112 + 64 * (p / 1024)) :: (down 10 p).map (64 * ·))
def Octet.Msg (o : Octet) (S : Str → Prop) (g i : ℕ) := o.Under S i g [64]
/-! ## The game: one tree of T calls, those of V and of the devices included, of any running time. -/
abbrev Tape (T : ℕ) := Fin T → Ans
/-- The tree after the answers l; a repeated point hears its first answer. -/
def Q.go {α : Type} : List Ans → Q α → Log → Q α
  | a :: l, .ask p _ k, g => let y := (g p).getD a; go l (k y) fun x => if x = p then some y else g x
  | _, t, _ => t
structure Out where
  (c : Cfg) (files : V.Files) (bs : List Str) (N : Claims)
/-- V's coins, the public words of the keys, the tree of all parties. -/
structure Play (U : ℕ) where
  (r : Coin) (Y : Fin U → Str) (t : Q (Out V))
namespace Play
variable {V} {U T N : ℕ} (P : Play V U) (ω : Tape T) (τ : Fin N → Tape T) (b : Bool)
/-- The next call, its mark, the blocks to be set. -/
def next (l : List Ans) : Pt × Option Mark := match P.t.go l fun _ => none with | .ask p n _ => (p, n) | _ => ([], none)
def put (l : List Ans) : Option Ans := (P.next l).2.bind (·.put)
/-- The tape as G answers: where a mark sets blocks, only block 0 is drawn. All below reads such tapes. -/
def eff : Tape T := fun j => ((List.ofFn ω).foldl (fun l a => l ++ [fun i => if i = 0 then a i else (P.put l).getD a i]) []).getD j (ω j)
/-- The tape that a function on 128 bytes writes. -/
def on (Φ : Wd 128 → Wd 64) : Tape T := let a : Pt → Ans := fun p j => Φ ⟨(call p j ++ zero 128).take 128, by simp [zero]⟩
  fun j => a (P.next ((fun l => l ++ [a (P.next l).1])^[j] [])).1
def Marks (n : Mark) : Prop := ∃ j < T, (P.next ((List.ofFn ω).take j)).2 = some n
/-- Call j is answered ω j; G holds the first answer of each point among the first n calls. -/
def pt (j : ℕ) : Pt := (P.next ((List.ofFn ω).take j)).1
def G : ℕ → Log
  | 0, _ => none
  | n + 1, p => (G n p).or (if P.pt ω n = p then (List.ofFn ω)[n]? else none)
/-- The tree ends within T calls in o, which V accepts with report R. -/
def Ends (o : Out V) (R : Report) : Prop := (P.t.go (.ofFn ω) fun _ => none) = .done o ∧ V.run o.c o.files P.r (P.G ω T) o.bs = some R
/-- V accepts, and the blocks do not parse or E holds. Broken: the pool is short of live notes, a note is spent or made twice, or Dev.
Theft: a word is clean for m if its key never logged m. -/
def Lost (E : Cfg → Claims → Chain → Prop) : Prop := ∃ o R, P.Ends ω o R ∧ ∀ ch ∈ parse o.c o.bs, o.N.Fits ∧ E o.c o.N ch
def Broken : Prop := P.Lost ω fun c N ch => ch.Sup c N.notes ∨ ch.Dbl c N.notes ∨ N.Dev c ch
def Thf : Prop := P.Lost ω fun c N ch => N.Thf c ch fun Y m => ∃ u, Y = P.Y u ∧ ∀ n, P.Marks ω n → n.u ≠ u ∨ n.m ≠ m
/-- Some call holds a digest that was made under a key never shown. -/
def Shade : Prop := ∃ n j, P.Marks ω n ∧ j < T ∧ (P.pt ω j).drop 68 = n.shade
/-! ## The finder: it runs the tree and V, reruns them at groups (b false) or approvals (b true), decodes groups, looks for a pair. -/
/-- The strings that one accepted run shows: public or named ones, two a press, those spelled in the tables of its seals. -/
def Known (s : Str) : Prop := ∃ o R, P.Ends ω o R ∧ ((∃ ch ∈ parse o.c o.bs, o.N.Pub o.c ch s) ∨
  (∃ n, P.Marks ω n ∧ (s = n.c1 ∨ s = n.rt)) ∨ Spelled 3 (fun a => ∃ z ∈ R.seals, z.Read V (P.G ω T) a) s)
def Sub (o : Octet) (i : ℕ) (os : List ℕ) : Prop :=
  ∃ s, Path (fun d s => P.Known ω s ∧ 60 ≤ d.length ∧ d <+: H s) 64 os ((o.pts.getD i []).drop 68) s
/-- Reported; no answer at its points was set; they were asked after the calls they derive from; the run shows columns and messages. -/
def Good (o : Octet) : Prop := (∃ x R, P.Ends ω x R ∧ o ∈ if b then R.apps else R.octets) ∧
  (∀ j < T, P.pt ω j ∈ o.pts → P.G ω j (P.pt ω j) = none → P.put ((List.ofFn ω).take j) = none) ∧
  (∀ i n, P.G ω (n + 1) (o.pts.getD i []) ≠ none → ∀ p ∈ o.deps.getD i [], P.G ω n p ≠ none) ∧
  if b then P.Sub ω o 1 [64] ∧ P.Sub ω o 2 [64] ∧ ∀ p ∈ o.places, P.Sub ω o 0 (64 :: (112 + 64 * (p / 16)) :: (down 4 p).map (64 * ·))
  else ∀ g < o.groups, (∀ p ∈ o.places, ∃ s, o.Col (P.Known ω) g p s) ∧ ∀ i < 6, ∃ s, o.Msg (P.Known ω) g (i + 1) s
/-- G's answer with its grinding bits set to 0. There are 18, or 20 in round 7 of the wallet proof. -/
def clear (x : Pt) (a : Ans) : Ans := fun j => if j ≠ 0 then a j else
  ⟨(a j).1.mapIdx fun i b => if i < 2 then 0 else if i = 2 then b &&& (if x[127]! = 7 then 240 else 252) else b, by simp [(a j).2]⟩
/-- Rerun k from call j: the same earlier answers, then those of τ k, the first on zero bits if at a group. -/
def rerun (j : Fin T) (k : Fin N) : Tape T := P.eff fun i => if i < j then ω i else if i = j ∧ !b then clear (P.pt ω j) (τ k i) else τ k i
/-- What a run shows at call j: the places of a good octet that starts there, or 0 if one has a later round there. -/
def want (j : Fin T) : Set ℕ := let x := P.pt ω j; {p | (if b then p < 2 ^ 10 else p < 2 ^ 16 ∧ clear x (ω j) = ω j) ∧
  P.G ω j x = none ∧ ∃ o, P.Good ω b o ∧ (o.pts.head? = some x ∧ p ∈ o.places ∨ x ∈ o.pts.tail ∧ p = 0)}
def cover (j : Fin T) (n : ℕ) : Set ℕ := {p | ∃ k : Fin N, k.1 < n ∧ p ∈ P.want (P.rerun ω τ b j k) b j}
/-- Reruns from j are read until they cover what ω shows there, or the tape ends. From Seen on, b says: approvals too. -/
def reads (j : Fin T) : ℕ := sInf {n | P.want ω b j ⊆ P.cover ω τ b j n ∨ n = N}
def Seen (ω' : Tape T) : Prop := ω' = ω ∨ ∃ a ≤ b, ∃ j k, k.1 < P.reads ω τ a j ∧ ω' = P.rerun ω τ a j k
/-- The rows of group g of a good octet of ω: columns at the covered places, kept by V's test. Unique, if Known has no pair. -/
def Row (a : St) : Prop := ∃ x R o, ∃ j : Fin T, ∃ g m₂ m₇ C, P.Ends ω x R ∧ P.Good ω false o ∧ o.pts.head? = some (P.pt ω j) ∧
  o.Msg (P.Known ω) g 1 m₂ ∧ o.Msg (P.Known ω) g 6 m₇ ∧ let S := P.cover ω τ false j (P.reads ω τ false j)
  (∀ p ∈ S, ∃ ω', P.Seen ω τ false ω' ∧ o.Col (P.Known ω') g p (C p)) ∧ Rows V {p ∈ S | V.keep x.files o m₂ m₇ p (C p)} C a
/-- Two strings of the one run agree on 255 bits; two strings of all runs read and all rows agree on 60 bytes. -/
def Short : Prop := Pair nmf (P.Known ω)
def Wide : Prop := Pair (·.take 60) fun s => (∃ ω', P.Seen ω τ b ω' ∧ P.Known ω' s) ∨ Spelled 0 (P.Row ω τ) s
end Play
/-- One program in three parts. Blind to keys, it picks the devices' matrix h; shown the keys' words, it picks a net and files that
name h; shown V's coins, it outputs blocks and names. -/
structure World (W : Warden) (U : ℕ) where
  (Z : Pg 0 (Σ h : Str, (Fin U → Str) → Pg U (Cfg × {f // W.hm f = h} × (Coin → Pg U (List Str × Claims))))) (T N : ℕ)
namespace World
variable {W : Warden} {U : ℕ} (X : World W U) (n : ℕ) (b : Bool)
/-- The mean of f in mode n over coins, keys (z, tn, y), coins by request, answers, N tapes. Mode 6: the words are y. Call 0 is idle. -/
def avg (f : Play W.1 U → Tape X.T → (Fin X.N → Tape X.T) → ℝ) : ℝ :=
  mean fun x : (Coin × (Fin U → Wd 32 × Wd 32 × Wd 47) × (Req U → Luck)) × Tape X.T × (Fin X.N → Tape X.T) =>
    let (r, k, σ) := x.1; let Y := fun u => if n < 6 then vk (k u).1 else (k u).2.2.1 ++ [0]
    let P : Play W.1 U := ⟨r, Y, .ask [] none fun _ => X.Z.play (·.u.elim0) fun ⟨h, A⟩ =>
      let D := fun q => press (W.dev h) n h (k q.u).1 (k q.u).2.1 (Y q.u) (σ q) q
      (A Y).play D fun (c, fl, B) => (B r).play D fun o => .done ⟨c, fl, o.1, o.2⟩⟩; f P (P.eff x.2.1) x.2.2
def pr (E : Play W.1 U → Tape X.T → Prop) : ℝ := X.avg n fun P ω _ => if E P ω then 1 else 0
def thf := X.pr n Play.Thf
def short := X.pr n Play.Short
def wide := X.avg n fun P ω τ => if P.Wide ω τ b then 1 else 0
def reruns := X.avg n fun P ω τ => ∑ a with a ≤ b, ∑ j, (P.reads ω τ a j : ℝ)
def gaps := |X.thf 1 - X.thf 2| + 2 * X.pr 3 Play.Shade + |X.thf 3 - X.thf 4| + |X.thf 5 - X.thf 6|
/-- ASSUMED prices of pairs, a run counting T: T must exceed U, the time of all parties, 2^14 hashes a press or an issued note, the decodings.
Both prices are the generic W / 2^((n-1)/2) for mean work W and n = 255 or 480 bits; 0.7071 stands for 1/√2. -/
def Priced : Prop := 2 ^ 140 ≤ X.N ∧ X.short n ≤ X.T / 2 ^ 127 ∧ X.wide n b ≤ X.T * (1 + X.reruns n b) / (0.7071 * 2 ^ 240)
end World
/-! ## The claim -/
/-- Any columns give one table at most, and few rows. V reads real calls only, one after another. -/
def Few : Prop := (∀ l U, {φ | Table V l U φ}.Subsingleton) ∧ ∀ S U, {a | Rows V S U a}.encard ≤ 2 ^ 17
def Reals : Prop := ∀ c files r bs, (∃ t : Q (Option Report), ∀ g, V.run c files r g bs = (t.run g).join) ∧ ∀ g g' : Log,
  (∀ p (j : Fin 512), j < blocks p → (g p).map (· j) = (g' p).map (· j)) → V.run c files r g bs = V.run c files r g' bs
/-- Whenever V accepts: the report is short; coins are taken once; blocks hold their words; pool and unborn
mints are not short, and with unspent coins are covered by the subsidy (burns are slack); all
subsidy in the files lies under the cap, growth under flow (a sum); zid is 0 before the stop; with a mints and actions, public strings lie in a short list, and a + 1 of the notes named show a loss, or a pair. -/
def Always : Prop := ∀ c files r g bs, ∀ R ∈ V.run c files r g bs,
  (R.seals.length ≤ 2 ^ 33 ∧ R.octets.length ≤ 2 ^ 41 ∧ R.apps.length ≤ 2 ^ 44) ∧ ∃ ch ∈ parse c bs, (c.Sane ∧ ch.Timely c ∧
  ∃ u ∈ ch.purse, let y := fun h => ∑ t ∈ range h, (c.br t).sub
  let p := ch.pool c + (((ch.mints.filter (ch.len ≤ ·.t + c.delay)).map (·.v)).sum : ℕ); bs.foldlM (announce c) 0 ≠ none ∧
  (0 ≤ p ∧ u + p ≤ (min c.cap (c.flow * bs.length) : ℕ)) ∧ u + p ≤ (y ch.len : ℕ) ∧
  (ch.len = c.stop → ∀ b ∈ bs.getLast?, (b.drop 132).take 32 = zero 32) ∧ y (max ch.len (min c.stop (2 ^ 32))) ≤ c.cap) ∧
  ∀ cl : List Note, let a := ch.mints.length + (ch.forms.map (·.n)).sum
  (∃ L : List Str, L.length ≤ 105 * a + (ch.moves.flatMap (·.2.calls)).length + 2 ^ 13 * (cl.length + 6) ∧ ∀ s, ch.Pub c cl s → s ∈ L) ∧
  ((∀ o ∈ cl, o.Fits) → ch.Sup c cl ∨ ch.Dbl c cl →
    ∃ cl' ⊆ cl, cl'.length ≤ a + 1 ∧ (ch.Sup c cl' ∨ ch.Dbl c cl' ∨ Pair (·.take 62) (ch.Pub c cl')))
/-- Off a pair on 60 bytes, any run shows few strings beside the public ones, and the rows and their strings are few. -/
def Listed : Prop := ∀ U T N (P : Play V U) (ω : Tape T) (τ : Fin N → Tape T) o R, P.Ends ω o R → ∀ ch ∈ parse o.c o.bs,
  (Pair (·.take 60) (P.Known ω) ∨ {s | P.Known ω s ∧ ¬ ch.Pub o.c o.N.notes s}.encard ≤ 2 * T + 2 ^ 54 +
    (((o.N.signed ++ ch.txs.map (·.2)).flatMap (·.calls)).length + 7 * o.N.plans.length + 320 * o.N.accts.length + o.N.strs.length : ℕ)) ∧
  (P.Wide ω τ false ∨ {a | P.Row ω τ a}.encard ≤ 2 ^ 61 ∧ {s | Spelled 0 (P.Row ω τ) s}.encard ≤ 2 ^ 61)
variable (W : Warden)
/-- For programs of whole calls, both losses keep their chance if G is one uniform function on 128 bytes, V seeing the points touched. -/
def Calls : Prop := ∀ U (X : World W U), (X.Z.Calls fun z => ∀ Y, (z.2 Y).Calls fun y => ∀ r, (y.2.2 r).Calls fun _ => True) →
  ∀ E ∈ [Play.Broken, Play.Thf], X.pr 0 E = mean fun Φ => X.pr 0 fun P _ => E P (P.on Φ)
/-- The matrix that accepted files name is G's answer on pid, under letter 3. A branch's name fixes the numbers of the net (not
the stop) and of all branches up to it (c's, not all rules), unless two answers meet: read it on the set-ups' finite log. -/
def Plain : Prop := ∀ c files r g bs, W.run c files r g bs ≠ none → (∃ a ∈ g (gpt 3 3 32 0 (role "hm") (zf 32 c.pid)), W.hm files = a.out 144 0) ∧
  ∀ c' f' r' bs' t t', W.run c' f' r' g bs' ≠ none → (c.br t).bd = (c'.br t').bd → (∃ p p', p ≠ p' ∧ ∃ a ∈ g p, ∃ a' ∈ g p', a.out 31 0 = a'.out 31 0) ∨
    let k := fun (c : Cfg) (t : ℕ) => {c with
      brs := c.brs.filter (Br.t0 · ≤ t), stop := 0}; k c t = k c' t'
/-- In turn: bad coins, digests of G that meet, V's test of its files, the tapes' end, the finder's two pairs; for theft the gaps and
the link, on M matrices tried (no cap but T). Then the readings at 120.2 bits, and at 114.2 plus those. -/
def Bounds : Prop := ∀ U (X : World W U), 0 < X.N → let T : ℝ := X.T
  (X.reruns 0 false ≤ T / 4 ∧ X.pr 0 Play.Broken ≤
      T / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 110 + T / (4 * X.N) + X.short 0 + X.wide 0 false ∧
    (T ^ 10 ≤ 2 ^ 1202 → X.Priced 0 false → X.pr 0 Play.Broken ≤ 1 / 2)) ∧
  X.reruns 6 true ≤ 1025 * T ∧ ∀ M, X.Z.Tries M → let e := X.thf 0 - X.gaps - M * U / 2 ^ 119
    e ≤ T / 2 ^ 125 + 128 * (T + U + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 110 + 1025 * T / X.N + X.short 6 + X.wide 6 true ∧
    (T ^ 10 ≤ 2 ^ 1142 → U ≤ 2 ^ 100 → X.Priced 6 true → e ≤ 1 / 2)
end
end ByteValidator
