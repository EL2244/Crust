import Validator.ValidatorProofs.Field
import Validator.ValidatorParts.Sig
/-! The game, the finder, the claim. F has the instances Field and Fintype, on its own add and mul.
Parties are classical. Pairs of H exist, so the claim speaks of programs, nets, files and V that hold none as advice.
The claim bounds the finder's reruns and the states that it decodes. It does not model time: a run costs the program's time, V's
(a program may clock V, and on overrun output a block that does not parse), the WORST time of pass and keep at all places (any k
columns interpolate, so code that searched could plant a pair), and the decodings below.
The claim is about soundness, so a V that refuses every block meets it. That theV accepts real blocks, whose notes are live under c,
is checked by running it on the prototype's chains.
Outside the claim: who may spend, ripeness, unique txids, reorganisations, later branches.
G is ideal: c, files and V's code are fixed before it. A V that knew the real G, by code or by a stored value, could meet the claim
and yet take anything; so files are plain data, a loader must stop on the calls that gave pid,
bd, hm, pm, ty, aty, f0, fd, and draw r fresh after the files. -/
open Finset Polynomial Classical
namespace ByteValidator
noncomputable section
example (a b : F) : let f : Field F := inferInstance; f.add a b = ⟨a.lo ^^^ b.lo, a.hi ^^^ b.hi⟩ ∧ f.mul a b = a.mul b := ⟨rfl, rfl⟩
instance : Fintype (Wd 64) := inferInstanceAs (Fintype (List.Vector Byte 64))
def mean {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω
def Pr {Ω : Type} [Fintype Ω] (E : Ω → Prop) : ℝ := mean fun ω => if E ω then 1 else 0

/-! ## Decoding. Each object is unique, or one of a short list (Few). The page gives the decoders and their cost. -/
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
def Seal.word (z : Seal) (u : Str) (r : ℕ) : F := let j := r % 16; let e := min 16 (z.w - (r - j)) / 2 * 2
  sp V.tf (val ((List.range 16).map fun t =>
    u.getD (16 * (r - j) + t / 4 + if j < e then 4 * e * (t % 4) + 4 * j else 16 * e + 4 * (t % 4)) 0))
/-- a is a state of a table φ that the columns U name: φ fits them inside Johnson's radius, with a margin (Guruswami-Sudan, row by row), or its rows are the fractions through the columns that pass.
Byte i of state 16 h + u is byte u of cell (h, i). -/
def Seal.Holds (z : Seal) (U : ℕ → Str) (a : St) : Prop := let k := 2 ^ z.lm * z.H; let hp := k / 2 ^ z.g
  z.n ≤ 2 ^ 26 ∧ z.w ≤ 64 ∧ ∃ φ : ℕ → ℕ → ℕ,
    (257 * z.n * k < 256 * #{q ∈ range z.n | ∀ r < z.w, (poly V.tf k (φ r)).eval (sp V.om q) = z.word V (U q) r} ^ 2 ∨
      ∀ r < z.w, Frac (k - 1) {q ∈ range z.n | V.pass z q (U q)} (sp V.om) (fun q => z.word V (U q) r) (nov (2 ^ z.lm) ^ z.H)
        (poly V.tf k (φ r))) ∧
    ∃ h < 2 ^ 17, ∃ u < 16, ∀ n < 1600, let m := 200 * (h / hp) + n / 8; let I := 2 ^ z.g * (h % hp) + m % 2 ^ z.g
      m / 2 ^ z.g < z.w ∧ I < k ∧ a.bit n = (φ (m / 2 ^ z.g) I).testBit (8 * u + n % 8)
/-- a is a bit row of a group, decoded from its columns U at the places S: row j is the symbol at byte 16 + 2j, and holds 64 bit rows. -/
def Rows (S : Set ℕ) (U : ℕ → Str) (a : St) : Prop := ∃ j < 2048, ∃ φ : ℕ → ℕ,
  Frac 6496 {p ∈ range (2 ^ 16) | p ∈ S} (sp V.wt) (fun p => sp V.ze (val (((U p).drop (16 + 2 * j)).take 2))) (nov 4 ^ 1624)
    (poly V.ze 6496 φ) ∧
  ∃ p < 4, ∃ b < 16, ∀ n < 1600, a.bit n = (φ (4 * (if n < 1560 then n + 64 else n - 1539) + p)).testBit b
/-- Any columns give few states; a report lists few seals and octets. -/
def Few : Prop := (∀ z U, {a | Seal.Holds V z U a}.encard ≤ 2 ^ 44) ∧ ∀ S U, {a | Rows V S U a}.encard ≤ 2 ^ 17
def Brief : Prop := ∀ c files r g bs, ∀ R ∈ V.run c files r g bs, R.seals.length ≤ 2 ^ 33 ∧ R.octets.length ≤ 2 ^ 41
/-- A prover's table records, for each permutation call, the state after chi of round r. Kn holds the states decoded from
the prover's commitments, and s is spelled if all its calls appear among them. The page shows how to find two such strings that collide. -/
def Spelled (r : ℕ) (Kn : St → Prop) (s : Str) : Prop := ∀ a ∈ (sponge s).1, Kn (mid a r)
/-- Open the digest d, read the next digest (w bytes) at the next offset, and so on down to s; the low n bits of x, top first. -/
def Path (Op : Str → Str → Prop) (w : ℕ) : List ℕ → Str → Str → Prop
  | [], d, s => Op d s
  | o :: os, d, s => ∃ s', Op d s' ∧ Path Op w os ((s'.drop o).take w) s
def down (n x : ℕ) : List ℕ := (List.range n).reverse.map fun i => x / 2 ^ i % 2
/-- The call p of the log has digest d. Column q of a seal is a chain of calls, 88 bytes each, below its root; else it is empty. -/
def Gave (g : Log) (d : Str) (p : Pt) : Prop := ∃ a ∈ g p, (a 0).1.take 32 = d
def Seal.Found (z : Seal) (g : Log) (q : ℕ) (u : Str) : Prop := let m := (16 * z.w + 87) / 88; ∃ p : ℕ → Pt,
  (∀ j < m, Path (Gave g) 32 ((down (Nat.clog 2 z.n) q).map (40 + 32 * ·) ++ .replicate (m - 1 - j) 8) z.root (p j)) ∧
  u = (List.range m).flatMap fun j => (p j).drop 40
/-- a is a state that the log names under the seal's root; logs in which two calls share a digest name none. -/
def Seal.Read (z : Seal) (g : Log) (a : St) : Prop := (∀ d p p', Gave g d p → Gave g d p' → p = p') ∧
  ∃ U, (∀ q, z.Found g q (U q) ∨ (U q = [] ∧ ∀ u, ¬ z.Found g q u)) ∧ z.Holds V U a
/-- Among strings S, below the digest of round i (bytes 64-123 of its point): column p and message i + 1 of group g. -/
def Octet.Under (o : Octet) (S : Str → Prop) (i g : ℕ) (os : List ℕ) : Str → Prop :=
  Path (fun d s => S s ∧ 60 ≤ d.length ∧ d <+: H s) 64 ((down 3 g).map (64 * ·) ++ os) (((o.pts.getD i []).drop 64).take 60)
def Octet.Col (o : Octet) (S : Str → Prop) (g p : ℕ) := o.Under S 0 g (1760 :: (112 + 64 * (p / 1024)) :: (down 10 p).map (64 * ·))
def Octet.Msg (o : Octet) (S : Str → Prop) (g i : ℕ) := o.Under S i g [64]

/-! ## The game. All parties are one deterministic program of any running time, which makes T calls, V's included. -/
structure Adv where
  ask : List Ans → Pt
  blocks : List Ans → List Str
  claims : List Ans → List Note
/-- The net, V's files and coins, the program: all fixed before G answers. -/
structure Game where
  c : Cfg
  files : V.Files
  r : Coin
  A : Adv
abbrev Tape (T : ℕ) := Fin T → Ans
namespace Game
variable {V} (Γ : Game V) {T N : ℕ} (ω : Tape T) (τ : Fin N → Tape T)
/-- Call j is answered ω j; G holds the first answer of each point among the first n calls. -/
def pt (j : ℕ) : Pt := Γ.A.ask ((List.ofFn ω).take j)
def G : ℕ → Log
  | 0, _ => none
  | n + 1, p => (G n p).or (if Γ.pt ω n = p then (List.ofFn ω)[n]? else none)
def report : Option Report := V.run Γ.c Γ.files Γ.r (Γ.G ω T) (Γ.A.blocks (.ofFn ω))
def chain : Option Chain := parse Γ.c (Γ.A.blocks (.ofFn ω))
def claims : List Note := Γ.A.claims (.ofFn ω)
/-- V accepts blocks that do not parse, or whose pool is short of live notes, or that spend or make a note twice. -/
def Broken : Prop := Γ.report ω ≠ none ∧
  ∀ ch ∈ Γ.chain ω, (∀ o ∈ Γ.claims ω, o.Fits) ∧ (ch.Sup Γ.c (Γ.claims ω) ∨ ch.Dbl Γ.c (Γ.claims ω))

/-! ## The finder: it runs the program and V, reruns them, decodes, and looks for a pair. -/
/-- The strings that one accepted run shows: public ones, and those spelled in the tables of its seals. -/
def Known (s : Str) : Prop := ∃ R ∈ Γ.report ω, (∃ ch ∈ Γ.chain ω, ch.Pub Γ.c (Γ.claims ω) s) ∨
  Spelled 3 (fun a => ∃ z ∈ R.seals, z.Read V (Γ.G ω T) a) s
/-- A reported octet whose points were asked after the calls they derive from, and whose columns and messages the run shows. -/
def Good (o : Octet) : Prop := (∃ R ∈ Γ.report ω, o ∈ R.octets) ∧
  (∀ i n, Γ.G ω (n + 1) (o.pts.getD i []) ≠ none → ∀ p ∈ o.deps.getD i [], Γ.G ω n p ≠ none) ∧
  ∀ g < o.groups, (∀ p ∈ o.places, ∃ s, o.Col (Γ.Known ω) g p s) ∧ ∀ i < 6, ∃ s, o.Msg (Γ.Known ω) g (i + 1) s
/-- The answer with its ground bits set to 0: 18, and 20 in round 7. -/
def clear (x : Pt) (a : Ans) : Ans := fun j => if j ≠ 0 then a j else
  ⟨(a j).1.mapIdx fun i b => if i < 2 then 0 else if i = 2 then b &&& (if x[127]! = 7 then 240 else 252) else b, by simp [(a j).2]⟩
/-- Rerun k from call j: the same earlier answers, then those of τ k, the first on zero bits. -/
def rerun (j : Fin T) (k : Fin N) : Tape T := fun i => if i < j then ω i else if i = j then clear (Γ.pt ω j) (τ k i) else τ k i
/-- What a run shows at call j: the places of a good octet that starts there, or 0 if one has a later round there. -/
def want (j : Fin T) : Set ℕ := let x := Γ.pt ω j; {p | p < 2 ^ 16 ∧ Γ.G ω j x = none ∧ clear x (ω j) = ω j ∧
  ∃ o, Γ.Good ω o ∧ (o.pts.head? = some x ∧ p ∈ o.places ∨ x ∈ o.pts.tail ∧ p = 0)}
def cover (j : Fin T) (n : ℕ) : Set ℕ := {p | ∃ k : Fin N, k.1 < n ∧ p ∈ Γ.want (Γ.rerun ω τ j k) j}
/-- Reruns from j are read until they cover what ω shows there, or the tape ends. -/
def reads (j : Fin T) : ℕ := sInf {n | Γ.want ω j ⊆ Γ.cover ω τ j n ∨ n = N}
def Seen (ω' : Tape T) : Prop := ω' = ω ∨ ∃ j k, k.1 < Γ.reads ω τ j ∧ ω' = Γ.rerun ω τ j k
/-- The rows of group g of a good octet of ω: columns at the covered places, kept by V's test. Unique, if Known has no pair. -/
def Row (a : St) : Prop := ∃ o, ∃ j : Fin T, ∃ g m₂ m₇ U, Γ.Good ω o ∧ o.pts.head? = some (Γ.pt ω j) ∧ o.Msg (Γ.Known ω) g 1 m₂ ∧
  o.Msg (Γ.Known ω) g 6 m₇ ∧ let S := Γ.cover ω τ j (Γ.reads ω τ j)
  (∀ p ∈ S, ∃ ω', Γ.Seen ω τ ω' ∧ o.Col (Γ.Known ω') g p (U p)) ∧ Rows V {p ∈ S | V.keep Γ.files o m₂ m₇ p (U p)} U a
/-- Two strings of the one run agree on 255 bits; two strings of all runs read and all rows agree on 60 bytes. -/
def Short : Prop := Pair nmf (Γ.Known ω)
def Wide : Prop := Pair (·.take 60) fun s => (∃ ω', Γ.Seen ω τ ω' ∧ Γ.Known ω' s) ∨ Spelled 0 (Γ.Row ω τ) s
end Game

/-! ## The claim. Coins, answers and N tapes are uniform; the program may read V's coins. -/
section
variable (c : Cfg) (files : V.Files) (A : Coin → Adv) (T N : ℕ)
def chance (E : Game V → Tape T → (Fin N → Tape T) → Prop) : ℝ :=
  Pr fun x : Coin × Tape T × (Fin N → Tape T) => E ⟨c, files, x.1, A x.1⟩ x.2.1 x.2.2
def broken := chance V c files A T N fun Γ ω _ => Γ.Broken ω
def short := chance V c files A T N fun Γ ω _ => Γ.Short ω
def wide := chance V c files A T N fun Γ => Γ.Wide
def reruns : ℝ := mean fun x : Coin × Tape T × (Fin N → Tape T) => ∑ j, (Game.reads ⟨c, files, x.1, A x.1⟩ x.2.1 x.2.2 j : ℝ)
end
/-- Always: coins are taken once; unspent coins, the pool and mints not yet born are covered by all subsidy (burns are slack). -/
def Backed : Prop := ∀ c files r g bs, V.run c files r g bs ≠ none → ∃ ch ∈ parse c bs, ∃ u ∈ purse c bs,
  u + ch.pool c + (((ch.mints.filter (ch.len ≤ ·.t + c.delay)).map (·.v)).sum : ℕ) ≤ c.sub * bs.length
/-- In turn: bad coins, digests of G that meet, V's test of its files, the tapes' end, and the finder's two pairs. -/
def Supply : Prop := Apart ∧ Few V ∧ Brief V ∧ Backed V ∧ ∀ c files A (T N : ℕ), 0 < N → reruns V c files A T N ≤ T / 4 ∧
  broken V c files A T N ≤
  T / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + T / (4 * N) + short V c files A T N + wide V c files A T N
/-- The level of 120.2 bits, under two hypotheses. Both are the birthday cost: mean work W finds a collision on n bits with
probability at most about sqrt 2 * W / 2^(n/2), for n = 255 and n = 480 (0.7071 is 1 / sqrt 2, rounded down).
A run counts as work T, so T must exceed the program's time, V's,
2^13 steps a claim, and 2^33 decodings of seals (2^44 of groups, once). -/
def Level : Prop := ∀ c files A (T N : ℕ), T ^ 10 ≤ 2 ^ 1202 → 2 ^ 140 ≤ N → short V c files A T N ≤ T / 2 ^ 127 →
  wide V c files A T N ≤ T * (1 + reruns V c files A T N) / (0.7071 * 2 ^ 240) → broken V c files A T N ≤ 1 / 2
end
end ByteValidator
