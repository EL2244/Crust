import Mathlib
import Statement.ValidatorShape
/-! # The statement about the recursive design's validator

This file states two theorems, End and Step, about a validator V on keyed BLAKE3 calls. The README translates the names used in the code.

## End

End states no probability or numerical bound. Suppose that we are given a witness (a Table) for every proof below an accepted chain, and that
every fold there merges true claims (Ext and Owed). Then a loss on the chain yields a collision or a zero output among listed hash calls (Pair),
or a preimage that opens the simulation trapdoor (Trap).

* We assume that provers' programs yield such witnesses efficiently, on real BLAKE3, with no device's seed and no new reply from a device. We
  also assume that accepted folds are true and that the descent ends. Witnesses, collisions and signatures exist by counting, so End has force
  only for lists that an efficient program made.
* A witness is any list that satisfies the constraints, whether or not it was committed. The list L may hold witnesses that no proof calls for
  and no constraint binds. Their hash calls count towards signatures, collisions and trapdoor preimages.
* End has no record of what devices signed, so it exhibits no forgery. One signature covers every note, in its range, of every account that
  lists the key.
* Pair ranges over compressions chained from two fixed keys, with any counter and flags, and single calls of twelve-round Keccak (TurboSHAKE's
  permutation). Each Keccak call absorbs one 168-byte block, with the 256-bit capacity set to zero, and both functions are read to 256 bits.
  A collision between the two functions counts. The list includes calls that no party makes. We assume that nobody can find a Pair.
* The simulation trapdoor is the technique of Feige, Lapidot and Shamir: 12 of the 16 circuits accept any statement, given a preimage of a fixed
  string. The string is a public constant, so nobody generates a secret. A preimage would forge proofs, and we assume that nobody can find one.

## Step

Step says that, over an ideal cipher, an item that the same verifier accepts has a witness or is a true fold. It covers one level of the
recursion, against classical attackers, with loose constants. End alone is satisfied by a validator that accepts any proof and has one
unsatisfiable constraint; Step excludes that validator.

* We assume that the ideal cipher models our keyed calls. Step draws its key once, and Lean does not show that the circuit digest keyOf acts as
  such a key, in particular for someone who tries many circuit files. A collision of keyOf is neither a Pair nor a trapdoor preimage.
* Step and End are not composed, because no constraint computes the ideal cipher. A child's digest is an answer of the cipher in its parent's
  fold, but real BLAKE3 in its own constraints. So in Step no honest fold on our circuit files is accepted.

## What to look for in the source

Ext is defined through acc, rows, live and kids, so its meaning depends on the validator's code. Other code satisfies MainClaim and accepts
nearly any chain (see Plants), and so does V if run is replaced by a function that lists a collision. No run under a fresh salt can exclude this,
since the constraints spell out BLAKE3. We assume that code, files and advice hold no Pair and no trapdoor preimage. We also assume the
following, which Lean does not check. It concerns acc, rows, code and kids; the lists made by more and run; and the rest of V, including the
check of the circuit files, which can only refuse and holds 2.5 MB of constraints as literals. In imported code, the macro rung(a, b) selects b,
the constant for the cube-root radius.

* The constraints of outer (recursive) proofs are the circuit files in a fixed form, those of folds are values of the files' matrices, and those
  of inner proofs are in V's source. The files and the inner constraints spell out BLAKE3's rounds.
* For outer proofs, the source of acc, pass, code and rows neither computes, checks nor stores a real hash value. It holds 32 field literals.
  acc checks, on the item, terms fixed by the circuit's id and the slot. From the files it reads only sizes, ranges, empty constraints (blank files
  pass), the header key (for folds) and at most two matrix values (computed twice for a block proof). The constants lits and the header key only
  key calls, alone or added to an answer. The circuit digest is only a message word, equal to the limbs that copy it. A proof's digest is a word
  of its statement, and headers are hashed by run and by folds.
* For inner proofs, acc reads no file, circuit digest or lits. It checks the constraints of its kind at random challenges, including the rounds
  of BLAKE3 and Keccak. Those rounds are uncommitted, and the assumption about them is part of Ext. acc holds the chain id and KA0 only as
  constants that constraints impose on words of the witness, and from them it computes two start values, used only as first keys. lanes holds
  the chain id as Keccak input, and the inner pass and code hold no such value. The outer and inner verifiers each report only their own kinds.
* No constraint reads a limb that is compared with an answer of the hash, except the children's challenges and their products in folds.

## Tests

A validator that refuses everything satisfies MainClaim, so only runs show that V accepts chains. V compiles. A run evaluates the constraints
of folds directly, and those of proofs through faster code that is proved equal. On given files, chains and witnesses, metB checks that V accepts
the chains, that Ext holds, and that there is no Pair and no trapdoor preimage. witB checks that acc accepts an item over one given cipher. No
test exercises Reads. Lean does not show that the notes, plans and accounts read from witnesses are the wallets', or that keyOf is the digest
that chains fix.

V keeps all ids of transparent coins and mints, reads no transparent part, and accepts only block proofs as roots. It has the recursive design's
parameters and a test network's constants, and its time is quadratic in the size of an epoch tree.

## Outside the statement

* The transparent pool: mints are unbounded, and nothing says who funds deposits or receives withdrawals.
* Two notes with one nullifier, notes made unspendable, published values that recur, and counterfeit value up to the amount burnt.
* A bundle's own balance, an output's second published value, anchors, and the epoch and fee within a plan's limits.
* Relayed (mergeable) proofs, forks and undoing blocks, headers, the consensus branch and upgrades.
* Devices, forgery, completeness, privacy and quantum attackers.
* Other validators, and the design on plain BLAKE3 calls. -/
open Classical
namespace ReadStatement
variable (V : Validator) (f : Cf) (C : Set Call) (κ : W) (fl : List ByteArray) (ad : ByteArray)
/-- P holds whatever the compression gives outside C. -/
def On (P : Cf → Prop) : Prop := ∀ g, C.EqOn g f → P g
/-- Accepted on the calls C alone, one of which reads the digest above the first tree. -/
def Acc (y : Item) (z : Shown) : Prop := On f C (V.acc · κ fl y = some z) ∧ ∀ d ∈ z.ds.head?, ∃ u ∈ C, d ∈ [u.k, u.p, u.q]

/-! ## End -/
/-- Each accepted item of l is a true fold, or has a table in L. -/
def Owed (l : List Item) (L : List Node) : Prop := ∀ y ∈ l, ∀ z, Acc V real C (keyOf fl) (lits :: fl) y z →
  if z.ds = [] then V.sat fl ⟨y, z.kind, []⟩ else ∃ v, ⟨y, z.kind, v⟩ ∈ L ∧ v.length = (V.code z.kind 0).k
/-- End's hypothesis: each witness satisfies its constraints, and each item in it that is accepted on its calls is a true fold or has a later witness. -/
def Ext : List Node → Prop
  | [] => True
  | e :: L => V.sat fl e ∧ Owed V {u | u ∈ V.calls fl e} fl (V.kids fl ad e.kind e.v) L ∧ Ext L
inductive Tied : Call → Prop
  | key {u} : u ∈ C → u.k = IV ∨ u.k = dk "pq shielded testagg" → Tied u
  | next {u v} : u ∈ C → Tied v → u.k = (real v).1 → Tied u
def Pair {α : Type} (h : α → W) (S : α → Prop) : Prop := ∃ x, S x ∧ (h x = 0 ∨ ∃ y, S y ∧ x ≠ y ∧ h x = h y)
/-- A loss yields a Pair or a trapdoor preimage. The first conjunct fixes the layout of the files, so that the input of keyOf splits in one way. -/
def End : Prop := ∀ c fl ad bs, ∀ r ∈ V.run c fl ad bs, fl.map (min ·.size 65) = 40 :: .replicate 200 65 ++ 64 :: (List.replicate 16 [40, 65]).flatten ∧
  ∃ ch ∈ parse bs, ∀ L (N : Claims), N.Fits → Ext V fl ad L →
  Owed V {u | u ∈ r.2.1} fl (.zipWith (· ++ limbs ·.tail) r.1 (bs.flatMap (·.drop 3))) L →
  let T := L.flatMap (V.calls fl); let X := r.2 :: L.map fun e => (V.more fl ad e.kind e.v, V.ins e)
  ch.Sup c N.notes ∨ ch.Dbl c N.notes ∨ N.Dev c ch ∨ N.Thf c ch (fun k m => ∃ g, On real {u | u ∈ T} (verify c · k m g)) →
  Pair (Sum.elim (real · |>.1) fun l => w4 (kec 12 l) 0) (Sum.elim (Tied {u | u ∈ T ++ N.calls c ch ++ X.flatMap (·.1)})
    fun l => l ∈ X.flatMap (·.2) ∧ l.length = 21) ∨ ∃ u ∈ T, Trap c u
/-- Lists are short. -/
def ShortLists : Prop := (∀ c fl ad bs, ∀ r ∈ V.run c fl ad bs, (∀ s ∈ r.1, s.length ≤ 16) ∧ r.2.1.length + r.2.2.length ≤ 2 ^ 8 * (bs.flatten.flatten.length + 16)) ∧
  ∀ fl ad i v, (V.kids fl ad i v).length ≤ 2 ^ 7 ∧ (V.kids fl ad i v).flatten.length ≤ 2 ^ 30 ∧
    (V.more fl ad i v).length ≤ v.length ∧ (V.lanes i).length ≤ 2 ^ 20 ∧ (V.rows fl i).length ≤ 2 ^ 36
/-- Degree at most d in the bits. Rows have degree 2 (folds, whose tables are empty: 100) in item, table and Keccak outputs. -/
def Deg : ℕ → ((ℕ → U) → U) → Prop
  | 0, r => ∀ x y, r x = r y
  | d + 1, r => ∀ a : ℕ → U, Deg d fun x => r (fun j => x j ^^^ a j) ^^^ r x
def Low : Prop := ∀ fl i, (∀ r ∈ V.rows fl i, Deg (if (V.code i 0).k = 0 then 100 else 2) r) ∧ (∀ g ∈ V.lanes i, ∀ j, Deg 1 (g j)) ∧
  ∀ l q j, Deg 1 ((V.code i l).enc q j) ∧ Deg 2 ((V.code i l).dec j)

/-! ## One step. The reader solves linear systems; no decoder is built. -/
def Down : List (Fin 3) → W → Call → Prop
  | [], d, u => u ∈ C ∧ (f u).1 = d
  | i :: r, d, u => ∃ v ∈ C, (f v).1 = d ∧ Down r [v.k, v.p, v.q][i] u
def Col (d : W) (r : List (List (Fin 3))) (s : List U) : Prop := ∃ l, r.Forall₂ (Down f C · d) l ∧ s = l.flatMap fun u => u.t :: u.lf :: [u.k, u.p, u.q].flatMap W.l
/-- From the last level up: v is the unique table through the columns that pass. -/
def Reads (z : Shown) : List W → ℕ → Table → Prop
  | [], _, v => v = []
  | d :: ds, l, v => let K := V.code z.kind l; ∃ w h, Reads z ds (l + 1) w ∧ Col f C d (K.route K.n) h ∧
    let S := {x : ℕ × List U | x.1 < K.n ∧ ∃ s, Col f C d (K.route x.1) s ∧ V.pass z l w x.1 (h ++ s) ∧ x.2 = K.col h s}
    K.a ≤ S.encard ∧ ∀ v', v'.length = K.k ∧ (∀ x ∈ S, K.at v' x.1 = x.2) ↔ v' = v
/-- Codes are small, the head is a call, and any columns are near few tables, whatever passes. -/
def Few : Prop := ∀ i l, let K := V.code i l; (K.n ≤ 2 ^ 26 ∧ K.k ≤ 2 ^ 30 ∧ K.w ≤ 2 ^ 12 ∧ K.route K.n ≠ []) ∧
  ∀ s : ℕ → List U, {v : Table | v.length = K.k ∧ K.a ≤ {q < K.n | K.at v q = s q}.encard}.encard ≤ 2 ^ 30
abbrev Ciph := Blk → Equiv.Perm Blk
/-- The calls whose point was met in the first n steps, and the result. -/
def Pg.log {α : Type} (E : Ciph) : ℕ → Pg α → Set Call × Option α
  | n + 1, ask u k => ((k (cmp (E ·) u)).log E n).map (insert u) id
  | n + 1, inv m y k => ((k ((E m).symm y)).log E n).map ({u | (u.p, u.q) = m ∧ E m u.st = y} ∪ ·) id
  | _, done a => (∅, a)
  | _, _ => (∅, none)
/-- Over an ideal cipher, a program picks any files after Q queries (in End the first file is lits), receives a uniform key (in End, keyOf), and makes Q more.
For all but a small fraction of ciphers and keys, the digests in its log differ and every item accepted on the log has a witness. -/
def Step : Prop := ∀ (P : Pg (List ByteArray × (W → Pg Unit))) (Q : ℕ), (Nat.card {x : Ciph × W // ∃ o ∈ (P.log x.1 Q).2,
  let f := cmp (x.1 ·); let C := (P.log x.1 Q).1 ∪ ((o.2 x.2).log x.1 Q).1; ¬ (C.InjOn (f · |>.1) ∧ ∀ y z, Acc V f C x.2 o.1 y z →
    ∃ v, Reads V f C z z.ds 0 v ∧ V.sat o.1.tail ⟨y, z.kind, v⟩)} : ℝ) ≤ (Q / 2 ^ 120 + Q ^ 2 / 2 ^ 240) * Nat.card (Ciph × W)
def MainClaim : Prop := Finite (Ciph × W) ∧ ShortLists V ∧ Low V ∧ Few V ∧ Step V ∧ End V
end ReadStatement
