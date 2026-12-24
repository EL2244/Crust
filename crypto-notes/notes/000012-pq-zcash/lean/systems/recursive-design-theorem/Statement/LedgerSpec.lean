import Statement.Primitives
import Words.Shake
/-! The ledger as read off bytes, notes, accounts, plans, the signer's check, the losses. -/
namespace ReadStatement
/-- Net; epochs of 2^lgE blocks. The chain id follows from them. -/
structure Cfg where (net lgE : Nat)
variable (c : Cfg)
def tag (mode t : Nat) : W := num 0x00687361682d7170 mode t c.net
def Cfg.chid : W := b3 0 IV ([tag c 2 0, 0, num 0 c.lgE 25 32, num 2100000000000000].flatMap W.bytes)
/-- A tagged message of at most 30 words: BLAKE3 of tag, chain id, words. -/
abbrev Msg := Nat × List W
def Msg.run (m : Msg) : List Call × W := chunk real 0 10 0 ((m.2.length + 1) / 2) (64 + 32 * m.2.length) 1 IV ((tag c 0 m.1 :: c.chid :: m.2).flatMap W.l)
def H (t : Nat) (l : List W) : W := (Msg.run c (t, l)).2
/-- The tree of depth d on l, with the messages hashed; an empty subtree is 0. -/
def tree (t : Nat) : Nat → List W → W × List Msg
  | _, [] => (0, [])
  | 0, x :: _ => (x, [])
  | d + 1, l => let a := tree t d (l.take (2 ^ d)); let b := tree t d (l.drop (2 ^ d)); (H c t [a.1, b.1], (t, [a.1, b.1]) :: a.2 ++ b.2)
def least (t : Nat) (l : List W) := tree c t (2 * l.length - 1).log2 l
/-- The call u opens the simulation trapdoor: its output is a public constant, SHAKE256 of 2, "td" and the state after tag 1032. Nobody generates a secret. -/
def Trap (u : Call) : Prop := let k := (real ⟨0, .ofNat (64 + 2 ^ 32), IV, tag c 0 1032, c.chid⟩).1
  let s := Words.shake256 8 ([2, 116, 100] ++ k.bytes)
  u = ⟨0, .ofNat (33 + 2 ^ 32 * 27), u.k, dk "pq shielded testtd", num 255⟩ ∧ real u = (w4 s 0, w4 s 4)

/-- What a txid covers; As are the groups' words, coin and lane name the clear part. -/
structure Signed where
  (n vbal branch till : Nat) (coin lane : W) (As memo : List W)
  deriving DecidableEq
def Signed.msgs (s : Signed) : List Msg := let l := (List.range ((s.memo.length + 7) / 8)).map fun i => (22, (s.memo.drop (8 * i)).take 8)
  let a := least c 38 (l.map fun m => H c m.1 m.2); let b := least c 37 s.As
  (21, [num s.n s.vbal s.branch s.till, num s.As.length s.memo.length, s.coin, s.lane, a.1, b.1]) :: l ++ a.2 ++ b.2
def Signed.m (s : Signed) : W := H c 21 ((s.msgs c).headD default).2
def Signed.Fits (s : Signed) : Prop := ∀ x ∈ [s.n, s.vbal, s.branch, s.till, s.As.length, s.memo.length], x < 2 ^ 64
/-- A bundle mined in block t: epoch x, pairs, fee, change. A mint: id, k, value. -/
structure Body where (s : Signed) (t x : Nat) (pairs : List (W × W)) (fee : Nat) (cmF : W)
structure Chain where (len : Nat) (bodies : List Body) (mints : List (Nat × W × W × Nat))
abbrev Rd := StateT Str Option
def get (n : Nat) : Rd Str := fun s => if n ≤ s.length then some (s.take n, s.drop n) else none
def nat (n : Nat) : Rd Nat := val <$> get n
def wd (b := 1) : Rd W := (w4 · 0) <$> limbs <$> get (32 * b)
def many {α : Type} (f : Rd α) (n : Nat) : Rd (List α) := (List.range n).mapM fun _ => f
def body (t : Nat) : Rd Body := do
  let n ← nat 2; let f ← nat 1
  let s : Signed := ⟨n, ← nat 8, ← nat 4, ← nat (4 * (f % 2)), ← wd (f / 2 % 2), ← wd (f / 4 % 2), ← many wd ((n + 3) / 4), ← nat 2 >>= many wd⟩
  return ⟨s, t, ← nat 3, ← many (do pure (← wd, ← wd)) n, ← nat 8, ← wd⟩
/-- A block is header, clear part, body, then the proofs. The body: stamps (bundles, anchors, slot), then mints. -/
def Chain.add (ch : Chain) (b : List Str) : Option Chain := StateT.run' (s := b.getD 2 []) do
  let l ← nat 2 >>= many do let l ← nat 4 >>= many (body ch.len); let _ ← get (if (← nat 1) = 1 then 4 else 4 * l.length); let _ ← nat 4 >>= get; pure l
  return ⟨ch.len + 1, ch.bodies ++ l.flatten, ch.mints ++ (← nat 4 >>= many do pure (ch.len, ← wd, ← wd, ← nat 8))⟩
def parse (bs : List (List Str)) : Option Chain := bs.foldlM Chain.add ⟨0, [], []⟩

structure Note where (ak nk rcm psi : W) (v : Nat) deriving DecidableEq
def Note.msgs (o : Note) : List Msg := let h := H c 2 [o.nk]; let p := H c 3 [o.ak, h]
  [(5, [H c 4 [o.rcm, p], o.psi, num o.v]), (4, [o.rcm, p]), (3, [o.ak, h]), (2, [o.nk]), (6, [o.nk, o.ak, o.rcm, o.psi])]
def Note.cm (o : Note) : W := H c 5 ((o.msgs c).headD default).2
def Note.nfm (o : Note) (e : Nat) : Msg := (7, [H c 6 [o.nk, o.ak, o.rcm, o.psi], 0, num e])
def Note.nf (o : Note) (e : Nat) : W := H c 7 (o.nfm c e).2
/-- Action i shows a name of o at its date. -/
def Body.Shows (b : Body) (i : Nat) (o : Note) : Prop := ∃ g ∈ b.pairs[i]?, g.1 = o.nf c b.x ∨ g.2 = o.nf c (b.x + 1)
namespace Chain
variable (ch : Chain)
def leaves : List W := ch.bodies.flatMap (fun b => b.cmF :: b.pairs.map (·.1)) ++ ch.mints.map fun m => H c 5 [m.2.2.1, H c 39 [m.2.1], num m.2.2.2]
def pool : Int := ((ch.mints.map (·.2.2.2)).sum : Nat) - (ch.bodies.map fun b => (b.s.vbal : Int).bmod (2 ^ 64) + b.fee).sum
def Live (o : Note) : Prop := o.cm c ∈ ch.leaves c ∧ ∀ b ∈ ch.bodies, ∀ i, ¬ b.Shows c i o
/-- The pool is short of live notes; a note is made twice, or shown at two actions. -/
def Sup (l : List Note) : Prop := l.Nodup ∧ (∀ o ∈ l, ch.Live c o) ∧ ch.pool < ((l.map (·.v)).sum : Nat)
def Dbl (l : List Note) : Prop := ∃ o ∈ l, 1 < (ch.leaves c).count (o.cm c) ∨
  ∃ x ∈ ch.bodies.zipIdx, ∃ y ∈ ch.bodies.zipIdx, ∃ i j, (x.2, i) ≠ (y.2, j) ∧ x.1.Shows c i o ∧ y.1.Shows c j o
end Chain
/-- An opening of a group's word: actions (spend, θ, cm), the fee note (k, w, cap), nonce source, sum, owed, last epoch. -/
structure Plan where (rk rho : W) (acts : List (Bool × W × W)) (fee : Option (W × Nat × Nat)) (s owed last : Nat)
def Plan.msgs (q : Plan) : List Msg := let a := q.acts.map fun x => (if x.1 then 10 else 11, [x.2.1, x.2.2])
  let f := q.fee.toList.map fun x => (12, [x.1, num x.2.1 x.2.2]); let h := fun (l : List Msg) i => (l.map fun m => H c m.1 m.2).getD i 0
  let b := [h a 0, h a 1, h a 2, h a 3, h f 0]; let r := [H c 14 b, q.rho, num q.s q.owed q.last]
  (16, [q.rk, H c 15 r]) :: (15, r) :: (14, b) :: a ++ f
def Plan.Fits (q : Plan) : Prop := q.acts.length ≤ 4 ∧ ∀ x ∈ q.s :: q.owed :: q.last :: q.fee.toList.flatMap fun x => [x.2.1, x.2.2], x < 2 ^ 64
/-- t of up to 16 keys, each with its token key; hv, the hash of the viewing root; the address's blind. -/
structure Acct where (t : Nat) (ks : List (W × W)) (hv bl : W)
def Acct.msgs (a : Acct) : List Msg := let l := a.ks.map fun k => (194, [k.1, k.2]); let r := tree c 193 4 (l.map fun m => H c m.1 m.2)
  let p := [num a.t 1 4, r.1, a.hv]; (1, [H c 192 p, a.bl]) :: (192, p) :: l ++ r.2

/-! The signer's check (SPHINCS+ with WOTS+C, with the parameters of notes/signing/recursive-hash-signer.md; values of three limbs), over any compression f. -/
def hs : List Nat := [5, 5, 6, 5, 5, 6, 5, 5, 6, 5, 5, 6]
def setId : W := b3 0 IV ("pq-sig192".toUTF8.toList ++ .replicate 7 0 ++ c.chid.bytes ++ ([77, 15, 84, 8, 26, 12] ++ hs ++
  [0, 0, 0, 0, 11, 24, 39, 13, 4, 1, 0, 0, 0, 0] ++ (List.range 84).map fun j => min ((2 * j + 1) * 77 / 168 - 7) 62).map .ofNat)
def verify (f : Cf) (key m : W) (g : List U) : Bool := let n := UInt64.ofNat; let s := fun o l => (g.drop o).take l
  let k := (f ⟨0, n (64 + 2 ^ 32), IV, w4 g 0, setId c⟩).1; let ad := fun t l r => n (t + 16 * l + 2 ^ 14 * r)
  let kh := fun l : List U => (chunk f 0 10 0 ((l.length - 1) / 8) (8 * l.length) 0 k l).2; let th := fun l => (kh l).l.take 3
  let climb := fun (adr : Nat → Nat → List U) w i o h => (List.range h).foldl (fun w j =>
    adr (j + 1) (i / 2 ^ (j + 1)) ++ if i.testBit j then s (o + 3 * j) 3 ++ th w else th w ++ s (o + 3 * j) 3) w
  let h := f ⟨0, n (64 + 2 ^ 32 * 10), k, ⟨g[4]!, n 8 ^^^ g[7]!, g[5]!, g[6]!⟩, m⟩; let ix := h.1.a; let fb := val (h.1.bytes.drop 8 ++ h.2.bytes.take 8)
  let tr := (List.range 26).map fun i => let z := fb / 256 ^ i
    (climb (fun j b => [ix, ad 6 j (1024 * i) ^^^ n (2 ^ 14 * b)]) ([ix, ad 5 0 (1024 * i + z % 256)] ++ s (8 + 27 * i) 3) (z % 256) (11 + 27 * i) 8).drop 2
  let x := 0 :: 0 :: th (ix :: ad 7 0 0 :: (tr.take 13).flatten) ++ th (ix :: ad 7 0 1 :: (tr.drop 13).flatten)
  let r := hs.zipIdx.foldr (fun (d, l) (ok, o, i, x) => let y := kh (n i :: (ad 4 l 0 ^^^ g[o]!) :: x.drop 2)
    let dg := (List.range 76).map fun j => if j < 64 then (y.a.toNat / 2 ^ j % 2) + 2 * (y.b.toNat / 2 ^ j % 2)
      else y.c.toNat / 2 ^ (j - 64) % 2 + 2 * (y.c.toNat / 2 ^ (j - 52) % 2)
    let e := (dg ++ [(84 - dg.sum) % 4]).zipIdx.flatMap fun (p, j) => (List.range p).foldr
      (fun u v => th ([n i, ad 1 l u] ++ v ++ [n (2 ^ j), n (2 ^ j / 2 ^ 64)])) (s (o + 1 + 3 * j) 3)
    (ok && g[o]!.toNat % 2 ^ 32 = 0 && dg.sum ≤ 84 && 81 ≤ dg.sum, o + 232 + 3 * d, i / 2 ^ d, climb (fun j b => [n b, ad 3 l j])
      (n i :: ad 2 l 1 :: th (n i :: ad 2 l 0 :: e.take 117) ++ e.drop 117) i (o + 232) d)) (true, 710, ix.toNat, x)
  g.length = 3686 && g[7]!.toNat % 2 ^ 32 = 0 && fb / 2 ^ 208 % 2 ^ 11 = 0 && r.1 && kh r.2.2.2 = key

/-- All that is named beside the chain. -/
structure Claims where (notes : List Note) (signed : List Signed) (plans : List Plan) (accts : List Acct)
namespace Claims
variable (N : Claims) (ch : Chain)
def Fits : Prop := (∀ o ∈ N.notes, o.v < 2 ^ 64) ∧ (∀ s ∈ N.signed, s.Fits) ∧ (∀ q ∈ N.plans, q.Fits) ∧ ∀ a ∈ N.accts, a.t < 2 ^ 64 ∧ a.ks.length ≤ 16
def calls : List Call := (N.notes.flatMap (fun o => o.msgs c ++ (List.range (ch.len / 2 ^ c.lgE + 2)).map (o.nfm c)) ++
  N.signed.flatMap (·.msgs c) ++ N.plans.flatMap (·.msgs c) ++ N.accts.flatMap (·.msgs c)).flatMap fun m => (m.run c).1
/-- Two bundles have one txid; one is mined past its expiry, or departs from named data with its txid or from a named opening of a group. -/
def Dev : Prop := ¬ (ch.bodies.map (·.s.m c)).Nodup ∨ ∃ b ∈ ch.bodies, (0 < b.s.till ∧ b.s.till < b.t) ∨ (b.x + 2) * 2 ^ c.lgE ≤ b.t ∨
  (∃ s ∈ N.signed, s.m c = b.s.m c ∧ s ≠ b.s) ∨ ∃ q ∈ N.plans, ∃ j A, b.s.As[j]? = some A ∧ A = H c 16 ((q.msgs c).headD default).2 ∧
  ¬ (b.x ≤ q.last ∧ q.acts.length = min 4 (b.s.n - 4 * j) ∧ (q.fee ≠ none ↔ j + 1 = b.s.As.length) ∧
    (∀ f ∈ q.fee, b.fee ≤ f.2.2 ∧ f.2.2 ≤ f.2.1 ∧ b.cmF = H c 5 [f.1, A, num (f.2.1 - b.fee)]) ∧ ∀ x ∈ q.acts.zipIdx (4 * j),
    (if x.1.1 then x.1.2.2 ∈ ch.leaves c else (b.pairs[x.2]?).map (·.1) = x.1.2.2) ∧
    ∀ o ∈ N.notes, o.cm c ∈ ch.leaves c → (x.1.1 ∧ x.1.2.2 = o.cm c ↔ b.Shows c x.2 o))
/-- A note of an account is spent, and on no message of the txid that spans its group do max(1, t) places have a signature. -/
def Thf (Sg : W → W → Prop) : Prop := ∃ a ∈ N.accts, ∃ o ∈ N.notes, o.ak = H c 1 ((a.msgs c).headD default).2 ∧ o.cm c ∈ ch.leaves c ∧
  ∃ b ∈ ch.bodies, ∃ i, b.Shows c i o ∧ ¬ ∃ lo hi, ∃ s : List Nat, lo ≤ i / 4 ∧ i / 4 < hi ∧ hi < 2 ^ 64 ∧ s.Nodup ∧ max 1 a.t ≤ s.length ∧
    ∀ p ∈ s, ∃ k ∈ a.ks[p]?, Sg k.1 (H c 20 [b.s.m c, num lo hi])
end Claims
end ReadStatement
