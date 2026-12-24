import Validator.Spec
import Validator.Aes
/-! Keys, signed data, plans, accounts; the two losses. -/
namespace ByteValidator
variable (c : Cfg)
/-- What a txid m covers: net is pid (the parameter id), 0 and the branch's name; tp the clear part less evidence; outs the outputs less change. -/
structure Signed where
  (n R ex : Nat) (vbal : Int) (net tp : Str) (as outs parts : List Str)
  deriving DecidableEq
def fmc (i : Nat) (d : Str) : Str := frame 31 i d
namespace Signed
variable (s : Signed)
def Fits : Prop := (0 < s.n ∧ s.n < 2 ^ 16 ∧ s.R < 2 ^ 16 ∧ s.ex < 2 ^ 64 ∧ s.vbal.natAbs < 2 ^ 63 ∧ s.tp.length < 2 ^ 38) ∧
  s.as.map List.length = .replicate ((s.n + 1) / 2) 32 ∧ s.outs.map List.length = .replicate (s.n - 1) 62 ∧
  s.parts.length = s.n ∧ s.net.length = 64 ∧ ∀ p ∈ s.parts, p.length < 2 ^ 38
def tpc : Str := fmc (2 ^ 38 + s.tp.length) (le 8 s.ex ++ s.tp)
def txc : Str := let d := ([s.net, le 4 (s.n + 65536 * s.R), le 8 (s.vbal % 2 ^ 64).toNat, (H s.tpc).take 32] ++ s.as ++ s.outs ++
  s.parts.map fun p => (H (fmc p.length p)).take 32).flatten; frame 16 d.length d
def m : Str := (H s.txc).take 32
def calls : List Str := s.txc :: s.tpc :: s.parts.map fun p => fmc p.length p
/-- The word that names the first clear input. -/
def id : Str := if s.tp.getD 1 0 = 0 then zero 64 else (s.tp.drop 2).take 38 ++ zero 25 ++ [1]
end Signed
/-- The signed data of a form, read as in Form.clear; all forms of a chain with theirs. -/
def Form.signed (f : Form) : Rd Signed := do
  let ps ← f.pl.mapM fun x => do let t ← get 5 (min 20 x); return (← get 6 (x - 20)) ++ t
  let tp ← if f.tl = 0 then pure [] else do
    let ro ← num 7 1; let i ← num 7 1; let ids ← get 7 (38 * i); let o ← num 7 1; let out ← get 7 (52 * o)
    let _ ← get 7 ((if ro = 1 then 164 else if ro = 0 then 0 else 64) + 64 * i); pure (le 1 ro ++ le 1 i ++ ids ++ le 1 o ++ out)
  return ⟨f.n, if f.w / 2 ^ 66 % 4 = 3 then f.x / 4096 + 1 else min ((f.n + 1) / 2) c.rs, f.ex, f.vbal, c.pid ++ 0 :: c.bd, tp,
    f.as, f.cms.tail, ps⟩
def txsOf (b : Str) (t : Nat) : Rd (List (Form × Signed)) := do (← forms c t b.length).mapM fun f => (f, ·) <$> f.signed c
def txs (bs : List Str) : Option (List (Form × Signed)) := (·.flatten) <$> bs.zipIdx.mapM fun (b, t) => cols b >>= (txsOf c b t).run'
/-- An opening of the word B of group g of n actions: change w - fee on ow, the inputs c0, c1; hd holds th, sm, acc, rem. -/
structure Plan where
  (hd ow id c0 c1 kd : Str) (n g w cap lmax : Nat)
namespace Plan
variable (q : Plan)
def Fits : Prop := [q.hd, q.ow, q.id, q.c0, q.c1, q.kd].map List.length = [44, 64, 64, 64, 64, 64] ∧ q.n < 4096 ∧ q.g < 2048 ∧
  q.w < 2 ^ 64 ∧ q.cap < 2 ^ 64 ∧ q.lmax < 2 ^ 64
def fe : Str := two 15 0 q.ow (le 8 q.w ++ le 8 q.cap ++ le 8 q.lmax)
def D0 : Str := two 15 1 (H q.fe) q.id
def D1 : Str := two 14 1 (H q.D0) q.c0
def D2 : Str := two 14 2 (H q.D1) q.c1
def D3 : Str := two 14 3 (H q.D2) q.kd
def B : Str := two 13 (q.n + 4096 * q.g) q.hd (H q.D3)
def calls : List Str := [q.fe, q.D0, q.D1, q.D2, q.D3, q.B, two 12 0 (H q.B) []]
end Plan
/-- A place of an account: a key's word Y with its upgrade word, a pad, or any leaf. -/
inductive Place | key (Y uw : Str) | pad | raw (x : Str)
def vkc (Y : Str) : Str := frame 1 56 (le 8 1 ++ Y)
def subc (k i : Nat) (a b : Str) : Str := two 31 (k * 2 ^ 40 + i) a b
def Place.calls (p : Nat) : Place → List Str | key Y uw => [two 2 0 (H (vkc Y)) uw, vkc Y] | pad => [subc 3 p [] []] | raw _ => []
def Place.leaf (p : Nat) : Place → Str | raw x => x | a => H ((a.calls p).headD [])
/-- t of 16 places must approve; kd = H po; bl opens the word ak of a note on the account. -/
structure Acct where
  (t : Nat) (hv bl : Str) (pl : Nat → Place)
namespace Acct
variable (a : Acct)
def node : Nat → Nat → Str
  | 0, p => (a.pl p).leaf p
  | d + 1, p => H (subc 2 (d + 1) (node d (2 * p)) (node d (2 * p + 1)))
def po : Str := subc 1 (2 ^ a.t - 1) (a.node 4 0) a.hv
def akc : Str := two 3 0 a.bl (H a.po)
def Fits : Prop := a.t ≤ 16 ∧ a.hv.length = 64 ∧ a.bl.length = 32 ∧
  ∀ p < 16, (a.node 0 p).length = 64 ∧ ∀ Y r, a.pl p = .key Y r → Y.length = 48 ∧ r.length = 64
end Acct
/-- All that the program names. -/
structure Claims where
  (notes : List Note) (signed : List Signed) (plans : List Plan) (accts : List Acct)
namespace Claims
variable (N : Claims) (ch : Chain) (tx : List (Form × Signed))
def Fits : Prop := (∀ o ∈ N.notes, o.Fits) ∧ (∀ s ∈ N.signed, s.Fits) ∧ (∀ q ∈ N.plans, q.Fits) ∧ ∀ a ∈ N.accts, a.Fits
/-- Two forms have one txid; or a form is mined past its expiry or its anchor's life, or departs from named data with its txid,
or from a named opening of one of its words a_g. -/
def Dev : Prop := ¬ (tx.map (·.2.m)).Nodup ∨ ∃ z ∈ tx, (0 < z.2.ex ∧ z.2.ex < z.1.t ∨ z.1.l + c.life ≤ z.1.t) ∨
  (∃ s ∈ N.signed, s.m = z.2.m ∧ s ≠ z.2) ∨ ∃ q ∈ N.plans, ∃ g : Nat,
  z.1.as[g]? = name (H q.B) ∧ ¬ (q.n = z.1.n ∧ q.g = g ∧ q.id = z.2.id ∧ z.1.l ≤ q.lmax ∧
    (g = 0 → z.1.fee ≤ q.cap ∧ z.1.fee ≤ q.w ∧ z.1.cms[0]? = (H (cmc c q.ow ((H (z.1.alc 0)).take 32) 0 (q.w - z.1.fee))).take 62) ∧
    ∀ o ∈ N.notes, ∀ j < 2, ((if j = 0 then q.c0 else q.c1) = wd (o.cm c) 0 ↔ z.1.Shows c (2 * g + j) o) ∧
      (z.1.Shows c (2 * g + j) o → ¬ ch.Live c o))
/-- A note of an account is spent under txid m, while all but fewer than t places are pads or keys that are clean for m. -/
def Thf (Clean : Str → Str → Prop) : Prop := ∃ a ∈ N.accts, ∃ o ∈ N.notes, o.ak = H a.akc ∧ ∃ z ∈ tx, ∃ i, z.1.Shows c i o ∧
  ∃ dirty : List Nat, dirty.length < a.t ∧ ∀ p < 16, p ∈ dirty ∨ a.pl p = .pad ∨ ∃ Y r, a.pl p = .key Y r ∧ Clean Y z.2.m
/-- Strings that anyone hashes from the chain and the names. -/
inductive Pub : Str → Prop
  | chain {s} : ch.Pub c N.notes s → Pub s
  | signed {x s} : x ∈ N.signed ++ tx.map (·.2) → s ∈ x.calls → Pub s
  | plan {q s} : q ∈ N.plans → s ∈ q.calls → Pub s
  | acct {a p d s} : a ∈ N.accts → p < 16 → d < 4 →
      s ∈ a.akc :: a.po :: subc 2 (d + 1) (a.node d (2 * p)) (a.node d (2 * p + 1)) :: (a.pl p).calls p → Pub s
end Claims
end ByteValidator
