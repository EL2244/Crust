import Validator.ValidatorParts.More
/-! Addresses of clear coins, the evidence in blocks, the loss. -/
namespace ByteValidator
variable (c : Cfg)
def tqc (i : Nat) (d : Str) : Str := frame 31 (2 * 2 ^ 48 + 2 ^ 40 * i + d.length) d
def h32 (s : Str) : Str := (H s).take 32
/-- The halves of an address: on the account kd; unused; on the signing key p (pk, then a word), whose label lsc is signed beside m, in the context "pq clear". -/
def ringc (b kd : Str) : Str := tqc 0 (b ++ c.pid ++ kd)
def lsc (p : Str) : Str := tqc 1 (1 :: p)
def sigc (b p : Str) : Str := tqc 4 (b ++ h32 (lsc p))
/-- The evidence of each form, with its n; the strings that either route hashes from it, for input j from the end. -/
def Form.ev (f : Form) : Rd (Nat × Str) := do
  let k := min f.tl 1; let ro ← num 7 k; let i ← num 7 k; let _ ← get 7 (38 * i); let _ ← num 7 k >>= fun o => get 7 (52 * o)
  return (f.n, ← get 7 ((if ro = 1 then 164 else if ro = 0 then 0 else 64) + 64 * i))
def evs (bs : List Str) : Option (List (Nat × Str)) :=
  (·.flatten) <$> bs.zipIdx.mapM fun (b, t) => cols b >>= (forms c t b.length >>= (·.mapM Form.ev)).run'
def evc (n : Nat) (e : Str) (j : Nat) : List Str := let s := fun o l => (e.drop o).take l; let b := s (e.length - 64 * j) 32
  let o := s (e.length - 64 * j + 32) 32; let D := two 14 3 (s 36 64) (s 100 64); let B := two 13 n (s 0 32 ++ zero 8 ++ s 32 4) (H D)
  let x := ringc c b (s 100 64); let y := sigc b (s 0 64)
  [D, B, two 12 0 (H B) [], x, y, lsc (s 0 64), tqc 2 (h32 x ++ o), tqc 2 (o ++ h32 y)]
/-- A named account a (bl is its word b) and a named note o, read as a signing key (ak is p, nk b), open an address; either half may be unused. -/
def Claims.Opens (N : Claims) (a : Acct) (o : Note) (x y : Str) := (a, o) ∈ N.accts.zip N.notes ∧
  x ∈ [ringc c a.bl (H a.po), tqc 5 a.bl] ∧ y ∈ [sigc o.nk o.ak, tqc 5 o.nk]
def Claims.Clear (N : Claims) (bs : List Str) (s : Str) : Prop := (∃ l ∈ evs c bs, ∃ z ∈ l, ∃ j < 256, s ∈ evc c z.1 z.2 j) ∨
  ∃ a o x y, N.Opens c a o x y ∧ s ∈ [x, y, lsc o.ak, tqc 2 (h32 x ++ h32 y)]
/-- A coin on such an address is taken under txid m; the key half is unused, or no column 11 holds its signature on m; the ring half is unused, or short of t. -/
def Claims.Grab (N : Claims) (bs : List Str) (ch : Chain) (Clean : Str → Str → Prop) : Prop :=
  ∃ a o x y, N.Opens c a o x y ∧ ∃ u ∈ ch.moves, ∃ k ∈ (u.2.coins u.1).zip u.2.out, k.2.drop 20 = h32 (tqc 2 (h32 x ++ h32 y)) ∧
    ∃ v ∈ ch.moves, k.1.1 ∈ v.2.ids ∧ let m := h32 (v.2.calls.headD [])
    (y = tqc 5 o.nk ∨ ∀ b ∈ bs, ∀ s ∈ cols b, ∀ i, ¬ RefusalTests.slh (o.ak.take 32) (ascii "pq clear") (m ++ h32 (lsc o.ak))
      (((s.getD 11 []).drop (17088 * i)).take 17088)) ∧ (x = tqc 5 a.bl ∨
      ∃ dirty : List Nat, dirty.length < a.t ∧ ∀ p < 16, p ∈ dirty ∨ a.pl p = .pad ∨ ∃ Y r, a.pl p = .key Y r ∧ Clean Y m)
/-- Each form makes coins of the value that it takes, plus vbal. -/
def Chain.Even (ch : Chain) := ∀ z ∈ ch.txs, ∃ v ∈ ch.moves, v.2.calls.head? = z.2.txc ∧ ∃ l ⊆ ch.moves.flatMap fun u => u.2.coins u.1,
  l.map (·.1) = v.2.ids ∧ (((v.2.coins 0).map (·.2)).sum : Nat) = ((l.map (·.2)).sum : Nat) + z.2.vbal
end ByteValidator
