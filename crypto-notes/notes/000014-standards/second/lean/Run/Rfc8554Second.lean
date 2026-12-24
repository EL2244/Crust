import Run.Value
import Standards.Rfc8554Second

/-! Parameter sets are given by their typecodes, and a draw as bytes or as `fail`. Each name begins with `second.`.
The private-use typecodes from 0xDDDDDDDD stand for trees of heights 0 to 3, which are soon exhausted. -/
namespace Run.Rfc8554Second
open Standards Standards.Rfc8554Second

def u32? (t : Nat) : Option U32 := if h : t < 2 ^ 32 then some ⟨t, h⟩ else none
def fin? (k t : Nat) : Option (Fin k) := if h : t < k then some ⟨t, h⟩ else none
def draw : Value → HSS.Draw
  | .bytes x, k => vector? k x
  | _, _ => none
def orFail {α : Type} (f : α → List Value) (x : Option α) : Option (List Value) := some ((x.map f).getD [.fail])
def one {k : Nat} (x : Vector Byte k) : List Value := [.bytes x]
def flag (b : Bool) : Option (List Value) := some [.int b.toNat]

def otsKey [LMOTS.Params] (I : Bytes) (q : Nat) (x : Bytes) : Option LMOTS.PrivateKey := do
  LMOTS.privateKey (← vector? 16 I) (← u32? q) fun i => vector? _ ((x.drop (LMOTS.n * i)).take LMOTS.n)

/-- The draws of Appendix A. -/
def keyDraws (P : HSS.Params) (I SEED : Value) : HSS.KeyDraws where
  I := draw I 16
  x q i k := do
    let ⟨_O, _P⟩ := P
    vector? k (A.x (← draw I 16) (← draw SEED _) (← fin? _ q) (← fin? _ i))

/-- Runs commands in turn: `0 i q` sets the leaf number of level `i`, `1 i I SEED` and `2 i C` set its draws, `3` makes
the key pair, and `4 msg` signs. A signature is given whole if `whole`, and otherwise by its SHA-256 digest. It is
followed by the leaf numbers of the next key, or by -1 if there is none. -/
def session {L : Nat} [HSS.Levels L] (whole : Bool) (P : Vector HSS.Params L) (random : Vector (Value × Value) L)
    (C : Vector Value L) (key : Option (HSS.PrivateKey L)) : List Value → Option (List Value)
  | [] => some []
  | .int 0 :: .int (.ofNat i) :: .int (.ofNat q) :: rest => do
    let key ← key
    let i ← fin? L i
    let { ots, lms, key := k } := key.prv[i]
    session whole P random C (some { key with prv := key.prv.set i { ots, lms, key := { k with q := ← fin? _ q } } }) rest
  | .int 1 :: .int (.ofNat i) :: I :: SEED :: rest => session whole P (random.setIfInBounds i (I, SEED)) C key rest
  | .int 2 :: .int (.ofNat i) :: c :: rest => session whole P random (C.setIfInBounds i c) key rest
  | .int 3 :: rest => do
    match HSS.keyPair P (fun i => keyDraws P[i] random[i].1 random[i].2) fun i => draw C[i.val] with
    | none => (.fail :: ·) <$> session whole P random C key rest
    | some (pub, key) => (.bytes pub :: ·) <$> session whole P random C (some key) rest
  | .int 4 :: .bytes msg :: rest => do
    match HSS.interface (← key) msg (fun i => keyDraws P[i] random[i].1 random[i].2) fun i => draw C[i] with
    | none => (.fail :: ·) <$> session whole P random C key rest
    | some (S, next) =>
      let S ← if whole then some S else if h : _ then some (Fips180.SHA256.bytes S h).toList else none
      let qs := next.elim [-1] fun k => k.prv.toList.map fun prv => ((@LMS.PrivateKey.q prv.lms prv.ots prv.key).val : Int)
      (.bytes S :: qs.map .int ++ ·) <$> session whole P random C next rest
  | _ => none

def small : List LMS.Params := (List.finRange 4).map fun h : Fin 4 =>
  { type := ⟨0xDDDDDDDD + h.val, by omega⟩, hash := Fips180.SHA256.bytes, m := 32, h, range := by simp; omega }

variable (table1 : List LMOTS.Params) (table2 : List LMS.Params)

def ots (t : Nat) : Option LMOTS.Params := do LMOTS.lookup table1 (← u32? t)
def lms (t : Nat) : Option LMS.Params := do LMS.lookup table2 (← u32? t)

def levels : List Value → Option (List HSS.Params)
  | [] => some []
  | .int (.ofNat t) :: .int (.ofNat o) :: rest => do some (⟨← ots table1 o, ← lms table2 t⟩ :: (← levels rest))
  | _ => none

def hss (whole : Bool) : List Value → Option (List Value)
  | .int (.ofNat L) :: rest => do
    if h : 1 ≤ L ∧ L ≤ 8 then
      have : HSS.Levels L := ⟨h⟩
      let P ← vector? L (← levels table1 table2 (rest.take (2 * L)))
      session whole P (.replicate L (.fail, .fail)) (.replicate L .fail) none (rest.drop (2 * L))
    else some [.fail]
  | _ => none

def parser (f : HSS.Parser Bytes) : List Value → Option (List Value)
  | [.bytes S] => orFail (fun (x, rest) => [.bytes x, .bytes rest]) (f S)
  | _ => none

def tabled : List Op := [
  ("LMOTS.Params", fun
    | [.int (.ofNat t), .bytes M] => do
      let some P := ots table1 t | some [.fail]
      if h : _ then some ([P.n, P.w, P.p, P.ls, LMOTS.sig_len].map (fun x : Nat => Value.int x) ++ one (LMOTS.H M h)) else none
    | _ => none),
  ("LMS.Params", fun
    | [.int (.ofNat t), .bytes M] => do
      let some P := lms table2 t | some [.fail]
      if h : _ then some ([P.m, P.h].map (fun x : Nat => Value.int x) ++ one (LMS.H M h)) else none
    | _ => none),
  ("Cksm", fun
    | [.int (.ofNat t), .bytes S] => do let _O ← ots table1 t; some [.int (LMOTS.Cksm (← vector? _ S)).toNat]
    | _ => none),
  -- The private key as a string, and the public key.
  ("LMOTS.keys", fun
    | [.int (.ofNat t), .bytes I, .int (.ofNat q), .bytes x] => do
      let _O ← ots table1 t
      orFail (fun key => one key.string ++ one (LMOTS.publicKey key)) (otsKey I q x)
    | _ => none),
  ("LMOTS.sign", fun
    | [.int (.ofNat t), .bytes I, .int (.ofNat q), .bytes x, .bytes M, C] => do
      let _O ← ots table1 t
      orFail one (LMOTS.sign (← otsKey I q x) M (draw C _))
    | _ => none),
  ("LMOTS.verify", fun | [.bytes K, .bytes M, .bytes S] => flag (LMOTS.verify table1 K M S) | _ => none),
  -- The signature by one leaf of a key made as in Appendix A.
  ("A.sign", fun
    | [.int (.ofNat t), .int (.ofNat o), .bytes I, .bytes SEED, .int (.ofNat q), .bytes M, C] => do
      let _O ← ots table1 o; let _P ← lms table2 t
      let (I, SEED, q') := (← vector? 16 I, ← vector? _ SEED, ← fin? _ q)
      orFail one (LMOTS.sign (← LMOTS.privateKey I (← u32? q) fun i => some (A.x I SEED q' i)) M (draw C _))
    | _ => none),
  -- The public key by 5.3, and its root by Appendix C.
  ("LMS.publicKey", fun
    | [.int (.ofNat t), .int (.ofNat o), I, SEED] => do
      let _O ← ots table1 o; let _P ← lms table2 t
      let some key := A.privateKey (draw I _) (draw SEED _) | some [.fail]
      some (one (LMS.publicKey key) ++ one (← C.public_key key.I (LMS.OTS_PUB_HASH key)) ++ [Value.int key.q])
    | _ => none),
  ("LMS.sign", fun
    | [.int (.ofNat t), .int (.ofNat o), I, SEED, .int (.ofNat q), .bytes M, C] => do
      let _O ← ots table1 o; let _P ← lms table2 t
      let key ← A.privateKey (draw I _) (draw SEED _)
      orFail (fun (S, next) => one S ++ [Value.int next.q]) (LMS.sign { key with q := ← fin? _ q } M (draw C _))
    | _ => none),
  ("LMS.verify", fun | [.bytes K, .bytes M, .bytes S] => flag (LMS.verify table1 table2 K M S) | _ => none),
  ("HSS.session", hss table1 table2 false),
  ("HSS.whole", hss table1 table2 true),
  ("HSS.verify", fun | [.bytes K, .bytes M, .bytes S] => flag (HSS.verify table1 table2 K M S) | _ => none),
  ("lms_signature", parser (HSS.XDR.lms_signature table1 table2)),
  ("lms_public_key", parser (HSS.XDR.lms_public_key table2)),
  ("SigSize", fun args => do
    let top :: lower ← levels table1 table2 args | none
    some [.int (HSS.SigSize top lower)])]

def general : List Op := [
  ("u8str", fun | [.int (.ofNat X)] => orFail one (if h : _ then some (u8str X h) else none) | _ => none),
  ("u16str", fun | [.int (.ofNat X)] => orFail one (if h : _ then some (u16str X h) else none) | _ => none),
  ("u32str", fun | [.int (.ofNat X)] => orFail one (if h : _ then some (u32str X h) else none) | _ => none),
  ("strTou32", fun | [.bytes S] => do some [.int (strTou32 (← vector? _ S))] | _ => none),
  ("byte", fun
    | [.bytes S, .int (.ofNat i)] => orFail (fun b => [.bytes [b]]) (if h : _ then some (byte S i h) else none)
    | _ => none),
  ("bytes", fun
    | [.bytes S, .int (.ofNat i), .int (.ofNat j)] =>
      orFail one (if h : _ then some (bytes S i j (s := j + 1 - i) h) else none)
    | _ => none),
  ("coef", fun
    | [.bytes S, .int (.ofNat i), .int (.ofNat w)] =>
      orFail (fun a : Nat => [.int a]) (if h : _ then some (coef S i w h) else none)
    | _ => none),
  ("B", fun
    | [.int (.ofNat n), .int (.ofNat (w + 1))] =>
      some [.int (B.u n (w + 1)), .int (B.v n (w + 1)), .int (B.ls n (w + 1)), .int (B.p n (w + 1))]
    | _ => none)]

def ops : List Op := (general ++ tabled LMOTS.Table1 (LMS.Table2 ++ small)).map fun (name, f) => ("second." ++ name, f)

end Run.Rfc8554Second
