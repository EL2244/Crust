import Run.Value
import Standards.Rfc10032Second

/-! A string is given as bits or as bytes, and a result that may end within a byte has the form of the first
argument of its kind. A variant is given by its family (`128` or `256`) and its degree, where `0` stands for
AEGIS-128L and AEGIS-256. A state is the bytes of its blocks, with `V[j,i]` ordered by `i` first. Arguments outside
a domain give `fail`. Each name begins with `second.`. -/
namespace Run.Rfc10032Second
open Standards Standards.Rfc10032Second

def string : Value → Option Bits
  | .bytes x => bitsOfBytesMsb x
  | .bits x => x
  | _ => none

def fixed (n : Nat) (x : Value) : Option (Vector Bool n) := do vector? n (← string x)

def bytes (X : Bits) : Value := .bytes (bytesOfBitsMsb (first (8 * (X.length / 8)) X))

def like : Value → Bits → Value
  | .bits _ => .bits
  | _ => bytes

def blocks (n : Nat) (x : Value) : Option (Vector Block n) := do vector? n (Split (← fixed (128 * n) x) 128).toList

def lanes (D n : Nat) (x : Value) : Option (Vector (Vector Block n) D) := do
  let b ← blocks (D * n) x
  vector? D (← (List.range D).mapM fun i => vector? n ((b.toList.drop (i * n)).take n))

/-- What the operations need of a variant. -/
structure Variant where
  k : Nat
  mode : Mode k
  read : Value → Option mode.State
  write : mode.State → Value
  Update : mode.State → List Value → Option mode.State
  Encrypt : (t : Nat) → [TagLength t] → Encryption k t
  Decrypt : (t : Nat) → [TagLength t] → Decryption k t
  Mac : (t : Nat) → [TagLength t] → (data : Bits) → (key nonce : Vector Bool k) → data.length ≤ 8 * A_MAX →
    Vector Bool t
  finalizeLanes : Option (mode.State → (t : Nat) → [TagLength t] → (len : Nat) → len < 2 ^ 64 → mode.State × Bits)
  FinalizeMac : Option (mode.State → (t : Nat) → [TagLength t] → (len : Nat) → len < 2 ^ 64 → Vector Bool t)

def variant : Int → Int → Option (Option Variant)
  | 128, 0 => open AEGIS_128L in some <| some {
      k := 128, mode := { R := 256, State, Init, Absorb, Enc, Dec, DecPartial := @DecPartial, Finalize := @Finalize }
      read := blocks 8, write S := bytes S.flatten
      Update S := fun | [M0, M1] => do Update S (← fixed _ M0) (← fixed _ M1) | _ => none
      Encrypt := @Encrypt, Decrypt := @Decrypt, Mac := @Mac, finalizeLanes := none, FinalizeMac := none }
  | 256, 0 => open AEGIS_256 in some <| some {
      k := 256, mode := { R := 128, State, Init, Absorb, Enc, Dec, DecPartial := @DecPartial, Finalize := @Finalize }
      read := blocks 6, write S := bytes S.flatten
      Update S := fun | [M] => do Update S (← fixed _ M) | _ => none
      Encrypt := @Encrypt, Decrypt := @Decrypt, Mac := @Mac, finalizeLanes := none, FinalizeMac := none }
  | 128, .ofNat D => open AEGIS_128X in
    if h : 1 ≤ D ∧ D ≤ 256 then
      have : Degree D := ⟨h⟩
      some <| some {
        k := 128, mode := AEGIS_128X D, read := lanes D 8, write V := bytes V.flatten.flatten
        Update V := fun | [M0, M1] => do Update V (← fixed _ M0) (← fixed _ M1) | _ => none
        Encrypt := @Mode.Encrypt _ (AEGIS_128X D), Decrypt := @Mode.Decrypt _ (AEGIS_128X D), Mac := @Mac D _
        finalizeLanes := some (@finalizeLanes D), FinalizeMac := some (@FinalizeMac D _) }
    else some none
  | 256, .ofNat D => open AEGIS_256X in
    if h : 1 ≤ D ∧ D ≤ 256 then
      have : Degree D := ⟨h⟩
      some <| some {
        k := 256, mode := AEGIS_256X D, read := lanes D 6, write V := bytes V.flatten.flatten
        Update V := fun | [M] => do Update V (← fixed _ M) | _ => none
        Encrypt := @Mode.Encrypt _ (AEGIS_256X D), Decrypt := @Mode.Decrypt _ (AEGIS_256X D), Mac := @Mac D _
        finalizeLanes := some (@finalizeLanes D), FinalizeMac := some (@FinalizeMac D _) }
    else some none
  | _, _ => none

/-- An operation whose first arguments give a variant. -/
def onVariant (name : String) (f : Variant → List Value → Option (List Value)) : Op :=
  (name, fun
    | .int family :: .int D :: args =>
      match variant family D with
      | some (some X) => f X args
      | some none => some [.fail]
      | none => none
    | _ => none)

/-- An operation whose next argument is the length of the tag. -/
def onTag (name : String) (f : Variant → (t : Nat) → TagLength t → List Value → Option (List Value)) : Op :=
  onVariant name fun
    | X, .int (.ofNat t) :: args => if h : t = 128 ∨ t = 256 then f X t ⟨h⟩ args else some [.fail]
    | _, _ => none

/-- An algorithm of Table 2. -/
def onRegistry (name : String)
    (f : (X : Rfc5116.AEAD) → Vector Standards.Byte X.K_LEN → Bytes → Bytes → Bytes → Option Bytes) : Op :=
  (name, fun
    | [.int (.ofNat id), .int (.ofNat t), .bytes K, .bytes N, .bytes P, .bytes A] =>
      if h : t = 128 ∨ t = 256 then
        match @registry t ⟨h⟩ id with
        | some X => do some [((f X (← vector? _ K) N P A).map .bytes).getD .fail]
        | none => some [.fail]
      else some [.fail]
    | _ => none)

def ops : List Op := List.map (fun (name, f) => ("second." ++ name, f)) [
  ("and", fun
    | [.bits a, .bits b] => do some [.bits ((← vector? a.length a) &&& (← vector? a.length b)).toList]
    | _ => none),
  ("bits", fun | [.bytes x] => do some [.bits (bits (← vector? x.length x))] | _ => none),
  ("LE64", fun | [.int (.ofNat x)] => if h : _ then some [bytes (LE64 x h)] else some [.fail] | _ => none),
  ("Byte", fun
    | [.int (.ofNat x)] => if h : _ then some [.bits (Rfc10032Second.Byte x h)] else some [.fail]
    | _ => none),
  ("Zeros", fun | [.int (.ofNat n)] => some [.bits (Zeros n)] | _ => none),
  ("ZeroPad", fun | [.bits x, .int (.ofNat (n + 1))] => some [.bits (ZeroPad x (n + 1))] | _ => none),
  ("ZeroPadBlock", fun
    | [.bits x, .int (.ofNat (n + 1))] => if h : _ then some [.bits (ZeroPadBlock x (n + 1) h)] else some [.fail]
    | _ => none),
  ("Truncate", fun
    | [.bits x, .int (.ofNat n)] => if h : _ then some [.bits (Truncate x n h)] else some [.fail]
    | _ => none),
  ("Tail", fun
    | [.bits x, .int (.ofNat n)] => if h : _ then some [.bits (Tail x n h)] else some [.fail]
    | _ => none),
  ("Split", fun
    | [.bits x, .int (.ofNat (n + 1))] => some ((Split x (n + 1)).toList.map (.bits ·.toList))
    | _ => none),
  ("SplitInTwo", fun
    | [.bits x, .int (.ofNat (n + 1))] =>
      if h : _ then let (a, b) := SplitInTwo x (n + 1) h; some [.bits a, .bits b] else some [.fail]
    | _ => none),
  ("AESRound", fun | [x, rk] => do some [bytes (AESRound (← fixed _ x) (← fixed _ rk))] | _ => none),
  -- The function doubles its state.
  ("Repeat", fun | [.int (.ofNat n), .int S] => some [.int (Repeat n (2 * ·) S)] | _ => none),
  ("CtEq", fun
    | [.bits a, .bits b] => do some [.bits [CtEq (← vector? a.length a) (← vector? a.length b)]]
    | _ => none),
  ("C", fun | [] => some [bytes C0, bytes C1] | _ => none),
  ("limits", fun
    | [] => some ([P_MAX, A_MAX, C_MAX 128, C_MAX 256, AEGIS_128L.K_LEN, AEGIS_128L.N_MAX, AEGIS_256.K_LEN,
        AEGIS_256.N_MAX].map fun n : Nat => .int n)
    | _ => none),
  ("ctx", fun
    | [.int (.ofNat D)] =>
      if h : 1 ≤ D ∧ D ≤ 256 then some ((List.finRange D).map fun i => bytes (@ctx D ⟨h⟩ i)) else some [.fail]
    | _ => none),
  ("concat", fun xs => do
    let v ← vector? xs.length (← xs.mapM (fixed 128))
    some [bytes (concat fun i : Fin xs.length => v[i])]),
  ("addContext", fun
    | [.int (.ofNat D), V] => do
      if h : 1 ≤ D ∧ D ≤ 256 then some [bytes (@AEGIS_256X.addContext D ⟨h⟩ (← lanes D 6 V)).flatten.flatten]
      else some [.fail]
    | _ => none),
  ("rates", fun
    | [] => some ([AEGIS_128X2.R, AEGIS_128X4.R, AEGIS_256X2.R, AEGIS_256X4.R].map fun n : Nat => .int n)
    | _ => none),
  ("combined_ct", fun
    | [.bits ct, .bits tag] => do some [.bits (combined_ct (← vector? ct.length ct) (← vector? tag.length tag))]
    | _ => none),
  onVariant "Update" fun
    | X, S :: M => do some [X.write (← X.Update (← X.read S) M)]
    | _, _ => none,
  onVariant "Init" fun
    | X, [key, nonce] => do some [X.write (X.mode.Init (← fixed _ key) (← fixed _ nonce))]
    | _, _ => none,
  onVariant "Absorb" fun
    | X, [S, ai] => do some [X.write (X.mode.Absorb (← X.read S) (← fixed _ ai))]
    | _, _ => none,
  onVariant "Enc" fun
    | X, [S, xi] => do let (S, ci) := X.mode.Enc (← X.read S) (← fixed _ xi); some [X.write S, bytes ci]
    | _, _ => none,
  onVariant "Dec" fun
    | X, [S, ci] => do let (S, xi) := X.mode.Dec (← X.read S) (← fixed _ ci); some [X.write S, bytes xi]
    | _, _ => none,
  onVariant "DecPartial" fun
    | X, [S, .bits cn] => do
      if h : _ then
        let (S, xn) := X.mode.DecPartial (← X.read S) (first cn.length cn) h
        some [X.write S, .bits xn]
      else some [.fail]
    | _, _ => none,
  onTag "Finalize" fun
    | X, t, _, [S, .int (.ofNat a), .int (.ofNat m)] => do
      if h : _ then some [bytes (X.mode.Finalize (← X.read S) t a m h)] else some [.fail]
    | _, _, _, _ => none,
  onTag "Encrypt" fun
    | X, t, _, [msg, ad, key, nonce] => do
      let (m, a) := (← string msg, ← string ad)
      if h : _ then
        let (ct, tag) := X.Encrypt t m a (← fixed _ key) (← fixed _ nonce) h
        some [like msg ct, bytes tag]
      else some [.fail]
    | _, _, _, _ => none,
  onTag "Decrypt" fun
    | X, t, _, [ct, tag, ad, key, nonce] => do
      let (c, a) := (← string ct, ← string ad)
      if h : _ then
        match X.Decrypt t c (← fixed _ tag) a (← fixed _ key) (← fixed _ nonce) h with
        | some msg => some [like ct msg]
        | none => some [.fail]
      else some [.fail]
    | _, _, _, _ => none,
  onTag "Stream" fun
    | X, t, _, .int (.ofNat len) :: key :: rest => do
      let nonce ← match rest with
        | [] => some none
        | [nonce] => some <$> fixed _ nonce
        | _ => none
      if h : _ then some [.bits (Stream (X.Encrypt t) len (← fixed _ key) nonce h)] else some [.fail]
    | _, _, _, _ => none,
  onTag "Mac" fun
    | X, t, _, [data, key, nonce] => do
      let data ← string data
      if h : _ then some [bytes (X.Mac t data (← fixed _ key) (← fixed _ nonce) h)] else some [.fail]
    | _, _, _, _ => none,
  -- The value of `tags` in a run of `Mac`.
  onTag "tags" fun
    | X, t, _, [data, key, nonce] => do
      let data ← string data
      let V := (Split (ZeroPad data X.mode.R) X.mode.R).toList.foldl X.mode.Absorb
        (X.mode.Init (← fixed _ key) (← fixed _ nonce))
      if h : _ then some [bytes ((← X.finalizeLanes) V t data.length h).2] else some [.fail]
    | _, _, _, _ => none,
  onTag "finalizeLanes" fun
    | X, t, _, [V, .int (.ofNat len)] => do
      if h : _ then
        let (V, tags) := (← X.finalizeLanes) (← X.read V) t len h
        some [X.write V, bytes tags]
      else some [.fail]
    | _, _, _, _ => none,
  onTag "FinalizeMac" fun
    | X, t, _, [V, .int (.ofNat len)] => do
      if h : _ then some [bytes ((← X.FinalizeMac) (← X.read V) t len h)] else some [.fail]
    | _, _, _, _ => none,
  onRegistry "encrypt" fun X K N P A => (X.tryEncrypt K N P A).map (·.toList),
  onRegistry "decrypt" fun X K N C A => X.tryDecrypt K N A C,
  ("parameters", fun
    | [.int (.ofNat id), .int (.ofNat t)] =>
      if h : t = 128 ∨ t = 256 then
        match @registry t ⟨h⟩ id with
        | some X => some ([X.K_LEN, X.P_MAX, X.A_MAX, X.N_MIN, X.N_MAX, X.C_MAX, X.C_LEN 0].map fun n : Nat => .int n)
        | none => some [.fail]
      else some [.fail]
    | _ => none)]

end Run.Rfc10032Second
