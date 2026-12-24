import Run.Value
import Standards.Fips180.Fast
import Standards.Fips197.Fast
import Standards.Rfc8645Second

/-! A string is given as bits or as bytes, and a result is in bytes if its length allows. An operation on a cipher
begins with the block size, 0 for AES, and the key. A refusal gives `fail` and its number. -/
namespace Run.Rfc8645Second
open Standards Standards.Fips197 Standards.Rfc8645Second

def string : Value → Option (Σ s, V s)
  | .bits x => some ⟨x.length, .ofNat _ (natOfBitsMsb x)⟩
  | .bytes x => some ⟨8 * x.length, .ofNat _ (natOfBytesBE x)⟩
  | _ => none

def sized (s : Nat) (v : Value) : Option (V s) := do
  let ⟨s', X⟩ ← string v
  if h : s' = s then some (X.cast h) else none

def value {s : Nat} (X : V s) : Value :=
  if 8 ∣ s then .bytes (bytesBE (n := s / 8) (X.setWidth _)) else .bits (bitsMsb X)

def result {α : Type} (f : α → List Value) : Except Refusal α → Option (List Value)
  | .ok x => some (f x)
  | .error e => some [.fail, .int e.ctorIdx]

def one {s : Nat} : Except Refusal (V s) → Option (List Value) := result ([value ·])

def lift {κ : Nat} (F : Block → Vector Byte κ → Block) (K : V (8 * κ)) (X : V 128) : V 128 :=
  .ofNat _ (natOfBytesBE (F (bytesBE (n := 16) X) (bytesBE K)))

/-- AES, or a permutation of no strength for other sizes. -/
def cipher (n k : Nat) : Option Cipher :=
  if n = 0 then
    if k = 128 then some ⟨8 * 16, 128, lift AES_128, lift INVAES_128, by decide⟩
    else if k = 192 then some ⟨8 * 24, 128, lift AES_192, lift INVAES_192, by decide⟩
    else if k = 256 then some ⟨8 * 32, 128, lift AES_256, lift INVAES_256, by decide⟩ else none
  else if h : _ then
    let a (K : V k) : V n := .ofNat n (K.toNat % (2 ^ n - 1))
    let b (K : V k) : V n := .ofNat n (K.toNat * K.toNat / 32)
    some ⟨k, n, fun K X => ((X + a K).rotateLeft 3 ^^^ b K) + a K,
      fun K Y => ((Y - a K) ^^^ b K).rotateRight 3 - a K, h⟩
  else none

def withCipher (f : (B : Cipher) → V B.k → List Value → Option (List Value)) : List Value → Option (List Value)
  | .int (.ofNat n) :: K :: rest => do
    let B ← cipher n (← string K).1
    f B (← sized _ K) rest
  | _ => none

/-- A section size that 6.2.1 excludes gives `fail`. -/
def withSize (f : (B : Cipher) → V B.k → Size B.n → List Value → Option (List Value)) := withCipher fun B K => fun
  | .int (.ofNat N) :: rest => if h : _ then f B K ⟨N, h⟩ rest else some [.fail]
  | _ => none

def withSizes (f : (B : Cipher) → V B.k → Size B.n → Size B.n → List Value → Option (List Value)) :=
  withSize fun B K N => fun
    | .int (.ofNat T) :: rest => if h : _ then f B K N ⟨T, h⟩ rest else some [.fail]
    | _ => none

/-- SHA-256 or SHA-512 by the length of the output, a key and labels. -/
def withExpansion (f : (F : Expansion) → F.Key → (Bytes → Option F.Label) → List Value → Option (List Value)) :
    List Value → Option (List Value)
  | .int L :: .bytes K :: rest =>
    let H := if L = 32 then Fips180.SHA256.bytes else Fips180.SHA512.bytes
    if h : _ then do
      f ⟨H, K.length, h⟩ (← vector? _ K) (fun l => if h : _ then some ⟨l, h⟩ else none) rest
    else some [.fail]
  | _ => none

instance (L l q) : Decidable (Explicit L l q) := by unfold Explicit; infer_instance
instance (L m q) : Decidable (Implicit L m q) := by unfold Implicit; infer_instance
instance (L N l q) : Decidable (ExplicitInternal L N l q) := by unfold ExplicitInternal; infer_instance
instance {α} (l : List (Level α)) (i) : Decidable (Renews l i) := by unfold Renews; infer_instance

def naturals (x : List Value) : Option (List Nat) := x.mapM fun | .int (.ofNat n) => some n | _ => none

/-- Levels whose keys are the paths that lead to them. -/
def tracing (W : List Nat) : List (Level (List Nat)) := W.zipIdx.map fun (W, j) => ⟨W, fun K i => K ++ [j + 1, i]⟩

def ops : List Op := [
  ("piece", fun | [.int (.ofNat n), X, .int (.ofNat j)] => do some [value (piece n (← string X).2 j)] | _ => none),
  ("MSB", fun
    | [.int (.ofNat i), X] => do
      let ⟨_, X⟩ ← string X
      if h : _ then some [value (MSB i X h), value (LSB i X h)] else some [.fail]
    | _ => none),
  ("Inc", fun
    | [.int (.ofNat c), X] => do let ⟨_, X⟩ ← string X; if h : _ then some [value (Inc c X h)] else some [.fail]
    | _ => none),
  ("E", withCipher fun B K => fun
    | [X] => do let X ← sized _ X; some [value (B.E K X), value (B.D K (B.E K X))]
    | _ => none),
  ("Explicit", fun x => do
    let L :: q :: l ← naturals x | none
    some [.bits [decide (Explicit L (l.getD · 0) q)]]),
  ("Implicit", fun x => do
    let [L, m, q] ← naturals x | none
    some [.bits [decide (Implicit L m q)]]),
  ("ExplicitInternal", fun x => do
    let L :: N :: q :: l ← naturals x | none
    some [.bits [decide (ExplicitInternal L N (l.getD · 0) q)]]),
  -- Frame keys, counted from 1.
  ("ExtParallelC", withCipher fun B K x => do
    let t :: i ← naturals x | none
    result (fun G => i.map fun i => value (piece B.k G (i - 1))) (ExtParallelC B K t)),
  ("ExtParallelH", withExpansion fun F K label => fun
    | .bytes l :: x => do
      let t :: i ← naturals x | none
      result (fun G => i.map fun i => .bytes ((G.toList.drop ((i - 1) * F.κ)).take F.κ))
        (ExtParallelH F (← label l) K t)
    | _ => none),
  ("ExtKeyTree", fun x => do
    let i :: W ← naturals x | none
    if h : _ then some ((ExtKeyTree (tracing W) [] ⟨i, h⟩).map fun n : Nat => .int n) else some [.fail]),
  ("Renews", fun x => do
    let i :: W ← naturals x | none
    some [.bits [decide (Renews (tracing W) i)]]),
  ("threeLevels", fun x => do
    let [i, W] ← naturals x | none
    let levels := threeLevels (fun K label i => K ++ label ++ toString i) W
    let ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 8 c.toNat
    if h : _ then some [.bytes (ascii (ExtKeyTree levels "" ⟨i, h⟩))] else some [.fail]),
  ("ExtSerialC", withCipher fun B K => fun | [.int (.ofNat i)] => one (ExtSerialC B K (i - 1)) | _ => none),
  ("derive", withExpansion fun F K label => fun | [.bytes l] => do some [.bytes (F.derive (← label l) K)] | _ => none),
  ("ExtSerialH", withExpansion fun F K label => fun
    | [.bytes l₁, .bytes l₂, .int (.ofNat i)] => do
      result ([.bytes ·]) (ExtSerialH F (← label l₁) (← label l₂) K (i - 1))
    | _ => none),
  ("D", fun | [] => some [value D] | _ => none),
  ("chain", withCipher fun B K => fun | [.int (.ofNat i)] => some [value (chain B K (i - 1))] | _ => none),
  ("GCTR", withSize fun B K N => fun
    | [.int (.ofNat c), ICB, X] => do some [value (counterMode B N (chain B K) c (← sized _ ICB) (← string X).2)]
    | _ => none),
  ("CTR-ACPKM", withSize fun B K N => fun
    | [.int (.ofNat c), ICN, X] => do one (CTR_ACPKM B c N K (← sized _ ICN) (← string X).2)
    | _ => none),
  ("GHASH", fun
    | [X, H] => do
      let (⟨_, X⟩, ⟨_, H⟩) := (← string X, ← string H)
      if h : _ then some [value (GHASH X H h)] else some [.fail]
    | _ => none),
  ("GCM-ACPKM-encrypt", withSize fun B K N => fun
    | [.int (.ofNat c), .int (.ofNat t), ICN, P, A] => do
      one (GCM_ACPKM.encrypt B c t N K (← sized _ ICN) (← string P).2 (← string A).2)
    | _ => none),
  ("GCM-ACPKM-decrypt", withSize fun B K N => fun
    | [.int (.ofNat c), ICN, A, C, T] => do
      one (GCM_ACPKM.decrypt B c _ N K (← sized _ ICN) (← string A).2 (← string C).2 (← string T).2)
    | _ => none),
  ("ACPKM-Master", withSize fun B K T => fun
    | [.int (.ofNat d), .int (.ofNat l)] => one (ACPKM_Master B T K d l)
    | _ => none),
  ("CTR-Master", withSizes fun B K N T => fun
    | [.int (.ofNat c), ICN, X] => do one (CTR_Master B c N T K (← sized _ ICN) (← string X).2)
    | _ => none),
  ("GCTR-Master", withSizes fun B K N T => fun
    | [.int (.ofNat c), ICB, X] => do one (GCM_Master.GCTR B c N T K (← sized _ ICB) (← string X).2)
    | _ => none),
  ("GCM-Master-encrypt", withSizes fun B K N T => fun
    | [.int (.ofNat c), .int (.ofNat t), ICN, P, A] => do
      one (GCM_Master.encrypt B c t N T K (← sized _ ICN) (← string P).2 (← string A).2)
    | _ => none),
  ("GCM-Master-decrypt", withSizes fun B K N T => fun
    | [.int (.ofNat c), ICN, A, C, T'] => do
      one (GCM_Master.decrypt B c _ N T K (← sized _ ICN) (← string A).2 (← string C).2 (← string T').2)
    | _ => none),
  ("CBC-encrypt", withSizes fun B K N T => fun
    | [IV, X] => do one (CBC_Master.encrypt B N T K (← sized _ IV) (← string X).2)
    | _ => none),
  ("CBC-decrypt", withSizes fun B K N T => fun
    | [IV, X] => do one (CBC_Master.decrypt B N T K (← sized _ IV) (← string X).2)
    | _ => none),
  ("CFB-encrypt", withSizes fun B K N T => fun
    | [IV, X] => do one (CFB_Master.encrypt B N T K (← sized _ IV) (← string X).2)
    | _ => none),
  ("CFB-decrypt", withSizes fun B K N T => fun
    | [IV, X] => do one (CFB_Master.decrypt B N T K (← sized _ IV) (← string X).2)
    | _ => none),
  ("Generate-Subkey", fun
    | [K, .int (.ofNat r)] => do
      let ⟨n, K⟩ ← string K
      if h : _ then some [value (Generate_Subkey K r h), value (R n)] else some [.fail]
    | _ => none),
  ("OMAC", withSizes fun B K N T => fun | [M] => do one (OMAC_Master B N T K (← string M).2) | _ => none),
  -- The frame keys have the length of the first key, and the second only selects the cipher.
  ("joint", withExpansion fun F K label => withSize fun B _ N => fun
    | [.bytes l₁, .bytes l₂, .int (.ofNat L), .int (.ofNat q), .int (.ofNat i), .int (.ofNat c), .int (.ofNat t),
        ICN, P, A] => do
      one (joint B c t N F (← label l₁) (← label l₂) L q K (i - 1) (← sized _ ICN) (← string P).2 (← string A).2)
    | _ => none)]

end Run.Rfc8645Second
