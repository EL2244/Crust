import Run.Basic
import Run.Modes
import Run.Rfc2104
import Standards.Rfc8645.Fast

/-! An operation with a block cipher begins with the cipher, `n` and the key. The cipher is 1 for AES, and 0
for a simple permutation that exists for all sizes. Arguments outside the ranges of the text give `fail`, and a result
has the form of the key. -/
namespace Run.Rfc8645
open Standards Standards.Rfc8645 Run.Modes Run.Rfc2104
open Sp80038a (Blocks segments)

instance (n : Nat) : Decidable (BlockSize n) := decidable_of_iff _ ⟨BlockSize.mk, fun h => h.range⟩
instance (k : Nat) : Decidable (KeySize k) := decidable_of_iff _ ⟨KeySize.mk, fun h => h.range⟩
instance (n : Nat) : Decidable (GCM.BlockSize n) := decidable_of_iff _ ⟨GCM.BlockSize.mk, fun h => h.mem⟩
instance (n : Nat) : Decidable (OMAC.BlockSize n) := decidable_of_iff _ ⟨OMAC.BlockSize.mk, fun h => h.mem⟩
instance (n : Nat) : Decidable (NeZero n) := decidable_of_iff _ ⟨NeZero.mk, fun h => h.out⟩
instance (L M q) : Decidable (Explicit L M q) := inferInstanceAs (Decidable (_ ∧ _))
instance (L m q) : Decidable (RecommendedMessages L m q) := by unfold RecommendedMessages; infer_instance
instance (q x i) : Decidable (RecommendedFrame q x i) := by unfold RecommendedFrame; infer_instance
instance (n L q N) : Decidable (RecommendedSection n L q N) := by unfold RecommendedSection; infer_instance
instance (W) [∀ j, NeZero (W j)] (h i j hi) : Decidable (RecommendedDerivation W h i j hi) := by
  unfold RecommendedDerivation; infer_instance
instance (m M) : Decidable (PermittedSize m M) := by unfold PermittedSize; infer_instance

/-- A cipher, its inverse and a key. -/
structure Keyed where
  (n k : Nat)
  (E D : Cipher n k)
  K : V k

def keyed (cipher : Value) (n : Nat) (key : Value) : Option Keyed := do
  let key ← bits key
  let k := len(key)
  let K ← vector? k key
  match cipher with
  | .int 0 =>
    let h (K : V k) := BitVec.ofNat n (int K * int K % (2 ^ n - 1))
    let third := BitVec.ofNat n ((2 ^ (n + 1) + 1) / 3)
    some ⟨n, k, fun K X => bitsMsb (((.ofNat n (int X) ^^^ h K) * 3).rotateLeft (n / 2 + 1) * 3 + h K),
      fun K X => bitsMsb (((.ofNat n (int X) - h K) * third).rotateRight (n / 2 + 1) * third ^^^ h K), K⟩
  | .int 1 =>
    if h : n = 128 ∧ k = 8 * (k / 8) then
      let under (f : Bytes → Option (V 128 → V 128)) (K : V k) := (f (bytesOfBitsMsb (K.cast h.2))).getD id
      some ⟨128, k, under aes, under aesInverse, K⟩
    else none
  | _ => none

/-- The outer `none` is an argument of the wrong form, and the inner one is `fail`. -/
abbrev Result := Option (Option Bits)

def nat : Value → Option Nat
  | .int (.ofNat n) => some n
  | _ => none

/-- After the key come `m` numbers and then strings. -/
def op (name : String) (m : Nat) (f : Keyed → List Nat → List Bits → Result) : Op := (name, fun
  | cipher :: .int (.ofNat n) :: key :: rest => do
    match ← f (← keyed cipher n key) (← (rest.take m).mapM nat) (← (rest.drop m).mapM bits) with
    | some x => some [← like key x]
    | none => some [.fail]
  | _ => none)

/-- The same for a mode, whose first numbers are `N` and `T*`. -/
def mode (name : String) (m : Nat) (f : (X : Keyed) → [KeySize X.k] → [BlockSize X.n] → (N T : Nat) → [NeZero N] →
    [NeZero T] → List Nat → List Bits → Result) : Op :=
  op name (m + 2) fun X => fun
    | N :: T :: rest, strings =>
      if h : KeySize X.k ∧ BlockSize X.n ∧ NeZero N ∧ NeZero T then
        have ⟨_, _, _, _⟩ := h
        f X N T rest strings
      else some none
    | _, _ => none

/-- A function with a precondition. -/
def given {p : Prop} [Decidable p] (f : p → Bits) : Result := if h : p then some (f h) else some none

def given? {p : Prop} [Decidable p] {n : Nat} (f : p → Option (V n)) : Result :=
  if h : p then some ((·.toList) <$> f h) else some none

def whole (n : Nat) [NeZero n] (X : Bits) (f : {b : Nat} → Vector (V n) b → Result) : Result :=
  if h : len(X) = len(X) / n * n then f (segments _ n X h) else none

def part (n : Nat) [NeZero n] (X : Bits) (f : {b r : Nat} → Blocks n b r → Result) : Result :=
  if h : _ then f (.ofBits n X h) else none

def hashed (name : String) (f : Hash → {k : Nat} → V k → List Value → Result) : List Op :=
  family name fun H => fun
    | .bytes key :: rest => do
      match ← f H (← vector? (8 * key.length) (bitsOfBytesMsb key)) rest with
      | some x => some [← like (.bytes key) x]
      | none => some [.fail]
    | _ => none

def external : List Op := [
  ("rekey-notation", fun
    | [.int (.ofNat c), .bits a] => do
      if h : _ then some [.bits (Inc c (← vector? len(a) a) h), .bits (ones c)] else none
    | _ => none),
  ("rekey-messages", fun
    | [.int (.ofNat L), .int (.ofNat m), .int (.ofNat q)] => some [.bits [RecommendedMessages L m q]]
    | _ => none),
  -- The frame sizes begin with an unused one for the index 0.
  ("rekey-frame", fun
    | .int (.ofNat x) :: .int (.ofNat i) :: q => do
      let q ← q.mapM nat
      some [.bits [RecommendedFrame (q.getD · 0) x i]]
    | _ => none),
  ("rekey-section", fun
    | [.int (.ofNat n), .int (.ofNat L), .int (.ofNat q), .int (.ofNat N)] => some [.bits [RecommendedSection n L q N]]
    | _ => none),
  ("rekey-size", fun | [.int (.ofNat m), .bits M] => some [.bits [PermittedSize m M]] | _ => none),
  ("rekey-chain", fun | [.int x, .int (.ofNat b)] => some ((chain (2 * · + 1) x b).toList.map .int) | _ => none),
  -- The messages have the given lengths, and are cut to their first sections of N bits.
  ("rekey-explicit", fun
    | .int (.ofNat L) :: .int (.ofNat N) :: .int (.ofNat q) :: lengths => do
      let lengths ← lengths.mapM nat
      let M (j : Nat) : Bits := firstSection N (zeros (lengths.getD (j - 1) 0))
      some [.int (total M q), .bits [Explicit L M q]]
    | _ => none),
  ("rekey-first", fun | [.int (.ofNat N), .bits M] => some [.bits (firstSection N M)] | _ => none),
  ("rekey-implicit", fun | [.int (.ofNat L), .int (.ofNat (m + 1))] => some [.int (implicit L (m + 1))] | _ => none),
  -- The k bits that begin at the given position.
  op "ExtParallelC" 2 fun X => fun
    | [t, i], [] => if _ : NeZero X.n then given fun h => ((ExtParallelC X.E X.K t h).toList.drop i).take X.k else none
    | _, _ => none,
  -- K*_i and K^i.
  op "ExtSerialC" 1 fun X => fun
    | [i], [] => if _ : NeZero X.n then given fun h : 1 ≤ i ∧ _ =>
        (chain (ExtSerialC.next X.E · h.2) X.K i).toList.getLast?.elim [] (·.toList) ++ ExtSerialC X.E X.K i h else none
    | _, _ => none,
  op "ExtSerialC-next" 0 fun X _ _ => if _ : NeZero X.n then given fun h => ExtSerialC.next X.E X.K h else none,
  -- A key is the list of the levels and numbers from which it was derived.
  ("ExtKeyTree", fun
    | .int (.ofNat i) :: W => do
      let widths ← W.mapM nat
      let W (j : Nat) := widths.getD (j - 1) 2 - 1 + 1
      have (j : Nat) : NeZero (W j) := ⟨Nat.succ_ne_zero _⟩
      let KDF (j : Nat) (K : List Value) (w : Nat) := K ++ [.int j, .int w]
      if h : _ then some (ExtKeyTree W KDF widths.length [] i h ++ node W KDF [] widths.length i) else some [.fail]
    | _ => none),
  ("rekey-derivation", fun
    | .int (.ofNat i) :: .int (.ofNat j) :: W => do
      let widths ← W.mapM nat
      let W (j : Nat) := widths.getD (j - 1) 2 - 1 + 1
      have (j : Nat) : NeZero (W j) := ⟨Nat.succ_ne_zero _⟩
      if h : _ then some [.bits [RecommendedDerivation W widths.length i j h]] else some [.fail]
    | _ => none)] ++
  hashed "ExtParallelH" (fun H {k} K => fun
    | [.bytes label, .int (.ofNat t), .int (.ofNat i)] =>
      given fun h => ((ExtParallelH H label K t h).toList.drop i).take k
    | _ => none) ++
  hashed "ExtSerialH" (fun H _ K => fun
    | [.bytes label1, .bytes label2, .int (.ofNat i)] => given fun h => ExtSerialH H label1 label2 K i h
    | _ => none) ++
  hashed "rekey-expand" (fun H _ K => fun
    | [.bytes label, .int (.ofNat L)] => given fun h => HKDF_Expand H K label L h
    | [.bytes label] => given fun h => withEntropy H K label h
    | _ => none) ++
  [("rekey-expandable", fun
    | [.int (.ofNat max), .int (.ofNat k), .bytes label, .int (.ofNat L)] => do
      some [.bits [Expandable (← table 4 2 max []) k label L]]
    | _ => none)]

instance {s} (x : List (V s)) : Decidable (PermittedNonces x) := by unfold PermittedNonces; infer_instance

def parameters : List Op := [
  ("rekey-sizes", fun
    | [.int (.ofNat s)] => some [.bits [BlockSize s, KeySize s, GCM.BlockSize s, OMAC.BlockSize s]]
    | _ => none),
  ("rekey-nonces", fun x => do some [.bits [PermittedNonces (← x.mapM fun N => do vector? 32 (← bits N))]]),
  ("rekey-counter", fun
    | [.int (.ofNat n), .int (.ofNat c)] => some [.bits [CTR.Counter n c, GCM.Counter n c]]
    | _ => none),
  ("rekey-frequency", fun
    | [.int (.ofNat n), .int (.ofNat d), .int (.ofNat T)] => some [.bits [Frequency n d T]]
    | _ => none),
  ("rekey-m_max", fun
    | [.int (.ofNat n), .int (.ofNat k), .int (.ofNat c), .int (.ofNat N)] =>
      some ([CTR_ACPKM.m_max n c, GCM_ACPKM.m_max n c, material n, CTR_ACPKM_Master.m_max n k c N,
        GCM_ACPKM_Master.m_max n k c N, CBC_ACPKM_Master.m_max n k N, CFB_ACPKM_Master.m_max n k N,
        OMAC_ACPKM_Master.m_max n k N].map fun x : Nat => .int x)
    | _ => none),
  -- CTR-ACPKM, GCM-ACPKM, ACPKM-Master with d = k and l = m, and the modes with a master key, CBC with b = m.
  ("rekey-valid", fun args => do
    let [n, k, c, t, N, T, m, a] ← args.mapM nat | none
    some [.bits [CTR_ACPKM.Valid n c N m, GCM_ACPKM.Valid n c t N m a, ACPKM_Master.Valid n T k m,
      CTR_ACPKM_Master.Valid n k c N T m, GCM_ACPKM_Master.Valid n k c t N T m a, CBC_ACPKM_Master.Valid n k N T m,
      CFB_ACPKM_Master.Valid n k N T m, OMAC_ACPKM_Master.Valid n k N T m]]),
  ("ACPKM-D", fun
    | [] => do some [← like (.bytes []) D]
    | [.int (.ofNat n), .int (.ofNat k)] =>
      if h : BlockSize n ∧ KeySize k then have ⟨_, _⟩ := h; (Ds n k).toList.mapM fun x => like (.bytes []) x.toList else none
    | _ => none),
  ("ACPKM-mul", fun
    | [x, y] => do
      let X ← bits x
      if _ : GCM.BlockSize len(X) then some [← like x ((← vector? len(X) X) * (← vector? _ (← bits y))).toList] else none
    | _ => none),
  ("ACPKM-GHASH", fun
    | [x, H] => do
      let (X, H) := (← bits x, ← bits H)
      if _ : GCM.BlockSize len(H) then
        let H ← vector? len(H) H
        if h : _ then some [← like x (GHASH X H h), ← like x (GCM_ACPKM_Master.GHASH X H h)] else none
      else none
    | _ => none),
  ("Generate-Subkey", fun
    | [x, .int (.ofNat r)] => do
      let X ← bits x
      if _ : OMAC.BlockSize len(X) then
        if h : _ then some [← like x (Generate_Subkey (← vector? len(X) X) r h)] else some [.fail]
      else none
    | _ => none)]

/-- The modes without a master key ignore `T*`. -/
def modes : List Op := [
  mode "ACPKM" 0 fun X _ _ _ _ _ _ _ _ => some (some (ACPKM X.E X.K)),
  mode "ACPKM-Master" 2 fun X _ _ _ T _ _ => fun
    | [d, l], [] => given fun h => ACPKM_Master X.E T X.K d l h
    | _, _ => none,
  mode "CTR-ACPKM-Encrypt" 1 fun X _ _ N _ _ _ => fun
    | [c], [ICN, P] => do let ICN ← vector? _ ICN; given fun h => CTR_ACPKM_Encrypt X.E c N X.K ICN P h
    | _, _ => none,
  mode "CTR-ACPKM-Decrypt" 1 fun X _ _ N _ _ _ => fun
    | [c], [ICN, C] => do let ICN ← vector? _ ICN; given fun h => CTR_ACPKM_Decrypt X.E c N X.K ICN C h
    | _, _ => none,
  mode "CTR-ACPKM-Master-Encrypt" 1 fun X _ _ N T _ _ => fun
    | [c], [ICN, P] => do let ICN ← vector? _ ICN; given fun h => CTR_ACPKM_Master_Encrypt X.E c N X.K T ICN P h
    | _, _ => none,
  mode "CTR-ACPKM-Master-Decrypt" 1 fun X _ _ N T _ _ => fun
    | [c], [ICN, C] => do let ICN ← vector? _ ICN; given fun h => CTR_ACPKM_Master_Decrypt X.E c N X.K T ICN C h
    | _, _ => none,
  mode "CBC-ACPKM-Master-Encrypt" 0 fun X _ _ N T _ _ => fun
    | [], [IV, P] => do
      let IV ← vector? _ IV
      whole X.n P fun P => given fun h => (CBC_ACPKM_Master_Encrypt X.E N X.K T IV P h).flatten
    | _, _ => none,
  mode "CBC-ACPKM-Master-Decrypt" 0 fun X _ _ N T _ _ => fun
    | [], [IV, C] => do
      let IV ← vector? _ IV
      whole X.n C fun C => given fun h => (CBC_ACPKM_Master_Decrypt X.E X.D N X.K T IV C h).flatten
    | _, _ => none,
  mode "CFB-ACPKM-Master-Encrypt" 0 fun X _ _ N T _ _ => fun
    | [], [IV, P] => do
      let IV ← vector? _ IV
      part X.n P fun P => given fun h => (CFB_ACPKM_Master_Encrypt X.E N X.K T IV P h).toBits
    | _, _ => none,
  mode "CFB-ACPKM-Master-Decrypt" 0 fun X _ _ N T _ _ => fun
    | [], [IV, C] => do
      let IV ← vector? _ IV
      part X.n C fun C => given fun h => (CFB_ACPKM_Master_Decrypt X.E N X.K T IV C h).toBits
    | _, _ => none,
  mode "OMAC-ACPKM-Master" 0 fun X _ _ N T _ _ => fun
    | [], [M] =>
      if _ : OMAC.BlockSize X.n then part X.n M fun M => given fun h => OMAC_ACPKM_Master X.E X.K N T M h else some none
    | _, _ => none]

/-- The numbers are `N`, `T*`, `c` and `t`. -/
def gcm (name : String) (f : (X : Keyed) → [KeySize X.k] → [GCM.BlockSize X.n] → (N T : Nat) → [NeZero N] →
    [NeZero T] → (c t : Nat) → List Bits → Result) : Op :=
  mode name 2 fun X _ _ N T _ _ => fun
    | [c, t], strings => if _ : GCM.BlockSize X.n then f X N T c t strings else some none
    | _, _ => none

def authenticated : List Op := [
  gcm "ACPKM-GCTR" fun X _ _ N _ _ _ c _ => fun
    | [ICB, P] => do let ICB ← vector? _ ICB; given fun h => GCM_ACPKM.GCTR X.E c N X.K ICB P h
    | _ => none,
  gcm "ACPKM-Master-GCTR" fun X _ _ N T _ _ c _ => fun
    | [ICB, P] => do let ICB ← vector? _ ICB; given fun h => GCM_ACPKM_Master.GCTR X.E c N X.K T ICB P h
    | _ => none,
  gcm "GCM-ACPKM-Encrypt" fun X _ _ N _ _ _ c t => fun
    | [ICN, P, A] => do let ICN ← vector? _ ICN; given fun h => GCM_ACPKM_Encrypt X.E c t N X.K ICN P A h
    | _ => none,
  gcm "GCM-ACPKM-Decrypt" fun X _ _ N _ _ _ c t => fun
    | [ICN, A, C, T] => do let ICN ← vector? _ ICN; given? fun h => GCM_ACPKM_Decrypt X.E c t N X.K ICN A C T h
    | _ => none,
  gcm "GCM-ACPKM-Master-Encrypt" fun X _ _ N T _ _ c t => fun
    | [ICN, P, A] => do let ICN ← vector? _ ICN; given fun h => GCM_ACPKM_Master_Encrypt X.E c t N X.K T ICN P A h
    | _ => none,
  gcm "GCM-ACPKM-Master-Decrypt" fun X _ _ N T _ _ c t => fun
    | [ICN, A, C, tag] => do
      let ICN ← vector? _ ICN
      given? fun h => GCM_ACPKM_Master_Decrypt X.E c t N X.K T ICN A C tag h
    | _ => none,
  -- With SHA-256, and the frame size q in the place of T*. The numbers L and i are strings of bits.
  gcm "rekey-joint" fun X _ _ N q _ _ c t => fun
    | [label1, label2, L, i, ICN, P, A] => do
      let (.bytes label1, .bytes label2) := (← like (.bytes []) label1, ← like (.bytes []) label2) | none
      let ICN ← vector? _ ICN
      given fun h : _ ∧ _ ∧ _ =>
        joint Fips180.SHA256.bytes label1 label2 X.E c t N q (int L) X.K (int i) ICN P A h.1 h.2.1 h.2.2
    | _ => none]

def ops : List Op := Basic.ops ++ Modes.ops ++ external ++ parameters ++ modes ++ authenticated

end Run.Rfc8645
