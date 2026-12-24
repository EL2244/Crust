import Run.Basic
import Run.Modes
import Standards.Sp80038c.Fast

/-! A result has the form of the first string among the arguments. The cipher is AES, and `t` and `q` count octets.
Inputs that a precondition excludes give `fail`. -/
namespace Run.Sp80038c
open Standards Standards.Sp80038c Modes

instance (t q : Nat) : Decidable (Parameters t q) :=
  decidable_of_iff _ ⟨fun h : _ ∧ _ => Parameters.mk h.1 h.2, fun h => ⟨h.t_mem, h.q_mem⟩⟩

instance (n) : Decidable (PermittedInvocations n) := inferInstanceAs (Decidable (_ ≤ _))
instance (x) : Decidable (NonRepeating x) := by unfold NonRepeating; infer_instance
instance (x) : Decidable (PermittedMacLengths x) := by unfold PermittedMacLengths; infer_instance
instance (a Tlen) : Decidable (PermittedLength a Tlen) := by unfold PermittedLength; infer_instance
instance (r Tlen) : Decidable (RecommendedLength r Tlen) := by unfold RecommendedLength; infer_instance
instance (t e r h) : Decidable (LongEnough t e r h) := inferInstanceAs (Decidable (_ ≤ _))
instance (m n) : Decidable (RecommendedErrors m n) := by unfold RecommendedErrors; infer_instance
instance (x) : Decidable (Reserved x) := by unfold Reserved; infer_instance

def triples : List Value → Option (List (Bits × Bits × Bits))
  | N :: P :: A :: rest => do some ((← bits N, ← bits P, ← bits A) :: (← triples rest))
  | [] => some []
  | _ => none

def decrypt (k : Bytes) (t q : Nat) (N A C : Value) : Option (Option Bits) := do
  if _ : Parameters t q then
    some ((·.toList) <$> decryptionVerification (← aes k) (appendixA t q) (← bits N) (← bits A) (← bits C))
  else some none

def ops : List Op := Basic.ops ++ Modes.ops ++ [
  ("ccm-invocations", fun | [.int (.ofNat n)] => some [.bits [PermittedInvocations n]] | _ => none),
  -- N, P and A of each invocation.
  ("ccm-nonces", fun inputs => do some [.bits [NonRepeating (← triples inputs)]]),
  ("ccm-lengths", fun x => do some [.bits [PermittedMacLengths (← x.mapM fun | .int (.ofNat n) => some n | _ => none)]]),
  -- Without and after an analysis, and without and with a restriction.
  ("ccm-length", fun
    | [.int (.ofNat t)] => some [.bits [PermittedLength false t, PermittedLength true t],
        .bits [RecommendedLength false t, RecommendedLength true t]]
    | _ => none),
  -- Tlen, MaxErrs, and Risk as a fraction.
  ("ccm-risk", fun
    | [.int (.ofNat t), .int (.ofNat e), .int a, .int b] =>
      if h : _ then some [.bits [LongEnough t e (a / b : Rat) h]] else some [.fail]
    | _ => none),
  ("ccm-errors", fun | [.int (.ofNat m), .int (.ofNat n)] => some [.bits [RecommendedErrors m n]] | _ => none),
  ("ccm-parameters", fun | [.int (.ofNat t), .int (.ofNat q)] => some [.bits [Parameters t q]] | _ => none),
  -- Whether a length in bits is valid for N, for A and for P.
  ("ccm-valid", fun
    | [.int (.ofNat q), .int (.ofNat n)] => some [.bits [validNlen q n, validAlen n, validPlen q n]]
    | _ => none),
  ("ccm-Q", fun
    | [.int (.ofNat q), .int (.ofNat p)] => if h : _ then some [.bits (Q q (zeros (8 * p)) h)] else some [.fail]
    | _ => none),
  ("ccm-flagsB", fun
    | [.int (.ofNat t), .int (.ofNat q), .int (.ofNat a)] =>
      if _ : Parameters t q then some [.bits (flagsB t q a)] else some [.fail]
    | _ => none),
  -- A and P enter by their lengths.
  ("ccm-B0", fun
    | [.int (.ofNat t), .int (.ofNat q), n, .int (.ofNat a), .int (.ofNat p)] => do
      let N ← bits n
      if _ : Parameters t q then
        if h : _ then some [← like n (B₀ t q N (zeros (8 * a)) (zeros (8 * p)) h)] else some [.fail]
      else some [.fail]
    | _ => none),
  ("ccm-encoding", fun
    | [.int (.ofNat a)] => if h : _ then do some [← like (.bytes []) (encoding a h)] else some [.fail]
    | _ => none),
  ("ccm-reserved", fun | [x] => do some [.bits [Reserved (← vector? 16 (← bits x))]] | _ => none),
  ("ccm-padded", fun | [x] => do (padded (← bits x)).toList.mapM fun B => like x B.toList | _ => none),
  ("ccm-blocksA", fun
    | [a] => do
      let A ← bits a
      if h : _ then let ⟨u, B⟩ := blocksA A h; some [.int u, ← like a B.flatten] else some [.fail]
    | _ => none),
  ("ccm-format", fun
    | [.int (.ofNat t), .int (.ofNat q), n, A, P] => do
      let (N, A, P) := (← bits n, ← bits A, ← bits P)
      if _ : Parameters t q then
        if h : _ then let ⟨r, B⟩ := format t q N A P h; some [.int r, ← like n B.flatten] else some [.fail]
      else some [.fail]
    | _ => none),
  ("ccm-flagsCtr", fun | [.int (.ofNat q)] => if h : _ then some [.bits (flagsCtr q h)] else some [.fail] | _ => none),
  ("ccm-Ctr", fun
    | [.int (.ofNat q), n, .int (.ofNat i)] => do
      let N ← bits n
      if h : _ then some [← like n (Ctr q N i h)] else some [.fail]
    | _ => none),
  -- The first and the last counter block.
  ("ccm-counters", fun
    | [.int (.ofNat q), n, .int (.ofNat m)] => do
      match counters q (← bits n) m with
      | some Ctr => some [← like n Ctr[0], ← like n Ctr[m]]
      | none => some [.fail]
    | _ => none),
  ("CCM-GE", fun
    | [.bytes k, .int (.ofNat t), .int (.ofNat q), n, P, A] => do
      let (N, P, A) := (← bits n, ← bits P, ← bits A)
      if _ : Parameters t q then
        if h : _ then some [← like n (generationEncryption (← aes k) (appendixA t q) N P A h)] else some [.fail]
      else some [.fail]
    | _ => none),
  -- T, as step 6 of 6.2 recovers it from C, and S₀, …, S_m.
  ("ccm-steps", fun
    | [.bytes k, .int (.ofNat t), .int (.ofNat q), n, .bytes C, .int (.ofNat m)] => do
      let S := (← counters q (← bits n) m).map (← aes k)
      if h : t ≤ 16 ∧ t ≤ C.length then
        some ((← like n (LSB (8 * t) (bitsOfBytesMsb C) ^^^ MSB (8 * t) S[0]).toList) :: (← S.toList.mapM (like n ·.toList)))
      else none
    | _ => none),
  -- For long inputs: the last 16 octets of C, and whether C is decrypted to P.
  ("CCM-end", fun
    | [.bytes k, .int (.ofNat t), .int (.ofNat q), n, P, a] => do
      let (N, P, A) := (← bits n, ← bits P, ← bits a)
      if _ : Parameters t q then
        if h : _ then
          let C : Bits := generationEncryption (← aes k) (appendixA t q) N P A h
          some [← like n (C.drop (len(C) - 128)), .bits [(← decrypt k t q n a (.bits C)) = some P]]
        else some [.fail]
      else some [.fail]
    | _ => none),
  ("CCM-DV", fun
    | [.bytes k, .int (.ofNat t), .int (.ofNat q), N, A, C] => do
      match ← decrypt k t q N A C with
      | some P => some [← like N P]
      | none => some [.fail]
    -- The results for all q for which there is one, which are none if t or the length of N is not permitted.
    | [.bytes k, .int (.ofNat t), N, A, C] => do
      match (← (List.range 17).mapM (decrypt k t · N A C)).reduceOption with
      | [] => some [.fail]
      | Ps => Ps.mapM (like N)
    | _ => none)]

end Run.Sp80038c
