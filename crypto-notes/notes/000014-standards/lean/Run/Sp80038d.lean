import Run.Basic
import Run.Modes
import Standards.Sp80038d.Fast

/-! Strings may be given as bits or as bytes, and a result has the form of the first argument. The cipher is AES. -/
namespace Run.Sp80038d
open Standards Standards.Sp80038d Run.Modes

def blockOf (x : Value) : Option Block := do vector? 128 (← bits x)

instance : DecidablePred PermittedP := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred PermittedA := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred PermittedIV := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (t : Nat) : Decidable (TagLength t) := decidable_of_iff _ ⟨TagLength.mk, fun h => h.mem⟩

/-- The permitted lengths up to the given ones. -/
def upTo (p a iv : Nat) : Supported where
  P n := PermittedP n ∧ n ≤ p
  A n := PermittedA n ∧ n ≤ a
  IV n := PermittedIV n ∧ n ≤ iv
  permittedP _ h := (of_decide_eq_true h).1
  permittedA _ h := (of_decide_eq_true h).1
  permittedIV _ h := (of_decide_eq_true h).1

def all : Supported := upTo (2 ^ 64) (2 ^ 64) (2 ^ 64)

/-- An implementation that supports one length of plaintext and one of AAD. -/
def only (p a : Nat) (h : PermittedP p ∧ PermittedA a) : Supported :=
  { all with
    P n := n = p
    A n := n = a
    permittedP _ e := of_decide_eq_true e ▸ h.1
    permittedA _ e := of_decide_eq_true e ▸ h.2 }

instance (p : Nat) (Q : Nat → Prop) [Decidable (Q p)] : Decidable (∀ n, decide (n = p) → Q n) :=
  decidable_of_iff (Q p) (by simp)

instance (p a h n table) : Decidable ((only p a h).Enforces n table) := by
  simp only [Supported.Enforces, only]; infer_instance

instance (p a h n t) : Decidable ((only p a h).PermitsTag n t) := by unfold Supported.PermitsTag; infer_instance

instance (p a h p' a' h') : Decidable (only p a h = only p' a' h') :=
  decidable_of_iff (p = p' ∧ a = a') ⟨by rintro ⟨rfl, rfl⟩; rfl, fun e =>
    ⟨by simpa [only] using congrFun (congrArg Supported.P e) p, by simpa [only] using congrFun (congrArg Supported.A e) a⟩⟩

abbrev Lengths := {y : Nat × Nat // PermittedP y.1 ∧ PermittedA y.2}

instance (x : List Lengths) : Decidable (RecommendedSupport (x.map fun y => only y.1.1 y.1.2 y.2)) := by
  simp only [RecommendedSupport, List.pairwise_map]; infer_instance

instance (e n) : Decidable (PermittedInvocations e n) := by unfold PermittedInvocations; infer_instance
instance (n) : Decidable (PermittedKeySize n) := by unfold PermittedKeySize; infer_instance
instance (n) : Decidable (RecommendedIV n) := by unfold RecommendedIV; infer_instance
instance (x) : Decidable (PermittedTagLengths x) := by unfold PermittedTagLengths; infer_instance
instance (x) : Decidable (PermittedConstructions x) := by unfold PermittedConstructions; infer_instance
instance (n) (c : Construction) : Decidable (c.Recommended n) := by
  cases c <;> unfold Construction.Recommended <;> infer_instance
instance {f s} (x) : Decidable (PermittedFields (f := f) (s := s) x) := by unfold PermittedFields; infer_instance
instance (n) : Decidable (RecommendedBlocks n) := by unfold RecommendedBlocks; infer_instance
instance (x) : Decidable (NonRepeating x) := by unfold NonRepeating; infer_instance
instance (x X) : Decidable (Fresh x X) := by unfold Fresh; infer_instance
instance (n) (c : Construction) : Decidable (c.Permitted n) := by
  cases c <;> unfold Construction.Permitted <;> infer_instance
instance (x) : Decidable (Exempt x) := by unfold Exempt; infer_instance
instance (p a h) : Decidable (only p a h).OnlyGMAC := by simp only [Supported.OnlyGMAC, only]; infer_instance

/-- An implementation that supports two lengths of IV. -/
def two (i j : Nat) (h : PermittedIV i ∧ PermittedIV j) : Supported :=
  { all with
    IV n := n = i ∨ n = j
    permittedIV _ e := (of_decide_eq_true e).elim (· ▸ h.1) (· ▸ h.2) }

instance (i j : Nat) (Q : Nat → Prop) [DecidablePred Q] : Decidable (∀ n, decide (n = i ∨ n = j) → Q n) :=
  decidable_of_iff (Q i ∧ Q j) (by simp)

instance (i j h) : Decidable (two i j h).RecommendedIVs := by simp only [Supported.RecommendedIVs, two]; infer_instance

def triples : List Value → Option (List (Bits × Bits × Bits))
  | IV :: P :: A :: rest => do some ((← bits IV, ← bits P, ← bits A) :: (← triples rest))
  | [] => some []
  | _ => none

/-- The IV length, 0 or 1 for a trailing or leading fixed field or 2 for a random field, and the length of the field. -/
def uses : List Value → Option (List (Nat × Construction))
  | .int (.ofNat n) :: .int kind :: .int (.ofNat f) :: rest => do
    some ((n, if kind = 2 then .rbg f else .deterministic (kind = 1) f) :: (← uses rest))
  | [] => some []
  | _ => none

def encrypt (L : Supported) (k : Bytes) (t : Nat) (iv P A : Value) : Option (List Value) := do
  let (IV, P, A) := (← bits iv, ← bits P, ← bits A)
  if _ : TagLength t then
    if h : _ then
      let (C, T) := GCM_AE (← aes k) L t IV P A h
      some [← like iv C, ← like iv T]
    else some [.fail]
  else none

def decrypt (L : Supported) (k : Bytes) (t : Nat) (IV C A T : Value) : Option (List Value) := do
  if _ : TagLength t then
    match GCM_AD (← aes k) L t (← bits IV) (← bits C) (← bits A) (← bits T) with
    | some P => some [← like IV P]
    | none => some [.fail]
  else none

def ops : List Op := Basic.ops ++ Modes.ops ++ [
  ("gcm-permitted", fun
    | [.int (.ofNat n)] => some [.bits [PermittedP n, PermittedA n, PermittedIV n, TagLength n]]
    | _ => none),
  ("gcm-shift", fun | [.bits X] => do some [.bits (shiftRight (← vector? X.length X))] | _ => none),
  ("inc", fun
    | [.int (.ofNat s), x] => do
      let X ← bits x
      if h : _ then some [← like x (inc s (← vector? X.length X) h)] else some [.fail]
    | _ => none),
  ("gcm-successor", fun
    | [x] => do let X ← bits x; some [← like x (successor (← vector? X.length X))]
    | _ => none),
  ("gcm-deterministicIV", fun
    | [.bits [leading], .bits X, .bits Y] => do
      some [.bits (deterministicIV leading (← vector? X.length X) (← vector? Y.length Y))]
    | _ => none),
  ("gcm-randomIV", fun
    | [.bits X, .bits Y] => do
      if h : _ then some [.bits (randomIV (← vector? X.length X) (← vector? Y.length Y) h)] else some [.fail]
    | _ => none),
  ("gcm-key-size", fun | [.int (.ofNat n)] => some [.bits [PermittedKeySize n]] | _ => none),
  ("gcm-recommendedIV", fun | [.int (.ofNat n)] => some [.bits [RecommendedIV n]] | _ => none),
  -- Each key has one length of plaintext and one of AAD, as the number of bytes in the two halves of a byte.
  ("gcm-support", fun
    | [.bytes keys] => do
      let x : List Lengths ← keys.mapM fun k =>
        if h : _ then some ⟨(8 * (k.toNat / 16), 8 * (k.toNat % 16)), h⟩ else none
      some [.bits [RecommendedSupport (x.map fun y => only y.1.1 y.1.2 y.2)]]
    | _ => none),
  ("gcm-tag-lengths", fun x => do some [.bits [PermittedTagLengths (← x.mapM fun | .int (.ofNat n) => some n | _ => none)]]),
  ("gcm-constructions", fun x => do some [.bits [PermittedConstructions (← uses x)]]),
  ("gcm-recommendedIVs", fun
    | [.int (.ofNat i), .int (.ofNat j)] => if h : _ then some [.bits [(two i j h).RecommendedIVs]] else none
    | _ => none),
  ("gcm-permitted-fields", fun x => do some [.bits ((← uses x).map fun (n, c) => c.Permitted n)]),
  ("gcm-exempt", fun x => do some [.bits [Exempt (← uses x)]]),
  -- IV, P and A of each invocation.
  ("gcm-nonces", fun x => do some [.bits [NonRepeating (← triples x)]]),
  ("gcm-fresh", fun | X :: x => do some [.bits [Fresh (← x.mapM bits) (← bits X)]] | _ => none),
  ("gcm-nextInvocation", fun | [.bits X] => do some [.bits (nextInvocation (← vector? X.length X))] | _ => none),
  ("gcm-onlyGMAC", fun
    | [.int (.ofNat p), .int (.ofNat a)] => if h : _ then some [.bits [(only p a h).OnlyGMAC]] else none
    | _ => none),
  ("gcm-recommended-fields", fun x => do some [.bits ((← uses x).map fun (n, c) => c.Recommended n)]),
  -- A device is a string of fields of two bits, of which the first is the fixed field.
  ("gcm-fields", fun x => do
    let device (X : Bits) := match (List.finRange _).map (block 2 X) with | f :: s => some (f, s) | [] => none
    some [.bits [PermittedFields (← x.mapM fun X => do device (← bits X))]]),
  ("gcm-blocks", fun | [.int (.ofNat n)] => some [.bits [RecommendedBlocks n]] | _ => none),
  ("gcm-invocations", fun
    | [.bits [exempt], .int (.ofNat n)] => some [.bits [PermittedInvocations exempt n]]
    | _ => none),
  -- The tag length, the lengths of C and A in bits, and the number of invocations.
  ("gcm-short-tag", fun
    | [.int (.ofNat t), .int (.ofNat c), .int (.ofNat a), .int (.ofNat n)] =>
      if h : _ then some [.bits [(only c a h).PermitsTag n t]] else none
    | _ => none),
  ("gcm-mul", fun | [X, Y] => do some [← like X ((← blockOf X) • (← blockOf Y))] | _ => none),
  ("gcm-pow", fun
    | [X, .int (.ofNat (i + 1))] => do some [← like X (pow (← blockOf X) (i + 1))]
    | _ => none),
  ("GHASH", fun
    | [H, X] => do
      let X ← bits X
      if h : _ then some [← like H (GHASH (← blockOf H) X h)] else some [.fail]
    | _ => none),
  ("GCTR", fun
    | [.bytes k, ICB, X] => do some [← like X (GCTR (← aes k) (← blockOf ICB) (← bits X))]
    | _ => none),
  ("GCM-AE", fun
    | [.bytes k, .int (.ofNat t), IV, P, A] => encrypt all k t IV P A
    -- An implementation that supports only the lengths up to p, a and iv.
    | [.int (.ofNat p), .int (.ofNat a), .int (.ofNat iv), .bytes k, .int (.ofNat t), IV, P, A] =>
      encrypt (upTo p a iv) k t IV P A
    | _ => none),
  ("GCM-AD", fun
    | [.bytes k, .int (.ofNat t), IV, C, A, T] => decrypt all k t IV C A T
    | [.int (.ofNat p), .int (.ofNat a), .int (.ofNat iv), .bytes k, .int (.ofNat t), IV, C, A, T] =>
      decrypt (upTo p a iv) k t IV C A T
    | _ => none),
  ("GMAC", fun
    | [.bytes k, .int (.ofNat t), iv, A] => do
      let (IV, A) := (← bits iv, ← bits A)
      if _ : TagLength t then
        if h : _ then some [← like iv (GMAC (← aes k) all t IV A h)] else some [.fail]
      else none
    | _ => none),
  ("GMAC-verify", fun
    | [.bytes k, .int (.ofNat t), IV, A, T] => do
      if _ : TagLength t then some [.bits [GMAC_verify (← aes k) all t (← bits IV) (← bits A) (← bits T)]] else none
    | _ => none)]

end Run.Sp80038d
