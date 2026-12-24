import Run.Basic
import Run.Modes
import Standards.Sp80038g

/-! A numeral string is given as the integers at the end of a line. The cipher is AES. -/
namespace Run.Sp80038g
open Standards Standards.Sp80038g Run.Modes

instance (radix : Nat) : Decidable (Base radix) := decidable_of_iff _ ⟨Base.mk, fun h => h.ge⟩

instance (radix minlen maxlen : Nat) : Decidable (FF1.Parameters radix minlen maxlen) :=
  decidable_of_iff (_ ∧ _ ∧ _) ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

instance (radix minlen maxlen : Nat) [Base radix] : Decidable (FF3.Parameters radix minlen maxlen) :=
  decidable_of_iff (_ ∧ _ ∧ _) ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

instance (radix minlen : Nat) : Decidable (SuggestedMinimum radix minlen) := by
  unfold SuggestedMinimum; infer_instance

instance (x) : Decidable (RecommendedTweaks x) := by unfold RecommendedTweaks; infer_instance

instance {radix} (x : Vector Byte radix) : Decidable (Alphabet x) := by unfold Alphabet; infer_instance
instance {radix n} (a : Vector Byte radix) (x : Vector Byte n) : Decidable (CharacterString a x) :=
  decidable_of_iff (∀ c ∈ x.toList, c ∈ a.toList) (by simp [CharacterString])
instance {radix} (a : Vector Byte radix) (f) : Decidable (PermittedRepresentation a f) := by
  unfold PermittedRepresentation; infer_instance
instance (x) : Decidable (PermittedKeyLength x) := by unfold PermittedKeyLength; infer_instance
instance (x) : Decidable (PermittedBases x) := by unfold PermittedBases; infer_instance
instance (x y) : Decidable (CommonBase x y) := by unfold CommonBase; infer_instance
instance (x y) : Decidable (RecommendedMaxTlen x y) := by unfold RecommendedMaxTlen; infer_instance
instance (x : List (Bytes × Bytes)) : Decidable (RecommendedAssociation x) := by
  unfold RecommendedAssociation; infer_instance

/-- The characters of an alphabet or a string are bytes. -/
def characters (X : Bytes) : Vector Byte X.length := ⟨X.toArray, rfl⟩

def pairs : List Value → Option (List (Bytes × Bytes))
  | [] => some []
  | .bytes T :: .bytes X :: rest => do some ((T, X) :: (← pairs rest))
  | _ => none

/-- Refuses a base below two and values that are not numerals. -/
def withNumerals (radix : Nat) (X : List Value)
    (f : {n : Nat} → [Base radix] → Numerals radix n → Option (List Value)) : Option (List Value) :=
  let numeral : Value → Option (Fin radix)
    | .int (.ofNat x) => if h : x < radix then some ⟨x, h⟩ else none
    | _ => none
  if _ : Base radix then
    match X.mapM numeral with
    | some X => f ⟨X.toArray, rfl⟩
    | none => some [.fail]
  else some [.fail]

def numerals {radix n : Nat} (X : Numerals radix n) : List Value := X.toList.map fun x => .int x.val

def withBits (x : Value) (f : {n : Nat} → Vector Bool n → Option (List Value)) : Option (List Value) := do
  f ⟨(← bits x).toArray, rfl⟩

/-- The result, or a refusal if the precondition of the definition fails. -/
def provided {P : Prop} [Decidable P] (f : P → Option (List Value)) : Option (List Value) :=
  if h : P then f h else some [.fail]

/-- A round function for the Feistel structure alone. -/
def round {radix m r : Nat} (i : Nat) (_ : i < r) (X : Numerals radix m) : Nat := (NUM_radix X + 1) * (i + 7)

/-- The key and tweak, the parameters, and the numerals. -/
def ff1 (name : String) (f : {n : Nat} → (radix minlen maxlen maxTlen : Nat) → [Base radix] → {t : Nat} →
    [FF1.Parameters radix minlen maxlen] → (Vector Bool 128 → Vector Bool 128) → Vector Bool (8 * t) →
    Numerals radix n → Option (List Value)) : Op :=
  (name, fun
    | .bytes K :: .bytes T :: .int (.ofNat radix) :: .int (.ofNat minlen) :: .int (.ofNat maxlen) ::
        .int (.ofNat maxTlen) :: X => withNumerals radix X fun X => do
      let CIPH_K ← aes K
      let T ← vector? (8 * T.length) (bitsOfBytesMsb T)
      provided fun _ : FF1.Parameters radix minlen maxlen => f radix minlen maxlen maxTlen CIPH_K T X
    | _ => none)

def ff3 (name : String) (f : {n : Nat} → (radix minlen maxlen : Nat) → [Base radix] → {k : Nat} →
    [FF3.Parameters radix minlen maxlen] → (Vector Bool (8 * k) → Vector Bool 128 → Vector Bool 128) →
    Vector Bool (8 * k) → Vector Bool 64 → Numerals radix n → Option (List Value)) : Op :=
  (name, fun
    | .bytes K :: .bytes T :: .int (.ofNat radix) :: .int (.ofNat minlen) :: .int (.ofNat maxlen) :: X =>
      withNumerals radix X fun X => do
        let _ ← aes K
        let CIPH (K : Vector Bool (8 * K.length)) := (aes (bytesOfBitsMsb K)).getD id
        let K ← vector? _ (bitsOfBytesMsb K)
        let some T := vector? 64 (bitsOfBytesMsb T) | some [.fail]
        provided fun _ : FF3.Parameters radix minlen maxlen => f radix minlen maxlen CIPH K T X
    | _ => none)

def ops : List Op := Basic.ops ++ [
  ("Alphabet", fun | [.bytes a] => some [.bits [decide (Alphabet (characters a))]] | _ => none),
  ("CharacterString", fun
    | [.bytes a, .bytes X] => some [.bits [decide (CharacterString (characters a) (characters X))]]
    | _ => none),
  -- The alphabet, and the numeral of each character in turn.
  ("PermittedRepresentation", fun
    | .bytes a :: X => withNumerals a.length X fun X => do
      let x :: _ := X.toList | none
      some [.bits [decide (PermittedRepresentation (characters a) fun c => ((a.zip X.toList).lookup c).getD x)]]
    | _ => none),
  ("natural", fun
    | [.bytes a, .bytes X] => provided fun h => some (numerals (natural (characters a) (characters X) h))
    | _ => none),
  ("PermittedKeyLength", fun | [.int (.ofNat x)] => some [.bits [decide (PermittedKeyLength x)]] | _ => none),
  -- The supported bases are bytes.
  ("PermittedBases", fun | [.bytes x] => some [.bits [decide (PermittedBases (x.map (·.toNat)))]] | _ => none),
  ("CommonBase", fun
    | [.bytes x, .bytes y] => some [.bits [decide (CommonBase (x.map (·.toNat)) (y.map (·.toNat)))]]
    | _ => none),
  ("RecommendedMaxTlen", fun
    | .int (.ofNat maxTlen) :: x => do
      some [.bits [decide (RecommendedMaxTlen maxTlen (← x.mapM fun | .bytes T => some T | _ => none))]]
    | _ => none),
  ("RecommendedAssociation", fun x => do some [.bits [decide (RecommendedAssociation (← pairs x))]]),
  ("ceilLOG", fun
    | [.int (.ofNat x)] => provided fun h => some [.int (ceilLOG x h)]
    | _ => none),
  ("floorLog", fun
    | [.int (.ofNat radix), .int (.ofNat x)] => withNumerals radix [] fun _ =>
      provided fun h => some [.int (FF3.floorLog radix x h)]
    | _ => none),
  ("BYTELEN", fun | [x] => withBits x fun X => provided fun h => some [.int (BYTELEN X h)] | _ => none),
  ("substring", fun
    | .int (.ofNat i) :: .int (.ofNat j) :: X =>
      provided fun h => some (substring (⟨X.toArray, rfl⟩ : Vector _ X.length) i j h)
    | _ => none),
  -- The base, the number of rounds, `u`, `v`, and the numerals of both parts.
  ("Feistel.Encryption", fun
    | .int (.ofNat radix) :: .int (.ofNat r) :: .int (.ofNat u) :: .int (.ofNat v) :: X => withNumerals radix X fun X => do
      let (A, B) := Feistel.Encryption (u := u) (v := v) NUM_radix (STR radix · · (Fin.isLt _)) r (round · · ·)
        (← vector? _ (X.toList.take u), ← vector? _ (X.toList.drop u))
      some (numerals (A ++ B))
    | _ => none),
  ("Feistel.Decryption", fun
    | .int (.ofNat radix) :: .int (.ofNat r) :: .int (.ofNat u) :: .int (.ofNat v) :: X => withNumerals radix X fun X => do
      let (A, B) := Feistel.Decryption (u := u) (v := v) NUM_radix (STR radix · · (Fin.isLt _)) r (round · · ·)
        (← vector? _ (X.toList.take (length u v r)), ← vector? _ (X.toList.drop (length u v r)))
      some (numerals (A ++ B))
    | _ => none),
  ("NUM_radix", fun
    | .int (.ofNat radix) :: X => withNumerals radix X fun X => some [.int (NUM_radix X)]
    | _ => none),
  ("NUM", fun | [x] => withBits x fun X => provided fun h => some [.int (NUM X h)] | _ => none),
  ("STR", fun
    | [.int (.ofNat radix), .int (.ofNat m), .int (.ofNat x)] => withNumerals radix [] fun _ =>
      provided fun h => some (numerals (STR radix m x h))
    | _ => none),
  ("bytes", fun
    | [.int (.ofNat x), .int (.ofNat s)] => provided fun h => some [.bits (bytes x s h)]
    | _ => none),
  ("REV", fun
    | .int (.ofNat radix) :: X => withNumerals radix X fun X => some (numerals (REV X))
    | _ => none),
  ("REVB", fun | [x] => withBits x fun X => provided fun h => do some [← like x (REVB X h)] | _ => none),
  ("PRF", fun
    | [.bytes K, x] => do
      let X ← bits x
      provided fun h => do some [← like x (PRF (← aes K) X h)]
    | _ => none),
  ("FF1.Parameters", fun
    | [.int (.ofNat radix), .int (.ofNat minlen), .int (.ofNat maxlen)] =>
      withNumerals radix [] fun _ => some [.bits [decide (FF1.Parameters radix minlen maxlen)]]
    | _ => none),
  ("FF3.Parameters", fun
    | [.int (.ofNat radix), .int (.ofNat minlen), .int (.ofNat maxlen)] =>
      withNumerals radix [] fun _ => some [.bits [decide (FF3.Parameters radix minlen maxlen)]]
    | _ => none),
  ("SuggestedMinimum", fun
    | [.int (.ofNat radix), .int (.ofNat minlen)] => some [.bits [decide (SuggestedMinimum radix minlen)]]
    | _ => none),
  ("RecommendedTweaks", fun x => do
    some [.bits [decide (RecommendedTweaks (← x.mapM fun | .bytes T => some (bitsOfBytesMsb T) | _ => none))]]),
  ff1 "FF1.Encrypt" fun r a b c _ _ _ E T X => provided fun h => some (numerals (FF1.Encrypt r a b c E T X h)),
  ff1 "FF1.Decrypt" fun r a b c _ _ _ E T X => provided fun h => some (numerals (FF1.Decrypt r a b c E T X h)),
  ff3 "FF3.Encrypt" fun r a b _ _ _ E K T X => provided fun h => some (numerals (FF3.Encrypt r a b E K T X h)),
  ff3 "FF3.Decrypt" fun r a b _ _ _ E K T X => provided fun h => some (numerals (FF3.Decrypt r a b E K T X h))]

end Run.Sp80038g
