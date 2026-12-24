import Run.Basic
import Run.Modes
import Standards.Sp80038fSecond

/-! The cipher is AES. The first argument is 0 if the designated cipher function is the forward transformation
and 1 if it is the inverse. A length outside Table 1 gives `fail`. Each name begins with `second.`. -/
namespace Run.Sp80038fSecond
open Standards Standards.Sp80038fSecond Run.Modes

instance (a b u l : Nat) : Decidable (Range a b u l) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance : DecidablePred KW.Plaintext := fun _ => inferInstanceAs (Decidable (Range ..))
instance : DecidablePred KW.Ciphertext := fun _ => inferInstanceAs (Decidable (Range ..))
instance : DecidablePred KWP.Plaintext := fun _ => inferInstanceAs (Decidable (Range ..))
instance : DecidablePred KWP.Ciphertext := fun _ => inferInstanceAs (Decidable (Range ..))
instance : DecidablePred Wrappable := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def op (name : String) (decrypts : Bool) (D : Nat → Prop) [DecidablePred D]
    (f : (Block → Block) → (X : Bits) → D X.length → Option Bits) : Op :=
  ("second." ++ name, fun
    | [.int d, .bytes k, x] => do
      let X ← bits x
      if h : D X.length then
        match f (← if (d == 1) ^^ decrypts then aesInverse k else aes k) X h with | some y => some [← like x y] | none => some [.fail]
      else some [.fail]
    | _ => none)

def ops : List Op := Basic.ops ++ Modes.ops ++ [
  ("second.lengths", fun
    | [.int (.ofNat n)] =>
      some [.bits [KW.Plaintext n, KW.Ciphertext n, KWP.Plaintext n, KWP.Ciphertext n, Wrappable n]]
    | _ => none),
  op "W" false Wrappable fun E X h => some (W E X h),
  op "W-1" true Wrappable fun E X h => some (W' E X h),
  op "KW-AE" false KW.Plaintext fun E X h => some (KW_AE E ⟨_, id⟩ X h),
  op "KW-AD" true KW.Ciphertext fun E X h => (·.toList) <$> KW_AD E ⟨_, id⟩ X h,
  op "KWP-AE" false KWP.Plaintext fun E X h => some (KWP_AE E ⟨_, id⟩ X h),
  op "KWP-AD" true KWP.Ciphertext fun E X h => KWP_AD E ⟨_, id⟩ X h]

end Run.Sp80038fSecond
