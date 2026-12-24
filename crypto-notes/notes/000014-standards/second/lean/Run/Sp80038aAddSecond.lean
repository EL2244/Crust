import Run.Sp80038aSecond
import Standards.Sp80038aAddSecond

/-! The arguments are those of the CBC mode in `Run.Sp80038aSecond`. -/
namespace Run.Sp80038aAddSecond
open Standards Standards.Sp80038aSecond Standards.Sp80038aAddSecond
open Run.Modes (bits like)
open Run.Sp80038aSecond (forward inverse)

def variant (name : String) (cipher : (b : Nat) → Value → Option (Block b → Block b))
    (f : {b : Nat} → [NeZero b] → (Block b → Block b) → Block b → (X : Bits) → b ≤ X.length → Vector Bool X.length) :
    Op :=
  (name, fun
    | [k, iv, x] => do
      let (IV, X) := (← bits iv, ← bits x)
      let b := IV.length - 1 + 1
      if h : _ then some [← like x (f (← cipher b k) (← vector? b IV) X h)] else some [.fail]
    | _ => none)

def ops : List Op := List.map (fun (name, f) => ("second." ++ name, f)) [
  variant "CBC-CS1-Encrypt" forward @CBC_CS1_Encrypt, variant "CBC-CS1-Decrypt" inverse @CBC_CS1_Decrypt,
  variant "CBC-CS2-Encrypt" forward @CBC_CS2_Encrypt, variant "CBC-CS2-Decrypt" inverse @CBC_CS2_Decrypt,
  variant "CBC-CS3-Encrypt" forward @CBC_CS3_Encrypt, variant "CBC-CS3-Decrypt" inverse @CBC_CS3_Decrypt,
  ("blocks", fun
    | [.int (.ofNat (b + 1)), .int (.ofNat k), .bits X] =>
      if h : _ then some ((blocks (b + 1) k X h).toList.map fun x : Block _ => .bits x) else some [.fail]
    | _ => none)]

end Run.Sp80038aAddSecond
