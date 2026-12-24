import Run.Domain
import Standards.Rfc4648

/-! A string is written as its bytes in UTF-8. -/
namespace Run.Rfc4648
open Standards Standards.Rfc4648 Run.Domain

def text : Reader String := do String.fromUTF8? ⟨((← bytes).map .ofBitVec).toArray⟩
def showText (s : String) : Value := .bytes (s.toUTF8.toList.map (·.toBitVec))
def result {α : Type} (x : Option α) (f : α → List Value) : List Value := x.elim [.fail] f

def ops : List Op :=
  [("BASE64", base64), ("BASE64URL-PADDED", base64url), ("BASE32", base32), ("BASE32-HEX", base32hex),
    ("BASE16", base16)].flatMap fun (name, E) => [
  op name do pure [showText (E.encode (← bytes))],
  op s!"{name}.decode" do pure (result (E.decode (← flag) (← text)) fun X => [.bytes X])]

end Run.Rfc4648
