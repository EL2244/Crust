import Vrf.Symmetric.Rows.Proof.Primitive
import Vrf.Symmetric.Rows.Proof.Quantum
import Vrf.Symmetric.Rows.Witness.Short
import Vrf.Symmetric.Rows.Witness.Sets
/-! # The rows: top theorems -/
namespace Vrf.Symmetric.Rows.Top
theorem asconExact : Ascon128.Exact := Ascon128.exact
theorem size : Size.Count ∧ Size.Forms ∧ Size.Table := ⟨Size.count, Size.forms, Size.table⟩
theorem idealBinds : AtPrimitive ∧ IdealBinds ∧ ClassicalBinds := ⟨atPrimitive, Rows.idealBinds, classicalBinds⟩
theorem upTo : FromValues := fromValues
theorem held : Held ∧ Budgets := ⟨Rows.held, budgets⟩
theorem hashed : LeanAnyKey ∧ LeanUnique ∧ LeanCorrect ∧ LeanSecret := ⟨leanAnyKey, leanUnique, leanCorrect, leanSecret⟩
theorem ciphered : AesAnyKey ∧ AesUnique ∧ AesCorrect ∧ AesSecret := ⟨aesAnyKey, aesUnique, aesCorrect, aesSecret⟩
theorem quantum : QuantumSecret := quantumSecret
theorem listings : SumListing ∧ ModeListing ∧ ShortListing := ⟨sumListing, modeListing, shortListing⟩
theorem others : OthersAt := othersAt
theorem quick : QuickAt := quickAt
theorem aesSum : SumSecret := sumSecret
end Vrf.Symmetric.Rows.Top
