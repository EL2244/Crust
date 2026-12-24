import ThreeQueryLCC.Linear.FiniteField
import ThreeQueryLCC.Correctors.ThreeQueries
import ThreeQueryLCC.Correctors.ManyQueries
import ThreeQueryLCC.FixedVectors.Theorem
import ThreeQueryLCC.AnyField.Theorem
import ThreeQueryLCC.Constructions.Grid
import ThreeQueryLCC.Constructions.ReedMuller
import ThreeQueryLCC.Constructions.Tight
import ThreeQueryLCC.Corollaries
import ThreeQueryLCC.Sanity

/-!
# All the results

Each statement of `ThreeQueryLCC.Statements`, with its proof.
-/

namespace ThreeQueryLCC

/-! Arbitrary codes. A corrector gives a quadratic family of matrices, with a fixed vector for each codeword
(`Correctors`). Measuring copies of a state finds a direction in which many of the matrices are large (`Guess`), and a
bounded number of such directions locate the fixed vectors (`FixedVectors`). -/

example : ThreeQueryBound := threeQueryBound
example : ThreeQueryLength := threeQueryLength
example : ManyQueryBound := manyQueryBound
example : ManyQueryLinearBound := manyQueryLinearBound

/-! Linear codes: the entropy of a sum of columns (`Linear`), and a count of polynomials (`AnyField`). -/

example : FiniteFieldBound := finiteFieldBound
example : AnyFieldBound := anyFieldBound

/-! The codes (`Constructions`). -/

example : CodesOverEveryField := codesOverEveryField
example : ReedMullerIsCorrectable := reedMullerIsCorrectable
example : ReedMullerIsOptimal := reedMullerIsOptimal
example : FiniteFieldBoundIsTight := finiteFieldBoundIsTight
example : ThreeQueryBoundIsTight := threeQueryBoundIsTight

/-! The two forms of the definition (`Coins`). -/

example : AnyCoinsWillDo := anyCoinsWillDo

end ThreeQueryLCC
