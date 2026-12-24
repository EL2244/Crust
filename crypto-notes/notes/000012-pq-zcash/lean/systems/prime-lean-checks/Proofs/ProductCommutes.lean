import Proofs.ProductTest
import Proofs.LiveCut
/-! The product does not read the order. -/
namespace PrimeDesign
theorem comm : Comm := fun a b l r h => (prod_iff a b l r).mpr ((h.map _).map _).prod_eq
end PrimeDesign
