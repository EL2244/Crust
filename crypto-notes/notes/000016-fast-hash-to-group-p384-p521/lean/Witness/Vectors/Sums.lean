import Spec.Baselines
import Spec.Points
import Witness.Vectors

/-! # The vectors of the total branch, once and twice, and of the sixth-root map -/
namespace HashToGroup.Vectors
open Standards Sp800186

variable {p : Nat} [NeZero p]

/-- The coordinates as one number of 2L bytes, and 0 for the identity. -/
def uncompressed (L : Nat) (P : Option (GF p × GF p)) : Nat := P.elim 0 fun (x, y) => x.val * 256 ^ L + y.val

def evaluates (L : Nat) (f : GF p × GF p → Option (GF p × GF p)) : (Nat × Nat) × (Nat × Nat) → Bool
  | (X, out) => (input L X).any fun bytes => out.1 = 2 * L ∧ uncompressed L (f (halves L bytes)) = out.2

def branches (E : Weierstrass (GF p)) (L : Nat) : (Nat × Nat) × (Nat × Nat) → Bool
  | (X, out) => X.1 = L ∧ out.1 = 2 * L ∧ uncompressed L (affine (TOTAL E (half (string X)))) = out.2

theorem totalBranch_384 : ∀ row ∈ totalBranch384, branches E384 48 row := by
  simp only [totalBranch384, List.forall_mem_cons]; and_intros <;> decide +kernel

theorem totalBranch_521 : ∀ row ∈ totalBranch521, branches E521 66 row := by
  simp only [totalBranch521, List.forall_mem_cons]; and_intros <;> decide +kernel

theorem totalTwice_384 : ∀ row ∈ totalTwice384, evaluates 48 (fun c => Baseline.totalTwice E384 c.1 c.2) row := by
  simp only [totalTwice384, List.forall_mem_cons]; and_intros <;> decide +kernel

theorem totalTwice_521 : ∀ row ∈ totalTwice521, evaluates 66 (fun c => Baseline.totalTwice E521 c.1 c.2) row := by
  simp only [totalTwice521, List.forall_mem_cons]; and_intros <;> decide +kernel

theorem sixthRoot_384 : ∀ row ∈ sixthRoot384, evaluates 48 (fun c => affine (SixthRoot.MAP E384 c)) row := by
  simp only [sixthRoot384, List.forall_mem_cons]; and_intros <;> decide +kernel

end HashToGroup.Vectors
