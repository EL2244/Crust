import Shared.Complexity.Bits.Strings

/-! Splitting a string into blocks is a projection, and so is concatenating blocks. -/

noncomputable section

namespace Complexity

variable {m n : ℕ}

@[fun_prop] theorem isProj_blocks : IsProj (blocks m n) := IsProj.pi fun _ => IsProj.pi fun _ => IsProj.apply _

@[fun_prop] theorem isProj_blocks_symm : IsProj (blocks m n).symm :=
  IsProj.pi fun p => (IsProj.apply (finProdFinEquiv.symm p).2).comp (IsProj.apply (finProdFinEquiv.symm p).1)

end Complexity
