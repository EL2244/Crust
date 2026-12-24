import WalkingOut.Definitions.Codes
import SearchToDecision.Codes.FullRank
import SearchToDecision.Sanity
import Shared.Complexity.Circuit.OnBits
import Shared.Cryptography.Indist

/-!
# Codes under invertible matrices and masks (Section 7.2)

A code has exactly one generator matrix in reduced row echelon form. The invertible matrices act transitively on the
codes of one dimension, and the masks are a subgroup of them. At the end, the decision assumption is restated for the
type `Code`.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography Matrix LinearCode
open SearchToDecision hiding echelon advantage
open scoped RightActions

variable {F : Type} [Field F] {n k : ℕ} {G : Matrix (Fin k) (Fin n) F}

namespace Code

/-! ## Codes and their matrices -/

theorem isReducedRowEchelon_matrix (x : Code F n k) : x.matrix.IsReducedRowEchelon := (echelon_spec x.dimension).1

@[simp] theorem ofGenerator_matrix (x : Code F n k) : ofGenerator x.matrix = x.words := (echelon_spec x.dimension).2

@[simp] theorem rank_matrix (x : Code F n k) : x.matrix.rank = k := rank_echelon x.dimension

theorem matrix_injective : Function.Injective (matrix : Code F n k → _) := fun x y same =>
  Code.ext (by rw [← ofGenerator_matrix, same, ofGenerator_matrix])

/-- A generator matrix in reduced row echelon form is the matrix of its code. -/
theorem matrix_eq {x : Code F n k} (reduced : G.IsReducedRowEchelon) (generates : ofGenerator G = x.words) :
    x.matrix = G := ((eq_echelon_iff x.dimension G).2 ⟨reduced, generates⟩).symm

/-- The codes are the subspaces of dimension `k`. -/
def equivSubspaces : Code F n k ≃ {C : LinearCode F (Fin n) // dim C = k} where
  toFun x := ⟨x.words, x.dimension⟩
  invFun C := ⟨C.val, C.property⟩

instance [Finite F] : Finite (Code F n k) := .of_injective _ matrix_injective

instance [Fact (k ≤ n)] : Nonempty (Code F n k) := ⟨baseCode 0⟩

instance [Bits F] [Faithful F] : Faithful (Code F n k) :=
  ⟨fun _ _ same => matrix_injective (Faithful.inj same)⟩

/-- A circuit has the matrix of a code for free. -/
@[fun_prop] theorem isProj_matrix [Bits F] : IsProj fun x : Code F n k => x.matrix := IsProj.id (α := Code F n k)

/-! ## The action of invertible matrices -/

theorem mem_words_smul {x : Code F n k} {g : GL (Fin n) F} {w : Fin n → F} :
    w ∈ (x <• g).words ↔ ∃ v ∈ x.words, v ᵥ* g.val = w := Iff.rfl

/-- One can act on any generator matrix. -/
theorem ofGenerator_mul {x : Code F n k} (generates : ofGenerator G = x.words) (g : GL (Fin n) F) :
    ofGenerator (G * g.val) = (x <• g).words := by
  ext w
  simp [mem_words_smul, ← generates, mem_ofGenerator]

/-- Any code can be taken to any other. -/
theorem exists_smul_eq (x y : Code F n k) : ∃ g : GL (Fin n) F, x <• g = y := by
  obtain ⟨S, unit, takes⟩ := exists_unit_mul_eq (P := x.matrixᵀ) (P' := y.matrixᵀ) (by simp) (by simp)
  replace takes : x.matrix * Sᵀ = y.matrix := by simpa using congrArg transpose takes
  refine ⟨((isUnit_transpose S).2 unit).unit, Code.ext ?_⟩
  rw [← ofGenerator_mul x.ofGenerator_matrix, IsUnit.unit_spec, takes, ofGenerator_matrix]

/-- So a uniform invertible matrix takes a code to a uniform code. -/
theorem law_smul [Finite F] [Nonempty (Code F n k)] (x : Code F n k) :
    (law fun g : GL (Fin n) F => x <• g) = unif (Code F n k) := law_eq_unif_of_symm fun y z => by
  obtain ⟨h, rfl⟩ := z.exists_smul_eq y
  exact ⟨Equiv.mulRight h, fun g => by simp [mul_smul]⟩

end Code

/-! ## Masks -/

namespace Mask

@[simp] theorem coe_toGL (g : Mask F n) : g.toGL.val = g.matrix := rfl

variable (F n) in
/-- The product of two masks has the product of their matrices. -/
def toGLHom : Mask F n →* GL (Fin n) F := .mk' toGL fun g h => Units.ext (g.matrix_mul h)

@[simp] theorem coe_toGLHom : ⇑(toGLHom F n) = toGL := rfl

@[simp] theorem toGL_one : toGL (1 : Mask F n) = 1 := (toGLHom F n).map_one

theorem toGL_mul (g h : Mask F n) : toGL (g * h) = g.toGL * h.toGL := (toGLHom F n).map_mul g h

/-- Column `j` of the matrix shows both `π j` and `γ j`. -/
theorem matrix_injective : Function.Injective fun g : Mask F n => g.matrix := fun g h same => by
  have entry (j : Fin n) : (g.scalar j : F) = if g.perm j = h.perm j then (h.scalar j : F) else 0 := by
    simpa [MonomialMap.matrix] using congrFun₂ same (g.perm j) j
  have perm (j : Fin n) : g.perm j = h.perm j := by_contra fun ne => by simpa [ne] using entry j
  exact MonomialMap.ext (Equiv.ext perm) (funext fun j => Units.ext (by simpa [perm] using entry j))

theorem toGL_injective : Function.Injective (toGL : Mask F n → _) := fun _ _ same =>
  matrix_injective (congrArg Units.val same)

/-- So the masks that Theorem 8.6 gives to Eve are given in full. -/
instance [Bits F] [Faithful F] : Faithful (Mask F n) :=
  ⟨fun _ _ same => matrix_injective (Faithful.inj (α := Matrix (Fin n) (Fin n) F) same)⟩

@[fun_prop] theorem isProj_matrix [Bits F] : IsProj fun g : Mask F n => g.matrix := IsProj.id (α := Mask F n)

end Mask

theorem Code.smul_mask (x : Code F n k) (g : Mask F n) : x <• g = x <• g.toGL := rfl

/-- `x (g h) = (x g) h`. -/
instance : MulAction (Mask F n)ᵐᵒᵖ (Code F n k) where
  one_smul x := show x <• Mask.toGL (1 : Mask F n) = x by simp
  mul_smul g h x := show x <• Mask.toGL (h.unop * g.unop) = x <• Mask.toGL h.unop <• Mask.toGL g.unop by
    rw [Mask.toGL_mul, op_smul_mul]

/-! ## The assumption -/

/-- A circuit sees only the bits of its input, and can be run on any string. -/
theorem indist_map_bits_iff {X : Type} [Bits X] {μ ν : Law X} {S : ℕ} {ε : ℝ} :
    μ.map bits ≈[S, ε] ν.map bits ↔ μ ≈[S, ε] ν := by
  refine ⟨fun fooled D size => ?_, fun fooled => fooled.map_proj IsProj.id.bits⟩
  obtain ⟨onBits, size, agrees⟩ := size.exists_on_bits
  have same (x : X) : onBits (bits x) () = D x := congrFun (agrees x) ()
  simpa only [Law.pr_map, same] using fooled (onBits · ()) ((IsProj.apply (δ := fun _ => F2) _).comp_circ size)

variable [Fintype F] [Nonempty (Code F n k)]

/-- Note 000046's random code is a uniform member of `Code F n k`. -/
theorem randomCode_eq_law : randomCode F n k = law fun x : Code F n k => x.words :=
  have := Nonempty.map Code.equivSubspaces ‹Nonempty (Code F n k)›
  (unif_cond_eq_law _).trans (law_equiv Code.equivSubspaces _).symm

/-- The decision assumption says that `(x, x g) ≈ (x, x')`, for uniform codes `x, x'` and a uniform mask `g`. -/
theorem dce_iff [Bits F] {S : ℕ} {ε : ℝ} : DCE F n k S ε ↔
    (law fun p : Code F n k × Mask F n => (p.1, p.1 <• p.2)) ≈[S, ε] unif (Code F n k × Code F n k) := by
  have same_bits : bits = fun p : Code F n k × Code F n k => bits (present k (p.1.words, p.2.words)) := by
    ext p (_ | _) <;> rfl
  rw [DCE, ← indist_map_bits_iff, ← indist_map_bits_iff (X := Code F n k × Code F n k), same_bits, equivalentCodes,
    independentCodes, randomCode_eq_law, law_prod, ← unif_prod_unif]
  rfl

end WalkingOut
