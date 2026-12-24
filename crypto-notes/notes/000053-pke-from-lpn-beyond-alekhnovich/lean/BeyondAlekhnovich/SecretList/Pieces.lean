import BeyondAlekhnovich.Kronecker
import BeyondAlekhnovich.SecretList.MatrixProduct

/-!
# From Kronecker products to pieces of rank one

The algebra in the proof of Proposition 15.1. Fast matrix multiplication writes `Γ ⊗ U = (Γ ⊗ I)(I ⊗ U)` as a
combination of few matrices of rank one, which depend on the public factor `U` but not on the secret factor `Γ`.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity

variable {I J M X Y N T : Type} [Fintype J] [Fintype M] [Fintype X] [Fintype Y] [Fintype N] [Fintype T]

/-- A way to multiply any matrix `Z` by a very wide one, with one multiplication for each `t : T`. -/
structure FastProduct (X Y N T : Type) [Fintype N] [Fintype T] where
  left : T → X × N → F2
  right : T → Y × N → F2
  coeff : (X → Y → F2) → T → F2
  eq : ∀ Z x a y (v : N → F2), Z x y * v a = ∑ t, coeff Z t * (left t (x, a) * ∑ b, right t (y, b) * v b)

omit [Fintype X] [Fintype Y] in
theorem SpannedByRankOne.fastProduct [DecidableEq N] (h : SpannedByRankOne X Y N T) : Nonempty (FastProduct X Y N T) := by
  obtain ⟨l, r, h⟩ := h
  choose c hc using h
  refine ⟨l, r, c, fun Z x a y v => ?_⟩
  calc Z x y * v a = ∑ b, (if a = b then Z x y else 0) * v b := by simp
    _ = _ := by
      simp only [hc, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm

theorem narrow_of_rank_one {α β : Type} [Fintype α] [Fintype β] (u : α → F2) (v : β → F2) {ε : ℝ}
    (hε : 1 ≤ ε * Fintype.card α) : Narrow ε fun a b => u a * v b :=
  RankLE.of_rank_le (Matrix.rank_vecMulVec_le u v) (by simpa)

/-! ## One decomposition, for a small excess -/

/-- The families with the stacked matrices `M_t (I ⊗ U_ν)`, where `M_t = l t ⊗ r t`. -/
def stackedPieces (l : T → (J × X) × N → F2) (r : T → Y × N → F2) (U : Fam M N N) (k : M × T) : Fam J (X × N) (Y × N) :=
  fun j x y => l k.2 ((j, x.1), x.2) * ∑ b, r k.2 (y.1, b) * U k.1 b y.2

omit [Fintype M] [Fintype T] in
theorem thin_stackedPieces (l : T → (J × X) × N → F2) (r : T → Y × N → F2) (U : Fam M N N) {ε : ℝ} (h0 : 0 ≤ ε)
    (hε : 1 ≤ ε * Fintype.card (Y × N)) (k : M × T) : Thin ε (stackedPieces l r U k) :=
  .of_rows h0 (RankLE.congr (narrow_of_rank_one (fun y : Y × N => ∑ b, r k.2 (y.1, b) * U k.1 b y.2)
    (fun p : J × X × N => l k.2 ((p.1, p.2.1), p.2.2)) hε) fun _ _ => mul_comm ..)

omit [Fintype J] [Fintype X] [Fintype Y] in
theorem kron_eq_combine (P : FastProduct (J × X) Y N T) (Γ : J → Fam M X Y) (U : Fam M N N) :
    kron Γ U = combine (stackedPieces P.left P.right U) fun k => P.coeff (fun s => Γ s.1 k.1 s.2) k.2 := by
  funext j x y
  simp only [kron_apply, combine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun ν _ => P.eq (fun s => Γ s.1 ν s.2) (j, x.1) x.2 y.1 (U ν · y.2)

/-! ## Two decompositions, for a large excess -/

/-- The families `(M_t (I ⊗ U'_{ν', j} ⊗ U_ν))_j`. -/
def doublePieces (l : T → X × N → F2) (r : T → Y × N → F2) (U : Fam M N N) (U' : Fam M J J) (k : M × M × T) :
    Fam J (X × N) ((Y × J) × N) :=
  fun j x y => l k.2.2 x * ∑ b, r k.2.2 (y.1.1, b) * (U' k.2.1 y.1.2 j * U k.1 b y.2)

/-- The first term of (15.1), as a linear function of the transposed stacked matrices `W (i, ν)` of its secret
factors. -/
def firstTerm (U : Fam M N N) : Fam (I × M) Y (X × J) →ₗ[F2] Fam (I × J) (X × N) (Y × N) :=
  F2.linearMap <| .mk' (fun W j x y => ∑ ν, W (j.1, ν) y.1 (x.1, j.2) * U ν x.2 y.2)
    fun _ _ => by funext j x y; simp [add_mul, Finset.sum_add_distrib]

/-- If the secret factors are decomposed in their turn, we get the three terms (15.2) to (15.4): a combination of the
pieces, a term `L ⋆ W` in which `L` does not depend on `i`, and thin noise. -/
theorem shortened_of_two_decompositions {ζ : Type} [Fintype I] [Fintype ζ] (P : FastProduct X Y N T) (U : Fam M N N)
    {U' : Fam M J J} {ρ ε : ℝ} (h0 : 0 ≤ ρ) (hρ : 1 ≤ ρ * Fintype.card (X × N)) (hε : 0 ≤ ε) {ε' : ℝ} (le : ε + ε ≤ ε')
    {W : Fam (I × M) (Y × J) (X × J)} (hW : KroneckerSum ε U' W) {F : Fam (I × J) (X × N) ((Y × J) × N)} (thin : Thin ε F) :
    Shortened ρ ε' (0 : ζ → _) (doublePieces P.left P.right U U') (Function.curry (firstTerm U W + F)) := by
  obtain ⟨S, F', ⟨A, B, hA, hB, hF'⟩, rfl⟩ := hW
  have short : Narrow ε fun (s : J × X) (b : I × N × (Y × J) × N) => ∑ ν, B s.swap ((b.1, ν), b.2.2.1) * U ν b.2.1 b.2.2.2 :=
    hB.kron Prod.swap (fun _ => ()) (by simp [mul_comm]) _ fun ν _ (b : I × N × (Y × J) × N) => U ν b.2.1 b.2.2.2
  have thin' : Thin ε fun (j : I × J) (x : X × N) (y : (Y × J) × N) => ∑ ν, A y.1 ((j.1, ν), x.1, j.2) * U ν x.2 y.2 :=
    .of_rows hε (hA.kron Prod.fst Prod.snd (by simp) (fun ν (p : (I × J) × X × N) => ((p.1.1, ν), p.2.1, p.1.2))
      fun ν b p => U ν p.2.2 b)
  refine ⟨fun k => .of_columns h0 (narrow_of_rank_one _ _ hρ), 0, fun i k => P.coeff (fun x y => S (i, k.1) k.2.1 y x) k.2.2,
    _, Function.curry (_ + F), short.mono (by linarith), (thin'.add thin).mono le, fun i j x y => ?_⟩
  have pieces : combine (doublePieces P.left P.right U U') (fun k => P.coeff (fun x y => S (i, k.1) k.2.1 y x) k.2.2) j x y =
      ∑ ν, ∑ ν', S (i, ν) ν' y.1.1 x.1 * (U' ν' y.1.2 j * U ν x.2 y.2) := by
    simp only [combine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ν' _ =>
      (P.eq (fun x y => S (i, ν) ν' y x) x.1 x.2 y.1.1 fun b => U' ν' y.1.2 j * U ν b y.2).symm
  rw [pieces]
  show ∑ ν, (∑ ν', S (i, ν) ν' y.1.1 x.1 * U' ν' y.1.2 j + F' (i, ν) y.1 (x.1, j)) * U ν x.2 y.2 + F (i, j) x y = _
  simp only [hF', add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, combine, Pi.zero_apply, smul_zero,
    Finset.sum_const_zero, Function.curry, Pi.add_apply, Prod.swap]
  ring

/-! ## All of these have low degree in the public factors -/

omit [Fintype J] [Fintype X] [Fintype Y] [Fintype T]
variable [Finite I] [Finite J] [Finite X] [Finite Y]

theorem degLE_stackedPieces [Finite T] (l : T → (J × X) × N → F2) (r : T → Y × N → F2) :
    DegLE (fun U : Fam M N N => stackedPieces l r U) 1 :=
  degLE_pi.2 fun k => degLE_family fun j x y => by
    have entry (b : N) := degLE_entry (degLE_of_affine (IsAffine.id (α := Fam M N N))) k.1 b y.2
    simp only [stackedPieces]
    exact DegLE.const_smul (l _ _) (degLE_sum_mul (d := 0) (fun _ => DegLE.const _) entry le_rfl)

theorem degLE_firstTerm (W : Fam (I × M) Y (X × J)) : DegLE (fun U : Fam M N N => firstTerm U W) 1 :=
  degLE_family fun j x y => DegLE.sum Finset.univ fun ν _ =>
    DegLE.const_smul (W (j.1, ν) y.1 (x.1, j.2)) (degLE_entry (degLE_of_affine (IsAffine.id (α := Fam M N N))) ν x.2 y.2)

theorem degLE_doublePieces [Finite T] (l : T → X × N → F2) (r : T → Y × N → F2) :
    DegLE (fun π : Fam M N N × Fam M J J => doublePieces l r π.1 π.2) 2 :=
  degLE_pi.2 fun k => degLE_family fun j x y => by
    have both := IsAffine.id (α := Fam M N N × Fam M J J)
    have entries (b : N) :=
      (degLE_entry (degLE_of_affine both.snd) k.2.1 y.1.2 j).mul (degLE_entry (degLE_of_affine both.fst) k.1 b y.2)
    simp only [doublePieces]
    exact DegLE.const_smul (l _ _) (degLE_sum_mul (d := 0) (fun _ => DegLE.const _) entries le_rfl)

end BeyondAlekhnovich
