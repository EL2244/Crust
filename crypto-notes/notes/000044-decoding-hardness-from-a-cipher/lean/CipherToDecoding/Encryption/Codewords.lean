import Mathlib
import Shared.Cryptography.Noise.Elimination
import Shared.Cryptography.Noise.Reductions

/-!
# From syndromes to noisy codewords

Let `H` be a uniform matrix of parity checks. If the syndrome `H e` looks uniform given `H`, then so does `y + e` for a
uniform word `y` of the code. The reason is that `y + e` is a uniform solution `z` of `H z = H e`, and Gaussian
elimination samples such a solution.
-/

noncomputable section
namespace CipherToDecoding.Alekhnovich
open Complexity Cryptography Matrix Noise
open Fintype (card)

variable {R C : Type} [Fintype R] [Fintype C]

/-- A uniform word of the code with the parity checks `H`, plus an error. -/
def noisyCodeword (H : Matrix R C F2) (error : Law (C → F2)) : Law (C → F2) :=
  ((unif _).cond (H *ᵥ · = 0)).bind fun y => error.map (y + ·)

variable [DecidableEq R] [DecidableEq C]

/-- Corrects the vector `u` to a solution `z` of `H z = s`, if there is one. -/
def solve (H : Matrix R C F2) (s : R → F2) (u : C → F2) : C → F2 := u + generalizedInverse H *ᵥ (s - H *ᵥ u)

theorem hasCirc_solve {N : ℕ} (rows : card R ≤ N) (columns : card C ≤ N) (u : C → F2) :
    HasCirc (fun p : Matrix R C F2 × (R → F2) => solve p.1 p.2 u) (27 * N ^ 5) := by
  have p := IsProj.id (α := Matrix R C F2 × (R → F2))
  have start := (IsProj.const (α := Matrix R C F2 × (R → F2)) u).hasCirc (s := 0)
  have inverse := hasCirc_generalizedInverse (F := F2) ringCirc_F2 (IsProj.op (fun x _ => x⁻¹) .id .id) rows columns
  refine (ringCirc_F2.addVec start (ringCirc_F2.mulVec (inverse.comp_proj p.fst)
    (ringCirc_F2.subVec (p.snd.hasCirc (s := 0)) (ringCirc_F2.mulVec (p.fst.hasCirc (s := 0)) start)))).mono ?_
  linarith [Nat.mul_le_mul rows columns, Nat.le_mul_self N, Nat.mul_le_mul_left N (Nat.le_self_pow (n := 4) nofun N)]

/-- Corrected uniform vectors are uniform in the code. -/
theorem law_solve_zero (H : Matrix R C F2) : law (solve H 0) = (unif _).cond (H *ᵥ · = 0) := by
  have member (u) : H *ᵥ solve H 0 u = 0 := by
    rw [solve, zero_sub, mulVec_add, mulVec_neg, mulVec_neg, mulVec_mulVec, mulVec_mulVec, mul_generalizedInverse_mul,
      add_neg_cancel]
  have uniform : (law fun u => (⟨solve H 0 u, member u⟩ : LinearMap.ker H.mulVecLin)) = unif _ := by
    refine law_additive (fun u v => Subtype.ext ?_) fun ⟨y, (zero : H *ᵥ y = 0)⟩ => ⟨y, by simp [solve, zero]⟩
    change solve H 0 (u + v) = solve H 0 u + solve H 0 v
    simp only [solve, zero_sub, mulVec_add, neg_add]
    exact add_add_add_comm _ _ _ _
  have : Nonempty {y // H *ᵥ y = 0} := ⟨⟨0, mulVec_zero H⟩⟩
  exact (law_comp uniform Subtype.val).trans (unif_cond_eq_law (H *ᵥ · = 0)).symm

/-- A noisy codeword is a uniform solution for the syndrome of its error. -/
theorem ex_noisyCodeword (H : Matrix R C F2) (error : Law (C → F2)) (φ : (C → F2) → ℝ) :
    (noisyCodeword H error).ex φ = error.ex fun e => (unif _).ex fun u => φ (solve H (H *ᵥ e) u) := by
  simp only [noisyCodeword, ← law_solve_zero, Law.ex_bind, Law.ex_map, ex_law]
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun e => Eq.trans (Law.ex_congr _ fun u => congrArg φ ?_)
    (ex_unif_comp (law_add_right e) fun u => φ (solve H (H *ᵥ e) u))
  rw [solve, solve, mulVec_add H, sub_add_cancel_right, zero_sub, add_right_comm]

/-- If syndromes look uniform, then so do noisy codewords. -/
theorem indist_noisyCodeword {error : Law (C → F2)} {N S T : ℕ} {ε : ℝ}
    (h : noisySample error id (fun _ => (0 : R → F2)) ≈[T, ε] unif _) (rows : card R ≤ N) (columns : card C ≤ N)
    (size : S + 27 * N ^ 5 ≤ T) :
    ((unif (Matrix R C F2)).bind fun H => (noisyCodeword H error).map (H, ·)) ≈[S, ε + 2 ^ card R / 2 ^ card C]
      unif _ := by
  have solved : ((unif (Matrix R C F2)).bind fun H => (noisyCodeword H error).map (H, ·)) ≈[S, ε]
      (unif _).bind fun H => (unif _).bind fun s => law fun u => (H, solve H s u) := by
    refine (congrArg₂ (Indist S ε) (Law.ext' fun φ => ?_) (Law.ext' fun φ => ?_)).mp (Indist.bind (unif _) fun u =>
      h.map ((IsProj.id.fst.hasCirc (s := 0)).prodMk (hasCirc_solve rows columns u)) (by omega))
    · simp only [noisySample, Law.ex_bind, Law.ex_map, ex_law, ex_noisyCodeword, Law.ex_comm _ error, id, add_zero]
      exact Law.ex_congr _ fun e => Law.ex_comm _ _ _
    · simp only [Law.ex_bind, Law.ex_map, ex_law]
      rw [Law.ex_comm, ex_unif_pair]
  -- if the checks are independent, a uniform syndrome is the syndrome of a uniform error
  have uniform (H : Matrix R C F2) (independent : ¬¬∀ s, Hᵀ *ᵥ s = 0 → s = 0) :
      ((unif _).bind fun s => law fun u => (H, solve H s u)) = law fun z : C → F2 => (H, z) := Law.ext' fun φ => by
    obtain ⟨G, right⟩ := exists_rightInverse (not_not.1 independent)
    have onto : law (H *ᵥ ·) = unif (R → F2) := law_additive (mulVec_add H) fun s => ⟨G *ᵥ s, by simp [right]⟩
    simp only [Law.ex_bind, ex_law]
    rw [← ex_unif_comp onto, ← ex_noisyCodeword H (unif _) fun z => φ (H, z), noisyCodeword]
    simp only [unif_map, law_add_left, Law.bind_const]
  have close := (Close.of_bad (unif _) uniform).mono pr_dependent_rows
  rw [ZMod.card, Nat.cast_ofNat] at close
  rw [← unif_prod_unif]
  exact solved.trans close.indist

end CipherToDecoding.Alekhnovich
