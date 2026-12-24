import ShiftConjugacy.Arithmetic.NormedLattices
import Shared.LinearAlgebra.Determinant
/-!
# Weighted lattices and small matrices

A weighted lattice is ℤ^d with the norm ∑ |v_j| s_j, in which the basis vectors may have very different lengths s_j.
Whether a map between two such lattices is bounded can be read off its entries. When all the lengths are 1, the bounded
maps are the matrices of bounded height, which we call small.
-/
namespace ShiftConjugacy.Arithmetic
open Matrix Finset
open scoped Nat
variable {ι : Type} [Fintype ι] {n n' d b : ℕ} {G : NormedLattice ι} {g g' : Matrix ι ι ℚ}

/-- A length for each basis vector. -/
structure Weights (ι : Type) where
  length : ι → ℝ
  pos : ∀ i, 0 < length i

instance : CoeFun (Weights ι) fun _ => ι → ℝ := ⟨Weights.length⟩

def Weights.one : Weights ι := ⟨fun _ => 1, fun _ => one_pos⟩

/-- ℤ^d with the norm ∑ |v_j| s_j. -/
def weighted (s : Weights ι) : NormedLattice ι where
  points :=
    { carrier := {v | ∀ i, v i ∈ ints}
      add_mem' := fun h h' i => add_mem (h i) (h' i)
      zero_mem' := fun _ => zero_mem _
      neg_mem' := fun h i => neg_mem (h i) }
  norm := .of (fun v => ∑ i, |(v i : ℝ)| * s i)
    (fun v w => by
      simp only [← sum_add_distrib, ← add_mul, Pi.add_apply, Rat.cast_add]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (abs_add_le ..) (s.pos i).le)
    fun c v => by simp [mul_sum, mul_assoc, show ‖c‖ = |(c : ℝ)| from rfl]

/-- ℤ^d with the norm ∑ |v_j|. -/
abbrev standard : NormedLattice ι := weighted .one

/-- A rational matrix of bounded height. -/
abbrev Small (n : ℕ) (g : Matrix ι ι ℚ) : Prop := Bounded n standard standard g

variable {s s' : Weights ι}

theorem weighted_norm (v : ι → ℚ) : (weighted s).norm v = ∑ i, |(v i : ℝ)| * s i := rfl

theorem le_weighted_norm (s : Weights ι) (v : ι → ℚ) (i : ι) : |(v i : ℝ)| * s i ≤ (weighted s).norm v := by
  rw [weighted_norm]; exact single_le_sum (fun i _ => mul_nonneg (abs_nonneg (v i : ℝ)) (s.pos i).le) (mem_univ i)

theorem NormedLattice.norm_vecMul_le (G : NormedLattice ι) (v : ι → ℚ) (g : Matrix ι ι ℚ) :
    G.norm (v ᵥ* g) ≤ ∑ j, |(v j : ℝ)| * G.norm (g j) := by
  simpa only [vecMul_eq_sum, G.norm_smul] using
    le_sum_of_subadditive G.norm (map_zero _).le (map_add_le_add _) univ fun j => v j • g j

/-- It is enough to bound a map on the basis vectors. -/
theorem bounded_of_rows (pos : 0 < n) (le : ∀ j, G.norm (g j) ≤ n * s j) (mem : ∀ j, (n ! : ℚ) • g j ∈ G.points) :
    Bounded n (weighted s) G g where
  pos := pos
  norm_le v := (G.norm_vecMul_le v g).trans <| by
    rw [weighted_norm, mul_sum]
    exact sum_le_sum fun j _ => by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (le j) (abs_nonneg _)
  mem v hv := by
    rw [vecMul_eq_sum, smul_sum]
    exact sum_mem fun j _ => by rw [smul_comm]; exact G.smul_mem (hv j) (mem j)

/-- A matrix is small if its entries are bounded and have a small common denominator. -/
theorem small_of_entries (hd : Fintype.card ι ≤ d) (pos : 0 < n) (le : ∀ j k, |g j k| ≤ b)
    (mem : ∀ j k, n * g j k ∈ ints) : Small (d * b + n) g := by
  refine bounded_of_rows (by omega) (fun j => ?_)
    fun j k => mul_mem_ints_of_dvd (mem j k) (Nat.dvd_factorial pos (by omega))
  simp only [weighted_norm, Weights.one, mul_one]
  refine (sum_le_sum fun k _ => show |(g j k : ℝ)| ≤ b from mod_cast le j k).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact_mod_cast (Nat.mul_le_mul_right b hd).trans (Nat.le_add_right _ n)

theorem exists_denominator (v : ι → ℚ) : ∃ n : ℕ, 0 < n ∧ ∀ i, n * v i ∈ ints :=
  ⟨∏ i, (v i).den, prod_pos fun _ _ => Rat.den_pos _, fun i =>
    mul_mem_ints_of_dvd (n := (v i).den) (mem_ints.2 ⟨(v i).num, by simp⟩) (dvd_prod_of_mem _ (mem_univ i))⟩

theorem exists_small (g : Matrix ι ι ℚ) : ∃ n, Small n g := by
  obtain ⟨n, pos, h⟩ := exists_denominator fun p : ι × ι => g p.1 p.2
  choose b hb using fun p : ι × ι => exists_nat_ge |g p.1 p.2|
  exact ⟨_, small_of_entries (b := univ.sup b) le_rfl pos
    (fun j k => (hb (j, k)).trans (Nat.cast_le.2 (le_sup (mem_univ _)))) fun j k => h (j, k)⟩

variable [DecidableEq ι]

theorem exists_near (f : Frame ι) : ∃ n, Near n standard standard f :=
  let ⟨n, h⟩ := exists_small f.val
  let ⟨n', h'⟩ := exists_small f⁻¹.val
  ⟨n + n', h.mono (by omega), h'.mono (by omega)⟩

def toRat : Matrix ι ι ℤ →+* Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix

@[simp] theorem toRat_apply (Z : Matrix ι ι ℤ) (j k : ι) : toRat Z j k = Z j k := rfl

theorem toRat_injective : Function.Injective (toRat (ι := ι)) := Matrix.map_injective Int.cast_injective

theorem single_mem_weighted (s : Weights ι) (j : ι) : Pi.single j 1 ∈ (weighted s).points := fun i => by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]

theorem weighted_norm_single (s : Weights ι) (j : ι) : (weighted s).norm (Pi.single j 1) = s j := by
  rw [weighted_norm, sum_eq_single j] <;> simp +contextual

namespace Bounded
variable (h : Bounded n (weighted s) (weighted s') g)
include h

theorem row_le (j : ι) : (weighted s').norm (g j) ≤ n * s j := by
  have := h.norm_le (Pi.single j 1)
  rwa [single_one_vecMul, weighted_norm_single] at this

theorem entry_le (j k : ι) : |(g j k : ℝ)| * s' k ≤ n * s j := (le_weighted_norm s' (g j) k).trans (h.row_le j)

/-- An entry is small unless it leads from a long basis vector to a much shorter one. -/
theorem abs_le_of_weight_le {K : ℕ} {j k : ι} (le : s j ≤ K * s' k) : |g j k| ≤ (n * K : ℕ) := by
  have : |(g j k : ℝ)| ≤ n * K := le_of_mul_le_mul_right ((h.entry_le j k).trans (by rw [mul_assoc]; gcongr)) (s'.pos k)
  exact_mod_cast this

theorem entry_mem (j k : ι) : n ! * g j k ∈ ints := by
  have := h.mem _ (single_mem_weighted s j) k
  rwa [single_one_vecMul] at this

/-- A bounded map cannot take a short basis vector to one that is much longer. -/
theorem weight_le {j k : ι} (ne : g j k ≠ 0) : s' k ≤ (n ! * n : ℕ) * s j := calc
  s' k ≤ n ! * |(g j k : ℝ)| * s' k := le_mul_of_one_le_left (s'.pos k).le (one_le_of_mem_ints (h.entry_mem j k) ne)
  _ ≤ _ := by rw [Nat.cast_mul, mul_assoc, mul_assoc]; grw [h.entry_le j k]

/-- Entries may be erased. -/
theorem erase (e : ∀ j k, g' j k = g j k ∨ g' j k = 0) : Bounded n (weighted s) (weighted s') g' := by
  refine bounded_of_rows h.pos (fun j => le_trans (sum_le_sum fun k _ => ?_) (h.row_le j)) fun j k => ?_
  · refine mul_le_mul_of_nonneg_right ?_ (s'.pos k).le
    rcases e j k with e | e <;> simp [e]
  · rcases e j k with e | e <;> simp [e, h.entry_mem j k]

end Bounded

theorem Small.abs_le (h : Small n g) (j k : ι) : |g j k| ≤ n := by
  simpa using h.abs_le_of_weight_le (K := 1) (j := j) (k := k) (by simp [Weights.one])

/-- The numerators of a small matrix. -/
theorem Small.exists_int (h : Small n g) :
    ∃ Z : Matrix ι ι ℤ, (∀ j k, |Z j k| ≤ (n ! * n : ℕ)) ∧ toRat Z = (n ! : ℚ) • g := by
  choose Z hZ using fun j k => mem_ints.1 (h.entry_mem j k)
  refine ⟨of Z, fun j k => ?_, Matrix.ext hZ⟩
  have : |(Z j k : ℚ)| ≤ n ! * n := by
    rw [hZ, abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left (h.abs_le j k) (Nat.cast_nonneg _)
  exact_mod_cast this

def inverseBound (n : ℕ) : ℕ := n * (n ! * (n ! * (n ! * n) ^ n)) + n ! * (n ! * n) ^ n

/-- The inverse of a small matrix is small, by Cramer's rule. -/
theorem Small.inv {f : Frame ι} (h : Small n f.val) (hd : Fintype.card ι ≤ n) : Small (inverseBound n) f⁻¹.val := by
  obtain ⟨Z, small, e⟩ := h.exists_int
  have pos : 0 < n ! * n := Nat.mul_pos n.factorial_pos h.pos
  have worst : ((Fintype.card ι)! * ((n ! * n : ℕ) : ℤ) ^ Fintype.card ι) ≤ (n ! * (n ! * n) ^ n : ℕ) :=
    mod_cast Nat.mul_le_mul (Nat.factorial_le hd) (Nat.pow_le_pow_right pos hd)
  have det_ne : (Z.det : ℚ) ≠ 0 := by
    rw [show ((Z.det : ℤ) : ℚ) = (toRat Z).det from Int.cast_det Z, e, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 n.factorial_ne_zero)) (isUnit_iff_det_ne_zero.1 f.isUnit)
  have cramer (j k) : Z.det * f⁻¹.val j k = n ! * Z.adjugate j k := by
    have adj : toRat Z * toRat Z.adjugate = (Z.det : ℚ) • 1 := by
      rw [← map_mul, mul_adjugate, map_zsmul, map_one, Int.cast_smul_eq_zsmul]
    replace adj := congrArg (fun M => (f⁻¹.val * M) j k) adj.symm
    simpa only [e, Matrix.smul_mul, Matrix.mul_smul, Units.inv_mul_cancel_left, mul_one, Matrix.smul_apply, smul_eq_mul,
      toRat_apply] using adj
  have size (j k) : |f⁻¹.val j k| ≤ (n ! * (n ! * (n ! * n) ^ n) : ℕ) := by
    have det : 1 ≤ |(Z.det : ℚ)| := mod_cast Int.one_le_abs (Int.cast_ne_zero.1 det_ne)
    have adjugate := (abs_adjugate_le_factorial_mul_pow (Nat.one_le_cast.2 pos) small j k).trans worst
    refine (le_mul_of_one_le_left (abs_nonneg _) det).trans ?_
    rw [← abs_mul, cramer, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast adjugate) (Nat.cast_nonneg _)
  have denominator (j k) : Z.det.natAbs * f⁻¹.val j k ∈ ints := by
    rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, mul_assoc, cramer]
    exact mul_mem (intCast_mem _ _) (mul_mem (natCast_mem _ _) (intCast_mem _ _))
  refine (small_of_entries hd (Int.natAbs_pos.2 (Int.cast_ne_zero.1 det_ne)) size denominator).mono
    (Nat.add_le_add_left ?_ _)
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  exact (abs_det_le_factorial_mul_pow small).trans worst

end ShiftConjugacy.Arithmetic
