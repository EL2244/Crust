import Mathlib
/-!
# Normed lattices

A rational matrix can be large in two ways: in size, and in denominator. A lattice with a norm measures both at once.
`Bounded n G G' g` says that the map g has neither fault, and `Near` says so of a map and its inverse.
-/
namespace ShiftConjugacy.Arithmetic
open Matrix Finset
open scoped Nat
variable {ι : Type} {n n' : ℕ}

/-- The integers among the rationals. -/
def ints : Subring ℚ := (Int.castRingHom ℚ).range

theorem mem_ints {c : ℚ} : c ∈ ints ↔ ∃ z : ℤ, z = c := RingHom.mem_range

theorem one_le_of_mem_ints {c : ℚ} (h : n ! * c ∈ ints) (ne : c ≠ 0) : 1 ≤ n ! * |(c : ℝ)| := by
  obtain ⟨z, hz⟩ := mem_ints.1 h
  have : 1 ≤ |(z : ℚ)| := mod_cast Int.one_le_abs (Int.cast_ne_zero.1 (hz.trans_ne (by positivity)))
  rw [hz, abs_mul, Nat.abs_cast] at this
  exact_mod_cast this

theorem mul_mem_ints_of_dvd {c : ℚ} (h : n * c ∈ ints) (dvd : n ∣ n') : n' * c ∈ ints := by
  obtain ⟨k, rfl⟩ := dvd
  rw [Nat.cast_mul, mul_right_comm]; exact mul_mem h (natCast_mem _ _)

/-- A group of rational row vectors, and a seminorm on all rational row vectors. The ones that matter are at a finite
distance (`Near`) from the standard one, so they are lattices of full rank with a norm. -/
structure NormedLattice (ι : Type) where
  points : AddSubgroup (ι → ℚ)
  norm : Seminorm ℚ (ι → ℚ)

namespace NormedLattice
variable (G : NormedLattice ι)

theorem norm_smul (c : ℚ) (v : ι → ℚ) : G.norm (c • v) = |(c : ℝ)| * G.norm v := map_smul_eq_mul G.norm c v

theorem smul_mem {c : ℚ} {v : ι → ℚ} (hc : c ∈ ints) (hv : v ∈ G.points) : c • v ∈ G.points := by
  obtain ⟨z, rfl⟩ := mem_ints.1 hc
  rw [Int.cast_smul_eq_zsmul]; exact zsmul_mem hv z

theorem smul_mem_of_dvd {v : ι → ℚ} (h : (n : ℚ) • v ∈ G.points) (dvd : n ∣ n') : (n' : ℚ) • v ∈ G.points := by
  obtain ⟨k, rfl⟩ := dvd
  rw [mul_comm, Nat.cast_mul, mul_smul]; exact G.smul_mem (natCast_mem _ _) h

/-- The same normed lattice, in the coordinates given by the rows of `f`. -/
def comap [Fintype ι] (f : Matrix ι ι ℚ) : NormedLattice ι where
  points := G.points.comap f.vecMulLinear.toAddMonoidHom
  norm := G.norm.comp f.vecMulLinear

@[simp] theorem mem_comap [Fintype ι] {f : Matrix ι ι ℚ} {v : ι → ℚ} :
    v ∈ (G.comap f).points ↔ v ᵥ* f ∈ G.points := Iff.rfl

@[simp] theorem comap_norm [Fintype ι] (f : Matrix ι ι ℚ) (v : ι → ℚ) : (G.comap f).norm v = G.norm (v ᵥ* f) := rfl

end NormedLattice

variable [Fintype ι] {G G' G'' : NormedLattice ι} {g g' : Matrix ι ι ℚ}

/-- The map v ↦ v g from `G` to `G'` has norm at most `n`, and its denominator divides n!. The factorial makes this
bound subadditive and submultiplicative. -/
structure Bounded (n : ℕ) (G G' : NormedLattice ι) (g : Matrix ι ι ℚ) : Prop where
  pos : 0 < n
  norm_le : ∀ v, G'.norm (v ᵥ* g) ≤ n * G.norm v
  mem : ∀ v ∈ G.points, (n ! : ℚ) • (v ᵥ* g) ∈ G'.points

namespace Bounded

theorem mono (h : Bounded n G G' g) (le : n ≤ n') : Bounded n' G G' g where
  pos := h.pos.trans_le le
  norm_le v := (h.norm_le v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (apply_nonneg G.norm v))
  mem v hv := G'.smul_mem_of_dvd (h.mem v hv) (Nat.factorial_dvd_factorial le)

theorem zero : Bounded 1 G G' 0 := ⟨one_pos, by simp, by simp⟩

theorem one [DecidableEq ι] : Bounded 1 G G 1 := ⟨one_pos, by simp, by simp⟩

theorem neg (h : Bounded n G G' g) : Bounded n G G' (-g) :=
  ⟨h.pos, by simpa [vecMul_neg] using h.norm_le, by simpa [vecMul_neg] using h.mem⟩

theorem add (h : Bounded n G G' g) (h' : Bounded n' G G' g') : Bounded (n + n') G G' (g + g') where
  pos := Nat.add_pos_left h.pos _
  norm_le v := by
    rw [vecMul_add, Nat.cast_add, add_mul]; exact (map_add_le_add ..).trans (add_le_add (h.norm_le v) (h'.norm_le v))
  mem v hv := by
    rw [vecMul_add, smul_add]
    exact add_mem ((h.mono (Nat.le_add_right ..)).mem v hv) ((h'.mono (Nat.le_add_left ..)).mem v hv)

theorem sub (h : Bounded n G G' g) (h' : Bounded n' G G' g') : Bounded (n + n') G G' (g - g') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem mul (h : Bounded n G G' g) (h' : Bounded n' G' G'' g') : Bounded (n * n') G G'' (g * g') where
  pos := Nat.mul_pos h.pos h'.pos
  norm_le v := by
    rw [← vecMul_vecMul, mul_comm n, Nat.cast_mul, mul_assoc]
    exact (h'.norm_le _).trans (mul_le_mul_of_nonneg_left (h.norm_le v) (Nat.cast_nonneg _))
  mem v hv := by
    have := h'.mem _ (h.mem v hv)
    rw [smul_vecMul, vecMul_vecMul, smul_smul, ← Nat.cast_mul] at this
    refine G''.smul_mem_of_dvd this ?_
    obtain rfl | rfl | ⟨_, _⟩ : n = 1 ∨ n' = 1 ∨ 2 ≤ n ∧ 2 ≤ n' := by have := h.pos; have := h'.pos; omega
    · simp
    · simp
    · exact (Nat.factorial_mul_factorial_dvd_factorial_add ..).trans (Nat.factorial_dvd_factorial (by nlinarith))

theorem pow [DecidableEq ι] (h : Bounded n G G g) (k : ℕ) : Bounded (n ^ k) G G (g ^ k) := by
  induction k with
  | zero => exact one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem sum {σ : Type} {T : Finset σ} {d : ℕ} {g : σ → Matrix ι ι ℚ} (hd : #T ≤ d) (h : ∀ i ∈ T, Bounded n G G' (g i)) :
    Bounded (d * n + 1) G G' (∑ i ∈ T, g i) := by
  refine mono (n := #T * n + 1) ?_ (by gcongr)
  clear hd
  induction T using Finset.cons_induction with
  | empty => simpa using zero
  | cons i T _ ih =>
    rw [sum_cons, card_cons]
    exact ((h i (mem_cons_self ..)).add (ih fun j hj => h j (mem_cons_of_mem hj))).mono (by ring_nf; rfl)

end Bounded

variable [DecidableEq ι]

/-- An invertible rational matrix. Its rows are a basis. -/
abbrev Frame (ι : Type) [Fintype ι] [DecidableEq ι] := (Matrix ι ι ℚ)ˣ

/-- `f` takes `G` to within the distance `n` of `G'`. -/
structure Near (n : ℕ) (G G' : NormedLattice ι) (f : Frame ι) : Prop where
  forth : Bounded n G G' f.val
  back : Bounded n G' G f⁻¹.val

namespace Near
variable {f f' : Frame ι}

theorem symm (h : Near n G G' f) : Near n G' G f⁻¹ := ⟨h.back, h.forth⟩

theorem trans (h : Near n G G' f) (h' : Near n' G' G'' f') : Near (n * n') G G'' (f * f') :=
  ⟨h.forth.mul h'.forth, (h'.back.mul h.back).mono (mul_comm ..).le⟩

theorem mono (h : Near n G G' f) (le : n ≤ n') : Near n' G G' f := ⟨h.forth.mono le, h.back.mono le⟩

theorem conj (h : Near n G G' f) (hg : Bounded n' G' G' g) : Bounded (n * n' * n) G G (f.val * g * f⁻¹.val) :=
  (h.forth.mul hg).mul h.back

theorem comap (G : NormedLattice ι) (f : Frame ι) : Near 1 (G.comap f.val) G f :=
  ⟨⟨one_pos, by simp, by simp⟩, one_pos, by simp [-coe_units_inv], by simp [-coe_units_inv]⟩

end Near

end ShiftConjugacy.Arithmetic
