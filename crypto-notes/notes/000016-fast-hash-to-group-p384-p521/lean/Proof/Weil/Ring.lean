import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-! # The ring `K[x, y, w] / (y^2 - g, w^2 - h)` with its filtration by degree in `x` -/
namespace HashToGroup.Proof.Weil
open Polynomial
variable {K : Type*} [Field K]

attribute [local simp] QuadraticAlgebra.re_one QuadraticAlgebra.im_one

abbrev R1 (g : K[X]) := QuadraticAlgebra K[X] g 0
abbrev R2 (g h : K[X]) := QuadraticAlgebra (R1 g) (algebraMap K[X] (R1 g) h) 0

variable (g h : K[X])

noncomputable def rx : R2 g h := algebraMap K[X] (R2 g h) X
noncomputable def ry : R2 g h := ⟨⟨0, 1⟩, 0⟩
noncomputable def rw : R2 g h := ⟨0, 1⟩

/-- Elements whose four coordinates have degree at most `n`. -/
noncomputable def Lsp (n : ℕ) : Submodule K (R2 g h) where
  carrier := {f | f.re.re.natDegree ≤ n ∧ f.re.im.natDegree ≤ n ∧ f.im.re.natDegree ≤ n ∧ f.im.im.natDegree ≤ n}
  add_mem' := by
    rintro u v ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    exact ⟨natDegree_add_le_of_degree_le a1 b1, natDegree_add_le_of_degree_le a2 b2,
      natDegree_add_le_of_degree_le a3 b3, natDegree_add_le_of_degree_le a4 b4⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c u ⟨a1, a2, a3, a4⟩
    exact ⟨(natDegree_smul_le _ _).trans a1, (natDegree_smul_le _ _).trans a2,
      (natDegree_smul_le _ _).trans a3, (natDegree_smul_le _ _).trans a4⟩

/-- Points of the affine curve. -/
def OnY (Z : K × K × K) : Prop := Z.2.1 ^ 2 = g.eval Z.1 ∧ Z.2.2 ^ 2 = h.eval Z.1

/-- Neither `g`, `h` nor `g h` is a square in `K(x)`, for visible reasons. -/
structure Good : Prop where
  two : (2 : K) ≠ 0
  odd_g : Odd g.natDegree
  odd_h : Odd h.natDegree
  root : ∃ e, g.eval e = 0 ∧ g.derivative.eval e ≠ 0 ∧ h.eval e ≠ 0

variable {g h}

theorem mul_rr (u v : R2 g h) : (u * v).re.re =
    u.re.re * v.re.re + g * (u.re.im * v.re.im) + h * (u.im.re * v.im.re) + h * (g * (u.im.im * v.im.im)) := by
  simp; ring
theorem mul_ri (u v : R2 g h) : (u * v).re.im =
    u.re.re * v.re.im + u.re.im * v.re.re + h * (u.im.re * v.im.im) + h * (u.im.im * v.im.re) := by
  simp; ring
theorem mul_ir (u v : R2 g h) : (u * v).im.re =
    u.re.re * v.im.re + g * (u.re.im * v.im.im) + u.im.re * v.re.re + g * (u.im.im * v.re.im) := by
  simp; ring
theorem mul_ii (u v : R2 g h) : (u * v).im.im =
    u.re.re * v.im.im + u.re.im * v.im.re + u.im.re * v.re.im + u.im.im * v.re.re := by
  simp; ring

theorem algebraMap_eq (q : K[X]) : algebraMap K[X] (R2 g h) q = ⟨⟨q, 0⟩, 0⟩ := by
  rw [Algebra.algebraMap_eq_smul_one]
  ext1
  · ext1 <;> simp
  · simp

theorem algebraMap_mul (q : K[X]) (u : R2 g h) : algebraMap K[X] (R2 g h) q * u =
    ⟨⟨q * u.re.re, q * u.re.im⟩, ⟨q * u.im.re, q * u.im.im⟩⟩ := by
  rw [← Algebra.smul_def]
  ext1 <;> ext1 <;> simp

/-- Evaluation at a point. -/
noncomputable def ev {Z : K × K × K} (hZ : OnY g h Z) : R2 g h →ₐ[K] K where
  toFun f := f.re.re.eval Z.1 + f.re.im.eval Z.1 * Z.2.1 + (f.im.re.eval Z.1 + f.im.im.eval Z.1 * Z.2.1) * Z.2.2
  map_one' := by simp
  map_mul' u v := by
    obtain ⟨h1, h2⟩ := hZ
    simp only [mul_rr, mul_ri, mul_ir, mul_ii, eval_add, eval_mul, ← h1, ← h2]
    ring
  map_zero' := by simp
  map_add' u v := by simp; ring
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one (A := R2 g h) c]
    simp

theorem ev_rx {Z} (hZ : OnY g h Z) : ev hZ (rx g h) = Z.1 := by
  simp [ev, rx, algebraMap_eq]
theorem ev_ry {Z} (hZ : OnY g h Z) : ev hZ (ry g h) = Z.2.1 := by
  simp [ev, ry]
theorem ev_rw {Z} (hZ : OnY g h Z) : ev hZ (rw g h) = Z.2.2 := by
  simp [ev, rw]

theorem quad_domain {R : Type*} [CommRing R] [IsDomain R] {a : R}
    (ha : ∀ u v : R, u ^ 2 = a * v ^ 2 → u = 0 ∧ v = 0) : IsDomain (QuadraticAlgebra R a 0) := by
  haveI : NoZeroDivisors (QuadraticAlgebra R a 0) := ⟨by
    intro z w hzw
    have h1 := congrArg QuadraticAlgebra.re hzw
    have h2 := congrArg QuadraticAlgebra.im hzw
    simp at h1 h2
    have : (z.re ^ 2 - a * z.im ^ 2) * (w.re ^ 2 - a * w.im ^ 2) = 0 := by
      linear_combination (z.re * w.re + a * z.im * w.im) * h1 - a * (z.re * w.im + z.im * w.re) * h2
    rcases mul_eq_zero.1 this with e | e
    · left; obtain ⟨e1, e2⟩ := ha _ _ (sub_eq_zero.1 e); ext <;> simp [e1, e2]
    · right; obtain ⟨e1, e2⟩ := ha _ _ (sub_eq_zero.1 e); ext <;> simp [e1, e2]⟩
  haveI : Nontrivial (QuadraticAlgebra R a 0) :=
    ⟨⟨0, 1, fun e => by simpa using congrArg QuadraticAlgebra.re e⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem odd_aniso {q : K[X]} (hq : Odd q.natDegree) (u v : K[X]) (e : u ^ 2 = q * v ^ 2) : u = 0 ∧ v = 0 := by
  have q0 : q ≠ 0 := by rintro rfl; simp at hq
  by_cases hv : v = 0
  · subst hv; simpa using e
  · exfalso
    have := congrArg natDegree e
    rw [natDegree_pow, natDegree_mul q0 (pow_ne_zero 2 hv), natDegree_pow] at this
    obtain ⟨k, hk⟩ := hq
    omega

theorem Good.cross (G : Good g h) (s n : K[X]) (e : g * s ^ 2 = h * n ^ 2) : n = 0 := by
  by_contra hn
  obtain ⟨x, hx1, hx2, hx3⟩ := G.root
  have h0 : h ≠ 0 := by rintro rfl; simp at hx3
  have g0 : g ≠ 0 := by rintro rfl; simp at hx2
  have r0 : h * n ^ 2 ≠ 0 := mul_ne_zero h0 (pow_ne_zero 2 hn)
  have s0 : s ≠ 0 := by rintro rfl; apply r0; rw [← e]; simp
  have m := congrArg (rootMultiplicity x) e
  rw [sq, sq, rootMultiplicity_mul (by simp [g0, s0]), rootMultiplicity_mul (by simp [s0]),
    rootMultiplicity_mul (by simp [h0, hn]), rootMultiplicity_mul (by simp [hn])] at m
  have a1 : rootMultiplicity x h = 0 := rootMultiplicity_eq_zero hx3
  have a2 : 0 < rootMultiplicity x g := (rootMultiplicity_pos g0).2 hx1
  have a3 : ¬ 1 < rootMultiplicity x g := fun hh => hx2 ((one_lt_rootMultiplicity_iff_isRoot g0).1 hh).2
  omega

theorem Good.isDomain (G : Good g h) : IsDomain (R2 g h) := by
  haveI : IsDomain (R1 g) := quad_domain (odd_aniso G.odd_g)
  apply quad_domain
  intro u v e
  have e1 := congrArg QuadraticAlgebra.re e
  have e2 := congrArg QuadraticAlgebra.im e
  simp [sq] at e1 e2
  have two : (2 : K[X]) ≠ 0 := by
    have : (C (2 : K) : K[X]) ≠ 0 := C_ne_zero.2 G.two
    simpa [map_ofNat] using this
  have hn : v.re ^ 2 - g * v.im ^ 2 = 0 := by
    have k1 : (u.re * v.re - g * u.im * v.im) ^ 2 + g * (u.im * v.re - u.re * v.im) ^ 2
        = h * (v.re ^ 2 - g * v.im ^ 2) ^ 2 := by
      linear_combination (v.re ^ 2 + g * v.im ^ 2) * e1 - 2 * g * v.re * v.im * e2
    have k2 : 2 * ((u.re * v.re - g * u.im * v.im) * (u.im * v.re - u.re * v.im)) = 0 := by
      linear_combination (v.re ^ 2 + g * v.im ^ 2) * e2 - 2 * v.re * v.im * e1
    rcases mul_eq_zero.1 ((mul_eq_zero.1 k2).resolve_left two) with k | k
    · rw [k] at k1; exact G.cross _ _ (by simpa using k1)
    · rw [k] at k1; exact (odd_aniso G.odd_h _ _ (by simpa using k1)).2
  obtain ⟨v1, v2⟩ := odd_aniso G.odd_g _ _ (sub_eq_zero.1 hn)
  have hv : v = 0 := by ext1 <;> simp [v1, v2]
  subst hv
  simpa using e

theorem Lsp_mono {m n : ℕ} (hmn : m ≤ n) : Lsp g h m ≤ Lsp g h n := by
  rintro u ⟨a1, a2, a3, a4⟩
  exact ⟨a1.trans hmn, a2.trans hmn, a3.trans hmn, a4.trans hmn⟩
theorem exists_Lsp (f : R2 g h) : ∃ n, f ∈ Lsp g h n :=
  ⟨f.re.re.natDegree + f.re.im.natDegree + f.im.re.natDegree + f.im.im.natDegree,
    by omega, by omega, by omega, by omega⟩
theorem mul_mem_Lsp {m n : ℕ} {u v : R2 g h} (hu : u ∈ Lsp g h m) (hv : v ∈ Lsp g h n) :
    u * v ∈ Lsp g h (m + n + (g.natDegree + h.natDegree)) := by
  obtain ⟨a1, a2, a3, a4⟩ := hu
  obtain ⟨b1, b2, b3, b4⟩ := hv
  have p0 : ∀ {a b : K[X]}, a.natDegree ≤ m → b.natDegree ≤ n →
      (a * b).natDegree ≤ m + n + (g.natDegree + h.natDegree) := fun ha hb =>
    natDegree_mul_le.trans (by omega)
  have pg : ∀ {a b : K[X]}, a.natDegree ≤ m → b.natDegree ≤ n →
      (g * (a * b)).natDegree ≤ m + n + (g.natDegree + h.natDegree) := fun {a b} ha hb => by
    have := natDegree_mul_le (p := a) (q := b)
    have := natDegree_mul_le (p := g) (q := a * b)
    omega
  have ph : ∀ {a b : K[X]}, a.natDegree ≤ m → b.natDegree ≤ n →
      (h * (a * b)).natDegree ≤ m + n + (g.natDegree + h.natDegree) := fun {a b} ha hb => by
    have := natDegree_mul_le (p := a) (q := b)
    have := natDegree_mul_le (p := h) (q := a * b)
    omega
  have phg : ∀ {a b : K[X]}, a.natDegree ≤ m → b.natDegree ≤ n →
      (h * (g * (a * b))).natDegree ≤ m + n + (g.natDegree + h.natDegree) := fun {a b} ha hb => by
    have := natDegree_mul_le (p := a) (q := b)
    have := natDegree_mul_le (p := g) (q := a * b)
    have := natDegree_mul_le (p := h) (q := g * (a * b))
    omega
  have s4 : ∀ {a b c d : K[X]} {k : ℕ}, a.natDegree ≤ k → b.natDegree ≤ k → c.natDegree ≤ k → d.natDegree ≤ k →
      (a + b + c + d).natDegree ≤ k := fun ha hb hc hd =>
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ha hb) hc) hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_rr]; exact s4 (p0 a1 b1) (pg a2 b2) (ph a3 b3) (phg a4 b4)
  · rw [mul_ri]; exact s4 (p0 a1 b2) (p0 a2 b1) (ph a3 b4) (ph a4 b3)
  · rw [mul_ir]; exact s4 (p0 a1 b3) (pg a2 b4) (p0 a3 b1) (pg a4 b2)
  · rw [mul_ii]; exact s4 (p0 a1 b4) (p0 a2 b3) (p0 a3 b2) (p0 a4 b1)
theorem rx_pow_mul_mem_Lsp {n : ℕ} (i : ℕ) {u : R2 g h} (hu : u ∈ Lsp g h n) : rx g h ^ i * u ∈ Lsp g h (i + n) := by
  obtain ⟨a1, a2, a3, a4⟩ := hu
  have k : ∀ {a : K[X]}, a.natDegree ≤ n → (X ^ i * a).natDegree ≤ i + n := fun ha =>
    natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
  rw [rx, ← map_pow, algebraMap_mul]
  exact ⟨k a1, k a2, k a3, k a4⟩

theorem mem_degreeLT_succ {n : ℕ} {a : K[X]} : a ∈ degreeLT K (n + 1) ↔ a.natDegree ≤ n := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, natDegree_le_iff_degree_le]

/-- The four coordinates. -/
noncomputable def LspEquiv (n : ℕ) : Lsp g h n ≃ₗ[K]
    (degreeLT K (n + 1) × degreeLT K (n + 1)) × (degreeLT K (n + 1) × degreeLT K (n + 1)) where
  toFun f := ((⟨f.1.re.re, mem_degreeLT_succ.2 f.2.1⟩, ⟨f.1.re.im, mem_degreeLT_succ.2 f.2.2.1⟩),
    (⟨f.1.im.re, mem_degreeLT_succ.2 f.2.2.2.1⟩, ⟨f.1.im.im, mem_degreeLT_succ.2 f.2.2.2.2⟩))
  invFun q := ⟨⟨⟨q.1.1, q.1.2⟩, ⟨q.2.1, q.2.2⟩⟩, mem_degreeLT_succ.1 q.1.1.2, mem_degreeLT_succ.1 q.1.2.2,
    mem_degreeLT_succ.1 q.2.1.2, mem_degreeLT_succ.1 q.2.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : FiniteDimensional K (Lsp g h n) := by
  haveI : FiniteDimensional K (degreeLT K (n + 1)) := (degreeLTEquiv K (n + 1)).symm.finiteDimensional
  exact (LspEquiv (g := g) (h := h) n).symm.finiteDimensional
theorem finrank_Lsp (n : ℕ) : Module.finrank K (Lsp g h n) = 4 * (n + 1) := by
  haveI : FiniteDimensional K (degreeLT K (n + 1)) := (degreeLTEquiv K (n + 1)).symm.finiteDimensional
  have e : Module.finrank K (degreeLT K (n + 1)) = n + 1 := by
    rw [(degreeLTEquiv K (n + 1)).finrank_eq]; simp
  rw [(LspEquiv (g := g) (h := h) n).finrank_eq, Module.finrank_prod, Module.finrank_prod, e]
  ring

theorem coeffs_eq_zero {m : ℕ} (c : Fin m → K) (hc : ∑ i, c i • (X : K[X]) ^ (i : ℕ) = 0) (i : Fin m) : c i = 0 := by
  have := congrArg (fun q => coeff q i) hc
  simp only [finset_sum_coeff, coeff_smul, coeff_X_pow, coeff_zero, smul_eq_mul] at this
  rw [Finset.sum_eq_single i] at this
  · simpa using this
  · intro j _ hj
    rw [if_neg (fun e => hj (Fin.ext e.symm)), mul_zero]
  · simp

/-- The monomials `x^i, x^i y, x^i w, x^i y w` are independent. -/
theorem monomials_indep {m : ℕ} (c : Fin m → Fin 4 → K)
    (hc : ∑ i, ∑ t, c i t • (rx g h ^ (i : ℕ) * ![1, ry g h, rw g h, ry g h * rw g h] t) = 0) : c = 0 := by
  have key : ∀ i : Fin m, ∑ t, c i t • (rx g h ^ (i : ℕ) * ![1, ry g h, rw g h, ry g h * rw g h] t) =
      (⟨⟨c i 0 • X ^ (i : ℕ), c i 1 • X ^ (i : ℕ)⟩, ⟨c i 2 • X ^ (i : ℕ), c i 3 • X ^ (i : ℕ)⟩⟩ : R2 g h) := by
    intro i
    simp only [rx, ← map_pow, algebraMap_mul, Fin.sum_univ_four]
    ext1 <;> ext1 <;> simp [ry, rw]
  simp only [key] at hc
  let f (k : R2 g h → K[X]) (h0 : k 0 = 0) (ha : ∀ u v, k (u + v) = k u + k v) : R2 g h →+ K[X] := ⟨⟨k, h0⟩, ha⟩
  have h1 := congrArg (f (fun u => u.re.re) rfl (fun _ _ => rfl)) hc
  have h2 := congrArg (f (fun u => u.re.im) rfl (fun _ _ => rfl)) hc
  have h3 := congrArg (f (fun u => u.im.re) rfl (fun _ _ => rfl)) hc
  have h4 := congrArg (f (fun u => u.im.im) rfl (fun _ _ => rfl)) hc
  rw [map_sum, map_zero] at h1 h2 h3 h4
  funext i t
  fin_cases t
  · exact coeffs_eq_zero (fun i => c i 0) h1 i
  · exact coeffs_eq_zero (fun i => c i 1) h2 i
  · exact coeffs_eq_zero (fun i => c i 2) h3 i
  · exact coeffs_eq_zero (fun i => c i 3) h4 i

end HashToGroup.Proof.Weil
