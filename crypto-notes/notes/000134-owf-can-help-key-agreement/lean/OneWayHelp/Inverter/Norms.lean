import Shared.Probability.Concentration.Jensen
import Shared.Probability.Uniform

/-! # Bounds on the `Lᵠ` norm of a nonnegative random variable -/

noncomputable section
namespace OneWayHelp

variable {Ω X : Type} {μ : Law Ω} {q c d : ℝ} {f g : Ω → ℝ}

/-- `f` is nonnegative, and its norm in `Lᵠ(μ)` is at most `c`. -/
structure NormLE (μ : Law Ω) (q : ℝ) (f : Ω → ℝ) (c : ℝ) : Prop where
  one_le : 1 ≤ q
  nonneg : ∀ ω, 0 ≤ f ω
  bound_nonneg : 0 ≤ c
  le : (μ.ex fun ω => f ω ^ q) ≤ c ^ q

namespace NormLE

theorem pos (h : NormLE μ q f c) : 0 < q := one_pos.trans_le h.one_le

theorem const (hq : 1 ≤ q) (hc : 0 ≤ c) : NormLE μ q (fun _ => c) c := ⟨hq, fun _ => hc, hc, (μ.ex_const _).le⟩

theorem two (hf : ∀ ω, 0 ≤ f ω) (hc : 0 ≤ c) (h : (μ.ex fun ω => f ω ^ 2) ≤ c ^ 2) : NormLE μ 2 f c :=
  ⟨one_le_two, hf, hc, by simpa only [Real.rpow_two] using h⟩

theorem trans (h : NormLE μ q f c) (le : c ≤ d) : NormLE μ q f d :=
  ⟨h.one_le, h.nonneg, h.bound_nonneg.trans le, h.le.trans (Real.rpow_le_rpow h.bound_nonneg le h.pos.le)⟩

theorem of_le (h : NormLE μ q f c) (nonneg : ∀ ω, 0 ≤ g ω) (le : ∀ ω, g ω ≤ f ω) : NormLE μ q g c :=
  ⟨h.one_le, nonneg, h.bound_nonneg, (μ.ex_mono fun ω => Real.rpow_le_rpow (nonneg ω) (le ω) h.pos.le).trans h.le⟩

theorem ex_nonneg (h : NormLE μ q f c) : 0 ≤ μ.ex fun ω => f ω ^ q :=
  μ.ex_nonneg _ fun ω => Real.rpow_nonneg (h.nonneg ω) q

theorem root_le (h : NormLE μ q f c) : (μ.ex fun ω => f ω ^ q) ^ (1 / q) ≤ c := by
  rw [one_div]
  exact (Real.rpow_inv_le_iff_of_pos h.ex_nonneg h.bound_nonneg h.pos).2 h.le

/-- Minkowski's inequality. -/
theorem add (hf : NormLE μ q f c) (hg : NormLE μ q g d) : NormLE μ q (fun ω => f ω + g ω) (c + d) := by
  have nonneg (ω) := add_nonneg (hf.nonneg ω) (hg.nonneg ω)
  have bound := add_nonneg hf.bound_nonneg hg.bound_nonneg
  have h := μ.minkowski f g hf.one_le
  simp only [fun ω => abs_of_nonneg (nonneg ω), fun ω => abs_of_nonneg (hf.nonneg ω),
    fun ω => abs_of_nonneg (hg.nonneg ω)] at h
  replace h := h.trans (add_le_add hf.root_le hg.root_le)
  rw [one_div] at h
  exact ⟨hf.one_le, nonneg, bound,
    (Real.rpow_inv_le_iff_of_pos (μ.ex_nonneg _ fun ω => Real.rpow_nonneg (nonneg ω) q) bound hf.pos).1 h⟩

theorem const_mul (h : NormLE μ q f c) (hd : 0 ≤ d) : NormLE μ q (fun ω => d * f ω) (d * c) := by
  refine ⟨h.one_le, fun ω => mul_nonneg hd (h.nonneg ω), mul_nonneg hd h.bound_nonneg, ?_⟩
  simp only [fun ω => Real.mul_rpow (z := q) hd (h.nonneg ω), Real.mul_rpow hd h.bound_nonneg, Law.ex_const_mul]
  exact mul_le_mul_of_nonneg_left h.le (Real.rpow_nonneg hd q)

theorem sum (hq : 1 ≤ q) {S : Finset X} {f : X → Ω → ℝ} {c : X → ℝ} (h : ∀ x ∈ S, NormLE μ q (f x) (c x)) :
    NormLE μ q (fun ω => ∑ x ∈ S, f x ω) (∑ x ∈ S, c x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const hq le_rfl
  | insert x S hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self ..)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

/-- The norm of an average is at most the average of the norms. -/
theorem ex (ν : Law X) {f : X → Ω → ℝ} {c : X → ℝ} (h : ∀ x, NormLE μ q (f x) (c x)) :
    NormLE μ q (fun ω => ν.ex fun x => f x ω) (ν.ex c) := by
  simp only [ν.ex_eq_sum_support]
  exact sum (h ν.nonempty.some).one_le fun x _ => (h x).const_mul (ν.mass_nonneg x)

/-- The norm over two variables is the norm of the norms. -/
theorem prod {ν : Law X} {f : X × Ω → ℝ} {g : X → ℝ} (inner : ∀ x, NormLE μ q (fun ω => f (x, ω)) (g x))
    (outer : NormLE ν q g c) : NormLE (ν.prod μ) q f c :=
  ⟨outer.one_le, fun p => (inner p.1).nonneg p.2, outer.bound_nonneg, (ν.ex_mono fun x => (inner x).le).trans outer.le⟩

protected theorem sq (h : NormLE μ q f c) (hq : 2 ≤ q) : NormLE μ (q / 2) (fun ω => f ω ^ 2) (c ^ 2) :=
  ⟨by linarith, fun _ => sq_nonneg _, sq_nonneg _, by
    simpa only [Real.rpow_div_two_eq_sqrt q (sq_nonneg _), Real.sqrt_sq (h.nonneg _), Real.sqrt_sq h.bound_nonneg]
      using h.le⟩

theorem sqrt (h : NormLE μ (q / 2) f c) : NormLE μ q (fun ω => √(f ω)) √c :=
  ⟨by linarith [h.one_le], fun _ => Real.sqrt_nonneg _, Real.sqrt_nonneg _, by
    simpa only [Real.rpow_div_two_eq_sqrt q (h.nonneg _), Real.rpow_div_two_eq_sqrt q h.bound_nonneg] using h.le⟩

theorem ex_le (h : NormLE μ q f c) : μ.ex f ≤ c :=
  (Real.rpow_le_rpow_iff (μ.ex_nonneg _ h.nonneg) h.bound_nonneg h.pos).1
    ((μ.jensen_rpow (fun ω _ => h.nonneg ω) h.one_le).trans h.le)

/-- The maximum of `N` functions costs a factor `N^(1/q)`. -/
protected theorem iSup [Fintype X] [Nonempty X] {f : X → Ω → ℝ} (h : ∀ x, NormLE μ q (f x) c) :
    NormLE μ q (fun ω => ⨆ x, f x ω) ((Fintype.card X : ℝ) ^ q⁻¹ * c) := by
  have h₀ := h (Classical.arbitrary X)
  have root : (0 : ℝ) ≤ (Fintype.card X : ℝ) ^ q⁻¹ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨h₀.one_le, fun ω => Real.iSup_nonneg fun x => (h x).nonneg ω, mul_nonneg root h₀.bound_nonneg, ?_⟩
  calc _ ≤ μ.ex fun ω => ∑ x, f x ω ^ q := μ.ex_mono fun ω => by
        obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := fun x => f x ω)
        rw [← hx]
        exact Finset.single_le_sum (f := fun x => f x ω ^ q) (fun x _ => Real.rpow_nonneg ((h x).nonneg ω) q)
          (Finset.mem_univ x)
    _ ≤ ∑ _x : X, c ^ q := (μ.ex_sum _ _).trans_le (Finset.sum_le_sum fun x _ => (h x).le)
    _ = _ := by
      rw [Real.mul_rpow root h₀.bound_nonneg, Real.rpow_inv_rpow (Nat.cast_nonneg _) h₀.pos.ne']
      simp

end NormLE

theorem le_card_mul_ex [Fintype X] [Nonempty X] {f : X → ℝ} (h : ∀ x, 0 ≤ f x) (x : X) :
    f x ≤ Fintype.card X * (unif X).ex f :=
  (Finset.single_le_sum (fun x _ => h x) (Finset.mem_univ x)).trans_eq (sum_eq_card_mul_ex_unif f)

/-- The bound for the exponent `2 + δ` that holds if `f` behaves as though it were at most `K c`. -/
theorem NormLE.two_add {δ K : ℝ} (hδ : 0 ≤ δ) (hK : 1 ≤ K) (hf : ∀ ω, 0 ≤ f ω) (hc : 0 ≤ c)
    (h : (μ.ex fun ω => f ω ^ δ * f ω ^ 2) ≤ (K * c) ^ δ * c ^ 2) : NormLE μ (2 + δ) f (K ^ δ * c) := by
  have one : 1 ≤ K ^ δ := Real.one_le_rpow hK hδ
  have split {x : ℝ} (hx : 0 ≤ x) : x ^ (2 + δ) = x ^ δ * x ^ 2 := by
    rw [Real.rpow_add' hx (by positivity), Real.rpow_two, mul_comm]
  refine ⟨by linarith, hf, mul_nonneg (by linarith) hc, ?_⟩
  simp only [split (hf _)]
  rw [Real.mul_rpow (by linarith) hc, mul_assoc, ← split hc] at h
  rw [Real.mul_rpow (by linarith) hc]
  exact h.trans (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le one (by linarith)) (Real.rpow_nonneg hc _))

/-- On `N` points, raising the exponent from `2` to `2 + δ` costs at most a factor `N^δ`. -/
theorem NormLE.raise [Fintype X] [Nonempty X] {f : X → ℝ} (h : NormLE (unif X) 2 f c) {δ : ℝ} (hδ : 0 ≤ δ) :
    NormLE (unif X) (2 + δ) f ((Fintype.card X : ℝ) ^ δ * c) := by
  have le (x) : f x ≤ Fintype.card X * c :=
    (le_card_mul_ex h.nonneg x).trans (mul_le_mul_of_nonneg_left h.ex_le (Nat.cast_nonneg _))
  refine .two_add hδ (by exact_mod_cast Fintype.card_pos) h.nonneg h.bound_nonneg ?_
  refine (Law.ex_mono _ fun x =>
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (h.nonneg x) (le x) hδ) (sq_nonneg (f x))).trans ?_
  rw [Law.ex_const_mul]
  exact mul_le_mul_of_nonneg_left (h.sq le_rfl).ex_le
    (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) h.bound_nonneg) δ)

end OneWayHelp
