import EKEM.FourCodes.Flag.Line

/-! # A subcode says little about a self-orthogonal code (Lemma 12.2)

Each missing dimension divides the variance of a conditional expectation by almost 37. We derive this from the bound on
two consecutive steps by induction from the bottom of the chain, which saves summing a geometric series. -/

noncomputable section
namespace EKEM.Flag
open Module Submodule QuadraticSpace

variable {V : Type} [AddCommGroup V] [Module F V] [QuadraticSpace F V] [Finite V] {a d : ℕ}

theorem decay_pos : 0 < decay := by norm_num [decay]

theorem decay_pow_le_one : decay ^ d ≤ 1 := pow_le_one₀ decay_pos.le (by norm_num [decay])

theorem variance_up_le (room : 2 * a + 20 ≤ finrank F V) (f : Submodule F V → ℝ) :
    (grow a ⊥).variance (up f) ≤ decay * (grow (a + 1) ⊥).variance f := by
  induction a generalizing f with
  | zero => exact le_trans (by simp [Law.variance, grow]) (mul_nonneg decay_pos.le (Law.variance_nonneg ..))
  | succ a ih =>
    have below := ih (by omega) (up f)
    have steps := (grow a ⊥).ex_mono_support fun X hX =>
      have ⟨_, le, dim⟩ := of_mem_grow bot_le (by rw [finrank_bot]; omega) hX
      two_steps le (by rw [dim, finrank_bot]; omega) f
    simp only [Law.variance_eq, ex_grow_succ, Law.ex_sub, Law.ex_const_mul] at below steps ⊢
    linarith

/-- **Lemma 12.2.** -/
theorem variance_grow_le (room : 2 * (a + d) + 20 ≤ finrank F V) (f : Submodule F V → ℝ) :
    ((grow a ⊥).variance fun X => (grow d X).ex f) ≤ decay ^ d * (grow (a + d) ⊥).variance f := by
  induction d generalizing f with
  | zero => simp [grow]
  | succ d ih =>
    rw [pow_succ, mul_assoc]
    exact (ih (by omega) (up f)).trans
      (mul_le_mul_of_nonneg_left (variance_up_le (by omega) f) (pow_pos decay_pos d).le)

variable (V) in
/-- Two codes of the chain, of dimensions `a` and `a + d`. -/
def randomFlag (a d : ℕ) : Law (Submodule F V × Submodule F V) := (grow a ⊥).bind fun X => (grow d X).map (X, ·)

/-- Any invariant pair of nested self-orthogonal codes is such a flag, when it has the right dimensions. -/
theorem close_randomFlag {π : Law (Submodule F V × Submodule F V)} (room : 2 * (a + d) + 20 ≤ finrank F V)
    (invariant : Invariant (Isometries V) π) (nested : ∀ p ∈ π.support, p.1 ≤ p.2 ∧ p.2 ≤ p.2.ortho) :
    Close (π.pr fun p => ¬ (finrank F p.1 = a ∧ finrank F p.2 = a + d)) π (randomFlag V a d) := by
  refine invariant.close (fun g φ => ?_) fun p hp ⟨small, large⟩ q hq => ?_
  · refine (Law.ex_congr _ fun X => ex_grow_smul g d X fun Y => φ (g • X, Y)).trans ?_
    rw [ex_grow_smul g a ⊥ fun X => (grow d X).ex fun Y => φ (X, Y), g.smul_bot]
    rfl
  · obtain ⟨X, hX, hq⟩ := Law.mem_support_bind.1 hq
    obtain ⟨Y, hY, rfl⟩ := Law.mem_support_map.1 hq
    obtain ⟨-, hX, dimX⟩ := of_mem_grow bot_le (by rw [finrank_bot]; omega) hX
    rw [finrank_bot] at dimX
    obtain ⟨le, isotropic, dimY⟩ := of_mem_grow hX (by omega) hY
    obtain ⟨inner, outer⟩ := nested p hp
    obtain ⟨g, rfl⟩ := exists_smul_eq (inner.trans (outer.trans (ortho_anti inner))) hX (by omega)
    obtain ⟨h, fixed, eq⟩ := exists_smul_eq_of_le (g.smul_le_ortho.2 outer) isotropic (g.smul_le_smul.2 inner) le
      (by rw [g.finrank_smul]; omega)
    refine ⟨h * g, (mul_smul ..).trans
      (Prod.ext (eq_of_le_of_finrank_eq (fun z hz => ?_) (h.finrank_smul _).symm).symm eq)⟩
    exact fixed z hz ▸ (h.apply_mem_smul z).2 hz

/-- The form in which we use the lemma. The left side is largest when `h` is the conditional expectation of `f`. -/
theorem ex_randomFlag_le (room : 2 * (a + d) + 20 ≤ finrank F V) (h : Submodule F V → ℝ) {f : Submodule F V → ℝ}
    (hf : ∀ Y, f Y ∈ Set.Icc 0 1) :
    ((randomFlag V a d).ex fun p => 2 * h p.1 * f p.2 - h p.1 ^ 2) ≤
      ((randomFlag V a d).ex fun p => f p.2) ^ 2 + decay ^ d * (randomFlag V a d).ex fun p => f p.2 := by
  have variance : (grow (a + d) ⊥).variance f ≤ (grow (a + d) ⊥).ex f := by
    rw [Law.variance_eq]
    exact (sub_le_self _ (sq_nonneg _)).trans (Law.ex_mono _ fun Y => by nlinarith [(hf Y).1, (hf Y).2])
  have main := (variance_grow_le room f).trans (mul_le_mul_of_nonneg_left variance (pow_pos decay_pos d).le)
  have best := (grow a ⊥).ex_mono fun X => show 2 * h X * (grow d X).ex f - h X ^ 2 ≤ (grow d X).ex f ^ 2 by
    nlinarith only [sq_nonneg (h X - (grow d X).ex f)]
  rw [Law.variance_eq, ex_grow_add] at main
  simp only [randomFlag, Law.ex_bind, Law.ex_map, Law.ex_sub (grow d _), Law.ex_const_mul (grow d _), Law.ex_const]
  linarith

end EKEM.Flag
