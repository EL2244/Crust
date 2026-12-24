import Foundations.Math.Sizes
import ManyRounds.Cipher.LookUniform
import ManyRounds.Trials
import ThreeXors.Background.Circuits.GaussianEliminationCircuit

/-! # Breaking a cipher with linear algebra

Suppose that under every key a sum of functions of small parts of the plaintext equals a function g of a small part of
the ciphertext, and g is not constant. Treat the values of these functions as unknowns. Each known pair is a linear
equation in them, and for random pairs the equations force g to be constant. -/

noncomputable section
namespace ManyRounds.Linearization
open Pke Finset Function Classical

variable {Key X A Part κ : Type} [Finite Key] [Nonempty Key] [Fintype X] [AddCommGroup X] [Bits X] [LinearBits X]
  [Fintype A] [Fintype Part] [AddCommGroup Part] [Fintype κ] {q B : ℕ}

/-- By Gaussian elimination, a small circuit tests whether the equations of q pairs imply all the equations `goal y`. -/
theorem exists_test (equation : X × X → κ → F2) (goal : X → κ → F2) (two : 2 ≤ B) (hq : q ≤ B) (hX : Fintype.card X ≤ B)
    (hκ : Fintype.card κ ≤ B) : ∃ test : (Fin q → X × X) → F2, HasCirc test (B ^ 14) ∧ ∀ z, test z = 1 ↔
      ∀ w : κ → F2, (∀ i, ∑ k, w k * equation (z i) k = 0) → ∀ y, ∑ k, w k * goal y k = 0 := by
  obtain ⟨M, small, solves⟩ := Keys.W.exists_solver (Fin q) κ
  -- The combination of the equations v that the solver proposes for b.
  let proposal (a : (Fin q → κ → F2) × (κ → Fin q → F2)) (b : κ → F2) (l : κ) : F2 := ∑ i, ∑ k, b k * a.2 k i * a.1 i l
  have check := HasCirc.prod_unary (univ : Finset (X × κ)) (fun p b => if goal p.1 p.2 = b then 1 else 0)
    (f := fun p a => proposal a (goal p.1) p.2) fun p _ => HasCirc.sum (β := F2) univ fun i _ =>
      HasCirc.sum (β := F2) univ fun k _ => IsProj.op (fun m v => goal p.1 k * m * v) (by fun_prop) (by fun_prop)
  have write := HasCirc.pi_const (δ := fun _ : Fin q => κ → F2) (f := fun (z : Fin q → X × X) i => equation (z i))
    fun i => (HasCirc.table equation).comp_proj (by fun_prop)
  refine ⟨_, ((small.share check).comp write).mono ?_, fun z => ?_⟩
  · have length : len X ≤ B := Nat.lt_two_pow_self.le.trans (card_eq_two_pow_len.symm.trans_le hX)
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, len_F2, len_prod, len_fun]
    monomial_bound two
  simp only [prod_boole, mem_univ, forall_const, ite_eq_left_iff, zero_ne_one, imp_false, not_not, Prod.forall]
  generalize hv : (fun i => equation (z i)) = v
  simp only [congrFun hv]
  constructor
  · intro implied w solution y
    calc ∑ l, w l * goal y l = ∑ i, (∑ k, goal y k * M v k i) * ∑ l, w l * v i l := by
          rw [sum_congr rfl fun l _ => congrArg (w l * ·) (implied y l)]
          simp only [proposal, ← sum_mul]
          simp only [mul_sum _ _ (w _), mul_sum _ fun l => w l * _]
          exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
      _ = 0 := by simp [solution]
  · intro implied y l
    have linear (b : κ → F2) : ∑ k, ((if k = l then 1 else 0) - ∑ i, M v k i * v i l) * b k = b l - proposal (v, M v) b l := by
      simp only [sub_mul, sum_sub_distrib, boole_mul, sum_ite_eq', mem_univ, ite_true, sum_mul]
      exact congrArg _ (sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring))
    refine sub_eq_zero.1 ((linear _).symm.trans (implied _ (fun i => (linear _).trans (sub_eq_zero.2 ?_)) y))
    simpa only [proposal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul] using
      congrFun (solves v (v i) (Submodule.subset_span ⟨i, rfl⟩)) l

omit [Bits X] [LinearBits X] in
/-- If g is not constant, then a random pair violates an equation f(plaintext) = g(part of the ciphertext) fairly often. -/
theorem pr_violated (part : X →+ Part) (f : X → F2) {g : Part → F2} {y₁ : X} (varies : g (part y₁) ≠ g 0) :
    (1 / Fintype.card Part : ℝ) ≤ (unif (X × X)).pr fun z => f z.1 ≠ g (part z.2) := by
  have often (y₀ : X) : (1 / Fintype.card Part : ℝ) ≤ (unif X).pr fun y => part y = part y₀ := by
    have most (v : Part) : (law part).pr (· = v) ≤ (unif X).pr fun y => part y = part y₀ := by
      by_cases h : ∃ y, part y = v
      · obtain ⟨y', rfl⟩ := h
        rw [← law_comp (law_add_right (y' - y₀)), pr_law]
        exact Law.pr_mono _ fun y h => by rw [map_add, map_sub] at h; rw [eq_sub_of_add_eq h, sub_sub_cancel]
      · exact Law.pr_mono (unif X) fun y hy => absurd ⟨y, hy⟩ h
    have := (law part).sum_pr.symm.trans_le (sum_le_sum fun v _ => most v)
    rwa [sum_const, card_univ, nsmul_eq_mul, mul_comm, ← div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at this
  rw [pr_unif_prod]
  refine Law.const_le_ex _ fun p => ?_
  obtain ⟨y₀, differs⟩ : ∃ y₀, f p ≠ g (part y₀) := by
    by_contra! same
    exact varies (by rw [← same, same 0, map_zero])
  exact (often y₀).trans (Law.pr_mono _ fun y h => by simpa only [h] using differs)

theorem not_secure {E : Key → X → X} (parts : A → X → Part) (part : X →+ Part)
    (relation : ∀ key, ∃ (f : A → Part → F2) (g : Part → F2),
      (∀ p, ∑ a, f a (parts a p) = g (part (E key p))) ∧ ∃ y, g (part y) ≠ g 0)
    (enough : ((Fintype.card A + 1) * Fintype.card Part + 1) * Fintype.card Part ≤ q)
    (birthday : 200 * q ^ 2 ≤ Fintype.card X) : ¬PairsLookUniform E q (Fintype.card X ^ 14) := by
  intro secure
  have unknowns : Fintype.card (Option A × Part) = (Fintype.card A + 1) * Fintype.card Part := by simp
  have few : Fintype.card (Option A × Part) + 1 ≤ q := unknowns ▸ (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans enough
  have square : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
  let equation (z : X × X) (k : Option A × Part) : F2 := if k.1.elim (part z.2) (parts · z.1) = k.2 then 1 else 0
  have value (w : Option A × Part → F2) (z : X × X) :
      ∑ k, w k * equation z k = w (none, part z.2) + ∑ a, w (some a, parts a z.1) := by
    simp [equation, Fintype.sum_prod_type, Fintype.sum_option]
  have holds (w : Option A × Part → F2) (z : X × X) :
      ∑ k, w k * equation z k = 0 ↔ ∑ a, w (some a, parts a z.1) = w (none, part z.2) := by
    rw [value, LinearBits.add_eq_zero, eq_comm]
  obtain ⟨test, small, spec⟩ := exists_test (q := q) (B := Fintype.card X) equation
    (fun y k => equation (0, y) k - equation (0, 0) k) (by omega) (by omega) le_rfl (by omega)
  simp only [holds, mul_sub, sum_sub_distrib, sub_eq_zero] at spec
  simp only [value, add_left_inj, map_zero] at spec
  have gap := secure.pseudorandom (Fin q) (by simp) (by simpa using birthday) test small
  -- For the cipher, the equations never force g to be constant.
  have real (ω : Key × (Fin q → X)) : ¬test (fun i => (ω.2 i, E ω.1 (ω.2 i))) = 1 := fun h => by
    obtain ⟨f, g, relation, y, varies⟩ := relation ω.1
    exact varies ((spec _).1 h (fun k => k.1.elim g f k.2) (fun i => relation _) y)
  -- For random pairs they usually do.
  have ideal : (unif (Fin q → X × X)).pr (fun z => ¬test z = 1) ≤ 1 / 2 := by
    refine (Law.pr_mono _ (E' := fun z => ∃ w : {w : Option A × Part → F2 // ∃ y, w (none, part y) ≠ w (none, 0)},
      ∀ i, ¬∑ a, w.1 (some a, parts a (z i).1) ≠ w.1 (none, part (z i).2)) fun z h => ?_).trans
      ((Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ (Fintype.card (Option A × Part) + 1)) ?_).trans ?_)
    · simp only [spec, not_forall] at h
      obtain ⟨w, solution, varies⟩ := h
      exact ⟨⟨w, varies⟩, fun i => not_not.2 (solution i)⟩
    · rintro ⟨w, y, varies⟩
      rw [pr_unif_forall fun z : X × X => ¬∑ a, w (some a, parts a z.1) ≠ w (none, part z.2), Law.pr_not, Fintype.card_fin]
      refine Trials.one_sub_pow_le (Law.pr_le_one _ _) (le_trans ?_ (mul_le_mul_of_nonneg_left
        (pr_violated part (fun p => ∑ a, w (some a, parts a p)) (g := fun v => w (none, v)) varies) (Nat.cast_nonneg q)))
      rw [mul_one_div, le_div_iff₀ (by exact_mod_cast Fintype.card_pos), unknowns]
      exact_mod_cast enough
    · rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos, one_mul, pow_succ]
      refine mul_le_mul_of_nonneg_right ?_ zero_le_two
      exact_mod_cast (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fun, ZMod.card])
  rw [Law.pr_not] at ideal
  rw [pr_law] at gap
  simp only [real] at gap
  rw [show (unif (Key × (Fin q → X))).pr (fun _ => False) = 0 by simp [Law.pr, Law.ex_const]] at gap
  linarith [(abs_le.1 gap).1]

end ManyRounds.Linearization
