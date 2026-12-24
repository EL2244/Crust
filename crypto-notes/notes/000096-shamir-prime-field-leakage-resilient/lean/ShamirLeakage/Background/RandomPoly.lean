import Shared.Algebra.Polynomial.Lagrange
import ShamirLeakage.Background.Counting
import ShamirLeakage.Background.Mean

/-!
# A uniform polynomial of degree less than `k`

Two facts are used everywhere: its law does not change when such a polynomial is added to it, and any `k` of its values
are independent and uniform (Lemma 9.1(a)).
-/

noncomputable section

namespace ShamirLeakage

open Finset Polynomial

variable {F : Type} [Field F] {k : ℕ}

/-- The paper's `Z_T`, the monic polynomial whose roots are the points of `T`. -/
def vanishing (T : Finset F) : F[X] := Lagrange.nodal T id

theorem vanishing_ne_zero (T : Finset F) : vanishing T ≠ 0 := Lagrange.nodal_ne_zero

@[simp] theorem natDegree_vanishing (T : Finset F) : (vanishing T).natDegree = #T := Lagrange.natDegree_nodal

@[simp] theorem eval_vanishing_eq_zero {T : Finset F} {z : F} : (vanishing T).eval z = 0 ↔ z ∈ T := by
  simp [vanishing, Lagrange.eval_nodal, prod_eq_zero_iff, sub_eq_zero]

theorem natDegree_le_of_mem_degreeLT {f : F[X]} (h : f ∈ degreeLT F k) : f.natDegree ≤ k :=
  mem_degreeLT_succ.1 (degreeLT_mono k.le_succ h)

theorem mul_mem_degreeLT {q g : F[X]} {s : ℕ} (hg : g ∈ degreeLT F s) (h : q.natDegree + s ≤ k) :
    q * g ∈ degreeLT F k := by
  obtain rfl | ne := eq_or_ne g 0
  · simp
  have := natDegree_lt_of_mem_degreeLT hg ne
  exact mem_degreeLT_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))

variable [Fintype F]

/-- A uniform polynomial of degree less than `k`. -/
def randomPoly (F : Type) [Field F] [Finite F] (k : ℕ) : Law F[X] :=
  law fun a : Fin k → F => ∑ j, monomial j.val (a j)

theorem randomPoly_eq (k : ℕ) : randomPoly F k = law fun f : degreeLT F k => f.val := by
  rw [← law_equiv (degreeLTEquiv F k).symm.toEquiv]
  rfl

@[simp] theorem mem_support_randomPoly {f : F[X]} : f ∈ (randomPoly F k).support ↔ f ∈ degreeLT F k := by
  simp [randomPoly_eq, mem_support_law]

theorem randomPoly_map_add {w : F[X]} (hw : w ∈ degreeLT F k) : (randomPoly F k).map (· + w) = randomPoly F k := by
  rw [randomPoly_eq, law_map]
  exact law_comp (law_add_right (⟨w, hw⟩ : degreeLT F k)) fun f => f.val

theorem mean_shift {w : F[X]} (hw : w ∈ degreeLT F k) (φ : F[X] → ℂ) :
    𝔼 f ∼ randomPoly F k, φ (f + w) = 𝔼 f ∼ randomPoly F k, φ f := by
  rw [← cex_map _ (· + w) φ, randomPoly_map_add hw]

/-- An average over `f` is unchanged if a random polynomial of degree less than `k` is added to `f`. -/
theorem mean_random_shift {μ : Law F[X]} (hμ : ∀ w ∈ μ.support, w ∈ degreeLT F k) (φ : F[X] → ℂ) :
    𝔼 f ∼ randomPoly F k, φ f = 𝔼 f ∼ randomPoly F k, 𝔼 w ∼ μ, φ (f + w) := by
  rw [cex_comm, mean_congr fun w hw => mean_shift (hμ w hw) φ, cex_const]

theorem pr_mem_degreeLT {b : ℕ} (h : b ≤ k) :
    (randomPoly F k).pr (· ∈ degreeLT F b) = (Fintype.card F : ℝ)⁻¹ ^ (k - b) := by
  have same : {f : degreeLT F k // f.val ∈ degreeLT F b} ≃ degreeLT F b :=
    Equiv.subtypeSubtypeEquivSubtype fun low => degreeLT_mono h low
  have card (n : ℕ) : Nat.card (degreeLT F n) = Fintype.card F ^ n := by simp
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [randomPoly_eq, law, Law.pr_map, pr_unif', Nat.card_congr same, card, card, Nat.add_sub_cancel_left, inv_pow]
  have : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  push_cast
  rw [pow_add]
  field_simp

/-- A uniform multiple `q g` of `q`, with `g` of degree less than `s`. -/
def randomMultiple (q : F[X]) (s : ℕ) : Law F[X] := (randomPoly F s).map (q * ·)

theorem randomMultiple_one (s : ℕ) : randomMultiple (1 : F[X]) s = randomPoly F s := by
  simp only [randomMultiple, one_mul, Law.map_id]

variable {q w : F[X]} {s : ℕ} {T : Finset F}

theorem dvd_of_mem_randomMultiple (hw : w ∈ (randomMultiple q s).support) : q ∣ w := by
  obtain ⟨g, -, rfl⟩ := Law.mem_support_map.1 hw
  exact dvd_mul_right q g

theorem mem_degreeLT_of_mem_randomMultiple (hw : w ∈ (randomMultiple q s).support) (h : q.natDegree + s ≤ k) :
    w ∈ degreeLT F k := by
  obtain ⟨g, hg, rfl⟩ := Law.mem_support_map.1 hw
  exact mul_mem_degreeLT (mem_support_randomPoly.1 hg) h

/-- **Lemma 9.1(a).** Away from the roots of `q`, any `s` values of a random multiple are independent and uniform. -/
theorem randomMultiple_values (hT : #T ≤ s) (hq : ∀ z ∈ T, q.eval z ≠ 0) :
    (randomMultiple q s).map (fun w (z : T) => w.eval z.val) = unif (T → F) := by
  rw [randomMultiple, randomPoly_eq, law_map, law_map]
  refine law_of_surjective (AddMonoidHom.mk' (fun (g : degreeLT F s) (z : T) => (q * g.val).eval z.val)
    fun f g => by ext; simp [mul_add]) fun y => ?_
  obtain ⟨g, hg, values⟩ := exists_mem_degreeLT_eval_eq (s := (univ : Finset T)) Subtype.val_injective.injOn
    fun z => y z / q.eval z.val
  refine ⟨⟨g, degreeLT_mono (by simpa using hT) hg⟩, _root_.funext fun z => ?_⟩
  show (q * g).eval z.val = y z
  rw [eval_mul, values z (mem_univ z), mul_div_cancel₀ _ (hq z z.2)]

theorem mean_prod_values (hT : #T ≤ s) (hq : ∀ z ∈ T, q.eval z ≠ 0) (ψ : F → F → ℂ) :
    𝔼 w ∼ randomMultiple q s, ∏ z ∈ T, ψ z (w.eval z) = ∏ z ∈ T, 𝔼 x ∼ unif F, ψ z x := by
  simp only [← prod_coe_sort T]
  rw [← Law.cex_pi_prod (fun _ : T => unif F), ← unif_pi, ← randomMultiple_values hT hq, cex_map]

theorem pr_forall_values (hT : #T ≤ s) (hq : ∀ z ∈ T, q.eval z ≠ 0) (A : F → F → Prop) :
    (randomMultiple q s).pr (fun w => ∀ z ∈ T, A z (w.eval z)) = ∏ z ∈ T, (unif F).pr (A z) := by
  rw [← prod_coe_sort T, ← Law.pr_pi_forall (fun _ : T => unif F), ← unif_pi, ← randomMultiple_values hT hq, Law.pr_map]
  exact Law.pr_congr _ fun w => by simp

end ShamirLeakage
