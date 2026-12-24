import FeistelBeyondBirthday.Networks

/-! # Removing the mean in each coordinate

The paper's operator `Π = (I - E) ⊗ ⋯ ⊗ (I - E)` does nothing to a test, so it may be inserted between any two rounds. We write it as a
signed experiment: each plaintext is *kicked* to a uniform place with probability one half, and every kick flips the sign. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

namespace Middle
variable {α W : Type} {t : ℕ}

theorem ex_iid_succ (μ : Law α) (φ : (Fin (t + 1) → α) → ℝ) :
    (μ.iid (Fin (t + 1))).ex φ = μ.ex fun x => (μ.iid (Fin t)).ex fun X => φ (Fin.cons x X) := by
  rw [Law.iid, Law.pi_finCons]; rfl

/-! ## Squared norms -/

variable [Finite α] [Nonempty α]

theorem ex_unif_succ (φ : (Fin (t + 1) → α) → ℝ) :
    (unif (Fin (t + 1) → α)).ex φ = (unif α).ex fun x => (unif (Fin t → α)).ex fun X => φ (Fin.cons x X) := by
  rw [unif_fun, ex_iid_succ, unif_fun]

/-- The squared norm of a function, as a mean. -/
def energy (u : α → ℝ) : ℝ := (unif α).ex fun x => u x ^ 2

theorem energy_nonneg (u : α → ℝ) : 0 ≤ energy u := Law.ex_nonneg _ _ fun _ => sq_nonneg _

theorem ex_unif_injective {e : α → α} (he : Injective e) (u : α → ℝ) : ((unif α).ex fun x => u (e x)) = (unif α).ex u :=
  ex_unif_comp (law_bijective (Finite.injective_iff_bijective.1 he)) u

/-- A random permutation keeps the uniform distribution. -/
theorem ex_ex_injective (μ : Law W) {e : W → α → α} (he : ∀ w, Injective (e w)) (u : α → ℝ) :
    ((unif α).ex fun x => μ.ex fun w => u (e w x)) = (unif α).ex u := by
  rw [Law.ex_comm]
  simp only [ex_unif_injective (he _), Law.ex_const]

/-- An average of permutations has norm at most 1. -/
theorem energy_ex_le (μ : Law W) {e : W → α → α} (he : ∀ w, Injective (e w)) (u : α → ℝ) :
    energy (fun x => μ.ex fun w => u (e w x)) ≤ energy u :=
  (Law.ex_mono _ fun _ => μ.ex_sq_le _).trans_eq (ex_ex_injective μ he fun x => u x ^ 2)

/-- The norm of a tensor product is at most the product of the norms. -/
theorem energy_tensor_le (μ : Law W) (w : W → ℝ) (move : Fin t → W → α → α) (c : Fin t → ℝ) (hc : ∀ a, 0 ≤ c a)
    (h : ∀ a u, energy (fun x => μ.ex fun k => w k * u (move a k x)) ≤ c a * energy u) (φ : (Fin t → α) → ℝ) :
    energy (fun X : Fin t → α => (μ.iid (Fin t)).ex fun k => (∏ a, w (k a)) * φ fun a => move a (k a) (X a)) ≤
      (∏ a, c a) * energy φ := by
  induction t with
  | zero =>
    have (k : Fin 0 → W) (X : Fin 0 → α) : (fun a => move a (k a) (X a)) = X := Subsingleton.elim _ _
    simp [this]
  | succ t ih =>
    let rest (x : α) (X : Fin t → α) : ℝ :=
      (μ.iid (Fin t)).ex fun k => (∏ a, w (k a)) * φ (Fin.cons x fun a => move a.succ (k a) (X a))
    calc _ = (unif _).ex fun X => energy fun x => μ.ex fun k => w k * rest (move 0 k x) X := by
          rw [energy, ex_unif_succ, Law.ex_comm]
          refine Law.ex_congr _ fun X => Law.ex_congr _ fun x => ?_
          simp only [ex_iid_succ, rest, ← Law.ex_const_mul]
          refine congrArg (· ^ 2) (Law.ex_congr _ fun k => Law.ex_congr _ fun ks => ?_)
          rw [← Fin.cons_self_tail fun a => move a _ _, Fin.tail_def]
          simp [Fin.prod_univ_succ, mul_assoc]
      _ ≤ (unif _).ex fun X => c 0 * energy (rest · X) := Law.ex_mono _ fun X => h 0 (rest · X)
      _ = c 0 * (unif α).ex fun x => energy (rest x) := by rw [Law.ex_const_mul]; exact congrArg _ (Law.ex_comm ..)
      _ ≤ c 0 * (unif α).ex fun x => (∏ a : Fin t, c a.succ) * energy fun X => φ (Fin.cons x X) :=
          mul_le_mul_of_nonneg_left (Law.ex_mono _ fun x =>
            ih (fun a => move a.succ) _ (fun a => hc a.succ) (fun a => h a.succ) fun X => φ (Fin.cons x X)) (hc 0)
      _ = _ := by simp only [Law.ex_const_mul, Fin.prod_univ_succ, mul_assoc, energy, ex_unif_succ]

/-! ## Kicks -/

variable {V : Type} [AddCommGroup V]

/-- Whether to kick a plaintext, and by how much. -/
abbrev Kick (V : Type) := Bool × V

def kick (k : Kick V) (x : V) : V := x + if k.1 then k.2 else 0

def kickWeight (k : Kick V) : ℝ := if k.1 then -2 else 2

theorem kick_injective (k : Kick V) : Injective (kick k) := add_left_injective _

variable [Fintype V]

theorem ex_kick (u : V → ℝ) (x : V) : ((unif (Kick V)).ex fun k => kickWeight k * u (kick k x)) = u x - (unif V).ex u := by
  rw [ex_unif_pair, ex_unif_bool]
  simp only [kickWeight, kick, Bool.false_eq_true, ite_false, ite_true, add_zero, Law.ex_const, Law.ex_const_mul,
    ex_unif_injective (add_right_injective x)]
  ring

/-- The operator `Π` of Definition 8.5. -/
def centre (φ : (Fin t → V) → ℝ) (X : Fin t → V) : ℝ :=
  (unif (Fin t → Kick V)).ex fun k => (∏ a, kickWeight (k a)) * φ fun a => kick (k a) (X a)

theorem centre_sum {ι : Type} (S : Finset ι) (φ : ι → (Fin t → V) → ℝ) (X : Fin t → V) :
    centre (fun X => ∑ i ∈ S, φ i X) X = ∑ i ∈ S, centre (φ i) X := by simp only [centre, mul_sum, Law.ex_sum]

theorem centre_eq_self {φ : (Fin t → V) → ℝ} (h : ∀ a X, ∑ v, φ (update X a v) = 0) (X : Fin t → V) : centre φ X = φ X := by
  induction t with
  | zero => simp [centre, Subsingleton.elim _ X]
  | succ t ih =>
    have rest (x : V) := ih (φ := fun X => φ (Fin.cons x X)) (fun a X => by simpa only [Fin.cons_update] using h a.succ _)
      fun a => X a.succ
    have mean : ((unif V).ex fun x => φ (Fin.cons x fun a => X a.succ)) = 0 := by
      have := h 0 (Fin.cons 0 fun a => X a.succ)
      simp only [Fin.update_cons_zero] at this
      rw [ex_unif, this, zero_div]
    calc centre φ X = (unif (Kick V)).ex fun k => kickWeight k * φ (Fin.cons (kick k (X 0)) fun a => X a.succ) := by
          rw [centre, ex_unif_succ]
          refine Law.ex_congr _ fun k => ?_
          rw [← rest, centre, ← Law.ex_const_mul]
          refine Law.ex_congr _ fun ks => ?_
          rw [← Fin.cons_self_tail fun a => kick _ (X a), Fin.tail_def]
          simp [Fin.prod_univ_succ, mul_assoc]
      _ = φ X := by rw [ex_kick fun x => φ (Fin.cons x fun a => X a.succ), mean, sub_zero, ← Fin.tail_def, Fin.cons_self_tail]

theorem energy_centre_le (φ : (Fin t → V) → ℝ) : energy (centre φ) ≤ energy φ := by
  have := energy_tensor_le (unif (Kick V)) kickWeight (fun _ => kick) (fun _ => 1) (fun _ => zero_le_one) (fun _ u => by
    simp only [ex_kick, one_mul]
    exact (Law.variance_eq _ u).trans_le (sub_le_self _ (sq_nonneg _))) φ
  rwa [prod_const_one, one_mul, ← unif_fun] at this

end Middle

end FeistelBeyondBirthday
