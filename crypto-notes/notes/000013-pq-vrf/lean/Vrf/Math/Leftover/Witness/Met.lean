import Vrf.Math.Leftover.Main
import Vrf.Math.Draws
/-! # The premises hold together, and what the measures mean -/
noncomputable section
namespace Vrf.Leftover
open Classical Common Subgaussian Digest
open scoped ENNReal

/-- The collision chance is the chance that two independent draws agree, `1/|X|` for uniform draws and 1 for a point. `keyed` has the mass of
the key times that of the value. -/
theorem measure_pins {A X : Type} : (∀ p : PMF X, collision p = mean p fun x => mean p fun x' => ind (x' = x)) ∧
    (∀ [Fintype X] [Nonempty X], collision (unif X) = (Fintype.card X : ℝ≥0∞)⁻¹) ∧ (∀ x : X, collision (.pure x) = 1) ∧
    ∀ (κ : PMF A) (f : A → PMF X) a x, keyed κ f (a, x) = κ a * f a x := by
  have c (p : PMF X) : collision p = mean p fun x => mean p fun x' => ind (x' = x) := by simp only [mean_ind_eq]; simp only [collision, mean, sq]
  refine ⟨c, by intros; simp [c, mean_ind_eq], fun x => by simp [c], fun κ f a x => ?_⟩
  rw [← mean_ind_eq _ (a, x), ← mean_ind_eq κ a, ← mean_mul_const, keyed, mean_bind]
  exact mean_congr _ fun b _ => by by_cases h : b = a <;> simp [h, mean_ind_eq, eq_comm (a := a)]
/-- The uniform law is unbiased along each subgroup, and a point only along the trivial one. -/
theorem unbiased_pins (G : Type) [AddCommGroup G] [Fintype G] (K : AddSubgroup G) :
    Unbiased K (unif G) ∧ (Unbiased K (.pure 0) ↔ K = ⊥) := by
  refine ⟨(characters G K _).1.2 fun k _ => unif_map_equiv (Equiv.addRight k), (characters G K _).1.trans ?_⟩
  simp only [PMF.pure_map, zero_add, AddSubgroup.eq_bot_iff_forall]
  refine forall₂_congr fun k _ => ⟨fun h => ?_, fun h => by rw [h]⟩
  simpa using congrArg PMF.support h
/-- Inner products with a uniform vector over a finite field are flat outside the zero difference. For a uniform source of length `n`, Lemma 8
then bounds the mean square of the distance from uniform by `|F|/|F|^n`. -/
theorem lemma8_met (F : Type) [Field F] [Fintype F] (n : ℕ) :
    let L (a : Fin n → F) : (Fin n → F) →+ F := ⟨⟨(a ⬝ᵥ ·), dotProduct_zero a⟩, dotProduct_add a⟩
    (∀ x ∉ ({0} : Set _), Flat ⊤ ((unif _).map (L · x))) ∧
    mean (unif _) (fun a => lump ⊤ (unif _) 1 (L a) ^ 2) ≤ Fintype.card F / Fintype.card F ^ n := by
  intro L
  have flat (x) (hx : x ∉ ({0} : Set _)) : Flat ⊤ ((unif _).map (L · x)) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have : (unif _).map (L · x) 0 = (Fintype.card F : ℝ≥0∞)⁻¹ := by
      rw [← mean_ind_eq, mean_map, Math.Draws.unif_eq, ← Math.Draws.mean_again _ i, mean_comm]
      refine (mean_congr _ fun a _ => (mean_congr _ fun t _ => ind_congr ?_).trans
        ((mean_ind_eq _ (a i - a ⬝ᵥ x / x i)).trans (unif_apply _))).trans (mean_const ..)
      have : Function.update a i t = a + Pi.single i (t - a i) := by ext j; by_cases h : j = i <;> simp [h]
      have hi : x i ≠ 0 := hi
      simp only [L, this, AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_dotProduct, single_dotProduct]
      constructor <;> intro h <;> [field_simp; (rw [h]; field_simp; ring)]
      linear_combination h
    rw [Flat, this, ← Set.setOf_mem_eq (s := ((⊤ : AddSubgroup F) : Set F)), ← mean_ind]
    simp [ENNReal.mul_inv_cancel]
  refine ⟨flat, le_trans (by simpa using (lemma8 _ _ _ _ ⊤ (unif _) L 0 {0} (unif _) id 1 (fun _ => le_rfl) flat).1) (le_of_eq ?_)⟩
  have (y : Fin n → F) : (mean (unif _) fun y' => ind (y = y')) = unif _ y := by simp only [eq_comm (a := y), mean_ind_eq]
  simp [clash, sub_eq_zero, this, div_eq_mul_inv]
/-- `Near` allows a move of at most the bound, also across zero. `scalars` reads products modulo `X^d + 1`. -/
theorem near_pins : Near (Q := 16) (3 / 2) ![0, 5] ![15, 6] ∧ ¬ Near (Q := 16) (3 / 2) ![0, 5] ![0, 7] ∧
    scalars (α := ZMod 7) ![0, 1] ![.of ![0, 1], .of ![2, 0]] ![.of ![1, 3], .of ![0, 1]] = ![4, 3] := by
  refine ⟨⟨![-1, 1], by simp [Fin.forall_fin_two]; norm_num, by ext i; fin_cases i <;> rfl⟩, fun ⟨δ, h, e⟩ => ?_, by decide⟩
  have a : |δ 1| < 2 := by have := h 1; exact_mod_cast (show |(δ 1 : ℝ)| < 2 by linarith)
  have b := congrFun e 1
  obtain ⟨_, _⟩ := abs_lt.1 a
  generalize δ 1 = x at *
  interval_cases x <;> exact absurd b (by decide)
/-- The premises of `Noise` hold for ternary keys and noise, from `Q' = 2^20` to `Q = 2^24`. At 256 coefficients, 512 samples and `E = 2^10`
the tail is below `2^-199`, and the allowed move `E g/q = 2^14` is far below `Q`. -/
theorem noise_met (n d m M : ℕ) :
    let χ : PMF (Vec n d ℤ) := (Subgaussian.pi fun _ : Fin n × Fin d => ternary).map fun x l => .of fun u => x (l, u)
    let ψ : PMF (Fin M → Fin m → ℤ) := Subgaussian.pi fun _ => Subgaussian.pi fun _ => ternary
    2 ^ 20 * 16 = 2 ^ 24 * 1 ∧ 1 / 2 + ((1 : ℕ) / (16 : ℕ) : ℝ) ≤ 9 / 16 ∧ Proxy χ (fun k (i : Fin n × Fin d) => k i.1 i.2) (2 / 3) ∧
    (∀ i, Thin (ψ.map fun e j => e j i) (M / 3)) ∧ tail 1 256 (2 / 3) (512 / 3) (9 / 16) (2 ^ 10) ≤ 1 / 2 ^ 199 := by
  refine ⟨by norm_num, by norm_num, fun a => (mean_map ..).trans_le (Proxy1.pi proxies.1 a), fun i => ?_, ?_⟩
  · have : (Subgaussian.pi fun _ : Fin m => ternary).map (· i) = ternary := ext_mean fun φ => (mean_map ..).trans (Math.Draws.mean_coord ..)
    rw [← Subgaussian.pi_map _ fun _ (e : Fin m → ℤ) => e i, this]; exact (proxies.2 M).1
  · have a : (2 : ℝ) ^ 200 ≤ Real.exp 200 := by
      rw [show (200 : ℝ) = (200 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) _
    have b : Real.exp (-(2 ^ 10 - 9 / 16) ^ 2 / (2 * (512 / 3 + 2 / 3 * (256 : ℕ) * (9 / 16) ^ 2))) ≤ 1 / 2 ^ 200 :=
      (Real.exp_le_exp.2 (show _ ≤ -200 by norm_num)).trans (by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) a)
    unfold tail; push_cast at *; linarith
end Vrf.Leftover
