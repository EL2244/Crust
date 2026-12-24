import LpnToLwe.Basic.Convolution

/-!
# Small errors and sparse secrets

The two measures of Section 8.1. The *noise level* of an error bounds its generating function, and so adds up under
independent sums and is preserved by mixtures. The *weight* of a secret counts its ones.
-/

noncomputable section
namespace LpnToLwe
open Real

variable {Q j : ℕ} {ι κ Ξ : Type} {η η' : ℝ}

/-- A residue, read in `{0, …, Q - 1}`, is no larger than a sum of independent bits whose expectations add up to `η`
and which are each counted at most `j` times. -/
def SmallError (j : ℕ) (η : ℝ) (χ : Law (ZMod Q)) : Prop :=
  ∀ ζ : ℝ, 1 ≤ ζ → (χ.ex fun v => ζ ^ v.val) ≤ exp (η * (ζ ^ j - 1))

namespace SmallError
variable {χ χ' : Law (ZMod Q)}

theorem zero : SmallError j 0 (0 : Law (ZMod Q)) := fun _ _ => by simp

theorem mono (h : SmallError j η χ) (le : η ≤ η') : SmallError j η' χ := fun ζ hζ =>
  (h ζ hζ).trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right le (sub_nonneg.2 (one_le_pow₀ hζ))))

theorem add (h : SmallError j η χ) (h' : SmallError j η' χ') : SmallError j (η + η') (χ + χ') := fun ζ hζ =>
  calc χ.ex fun a => χ'.ex fun b => ζ ^ (a + b).val
    _ ≤ χ.ex fun a => χ'.ex fun b => ζ ^ a.val * ζ ^ b.val :=
      χ.ex_mono fun a => χ'.ex_mono fun b => pow_add ζ _ _ ▸ pow_le_pow_right₀ hζ (ZMod.val_add_le a b)
    _ = (χ.ex fun a => ζ ^ a.val) * χ'.ex fun b => ζ ^ b.val := by simp only [Law.ex_const_mul, Law.ex_mul_const]
    _ ≤ _ := by
      rw [add_mul, exp_add]
      exact mul_le_mul (h ζ hζ) (h' ζ hζ) (χ'.ex_nonneg _ fun _ => by positivity) (exp_pos _).le

theorem sum (s : Finset κ) {χ : κ → Law (ZMod Q)} {η : κ → ℝ} (h : ∀ i ∈ s, SmallError j (η i) (χ i)) :
    SmallError j (∑ i ∈ s, η i) (∑ i ∈ s, χ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.forall_mem_insert] at h ⊢
    exact h.1.add (ih h.2)

theorem bind (ρ : Law Ξ) {χ : Ξ → Law (ZMod Q)} (h : ∀ ξ, SmallError j η (χ ξ)) : SmallError j η (ρ.bind χ) :=
  fun ζ hζ => ρ.ex_le_const fun ξ => h ξ ζ hζ

/-- One bit, counted `c` times. -/
theorem bernoulli (h0 : 0 ≤ η) (h1 : η ≤ 1) {c : ℕ} (hc : c ≤ j) :
    SmallError j η ((bernoulliBit η).map fun b => ((c * b.val : ℕ) : ZMod Q)) := fun ζ hζ => by
  have le : ζ ^ (c : ZMod Q).val ≤ ζ ^ j :=
    pow_le_pow_right₀ hζ (by rw [ZMod.val_natCast]; exact (Nat.mod_le _ _).trans hc)
  rw [Law.ex_map, ex_bernoulliBit h0 h1]
  simp only [show (1 : ZMod 2).val = 1 from rfl, ZMod.val_zero, mul_one, mul_zero, Nat.cast_zero, pow_zero]
  nlinarith [add_one_le_exp (η * (ζ ^ j - 1))]

end SmallError

/-- A random vector has *noise level* `η` if each of its entries is small, with bits counted at most twice. The entries
need not be independent. -/
def NoiseLevel (η : ℝ) (e : Law (ι → ZMod Q)) : Prop := ∀ i, SmallError 2 η (e.map (· i))

namespace NoiseLevel
variable {e e' : Law (ι → ZMod Q)}

theorem zero : NoiseLevel 0 (0 : Law (ι → ZMod Q)) := fun _ => SmallError.zero
theorem mono (h : NoiseLevel η e) (le : η ≤ η') : NoiseLevel η' e := fun i => (h i).mono le
theorem add (h : NoiseLevel η e) (h' : NoiseLevel η' e') : NoiseLevel (η + η') (e + e') := fun i => (h i).add (h' i)

theorem sum (s : Finset κ) {e : κ → Law (ι → ZMod Q)} {η : κ → ℝ} (h : ∀ k ∈ s, NoiseLevel (η k) (e k)) :
    NoiseLevel (∑ k ∈ s, η k) (∑ k ∈ s, e k) := fun i => by
  convert SmallError.sum s fun k hk => h k hk i using 1
  exact map_sum_law (Pi.evalAddMonoidHom (fun _ => ZMod Q) i) s e

theorem nsmul (h : NoiseLevel η e) (n : ℕ) : NoiseLevel (n * η) (n • e) := by
  simpa using sum (Finset.range n) fun _ _ => h

theorem bind (ρ : Law Ξ) {e : Ξ → Law (ι → ZMod Q)} (h : ∀ ξ, NoiseLevel η (e ξ)) : NoiseLevel η (ρ.bind e) :=
  fun i => SmallError.bind ρ fun ξ => h ξ i

end NoiseLevel

/-- The *weight* of a binary vector is its number of ones. Any other vector has infinite weight, so the bound `⊤` on
the weight claims nothing. -/
def weight [Fintype κ] (x : κ → ZMod Q) : ℕ∞ := ∑ c, if x c = 0 then 0 else if x c = 1 then 1 else ⊤

@[simp] theorem weight_zero [Fintype κ] : weight (0 : κ → ZMod Q) = 0 := by simp [weight]

theorem weight_sumElim [Fintype ι] [Fintype κ] (x : ι → ZMod Q) (y : κ → ZMod Q) :
    weight (Sum.elim x y) = weight x + weight y := Fintype.sum_sum_type _

theorem weight_sigma [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)] (x : (Σ i, κ i) → ZMod Q) :
    weight x = ∑ i, weight fun c => x ⟨i, c⟩ := Fintype.sum_sigma _

theorem weight_le_card [Fintype κ] {x : κ → ZMod Q} (h : ∀ c, x c = 0 ∨ x c = 1) : weight x ≤ Fintype.card κ := by
  refine (Finset.sum_le_sum (g := fun _ => 1) fun c _ => ?_).trans (by simp)
  split_ifs with h0 h1
  exacts [by simp, le_rfl, ((h c).elim h0 h1).elim]

end LpnToLwe
