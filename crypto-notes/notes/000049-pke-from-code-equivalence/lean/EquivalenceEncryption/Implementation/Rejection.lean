import EquivalenceEncryption.Background.ComputingWithCodes
import Shared.Complexity.Bits.Binary
import Shared.Cryptography.Approximate
import Shared.LinearAlgebra.Estimates
import Shared.Probability.RandomSubsets
import Shared.Probability.Sampling

/-! # Rejection sampling

`PApprox e μ` is the library's way to say that, given the data `e a`, one can draw from `μ a` to within `2⁻ᵏ` in polynomial time.
Here we add that such a distribution may be conditioned on a likely event, by drawing until the event occurs. The first use is to
draw a uniform element of a field whose size is given in binary. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Cryptography

/-! ## Recognizing a uniform distribution -/

section Uniform
variable {X : Type} [Finite X] [Nonempty X] {μ : Law X} {S : X → Prop}

/-- A distribution on `S` that favours no outcome is the uniform one. -/
theorem eq_unif_cond (inside : ∀ x ∈ μ.support, S x) (level : ∀ x y, S x → S y → μ.mass x = μ.mass y) :
    μ = (unif X).cond S := by
  classical
  have := Fintype.ofFinite X
  have subset : μ.support ⊆ Finset.univ.filter S := fun x hx => by simp [inside x hx]
  rw [unif_cond S (μ.support_nonempty.mono subset)]
  exact Law.eq_unifOn_of_mass_eq _ subset (by simpa using fun x hx y => level x y hx)

/-- If the outcomes in `S` are equally likely, then conditioning on `S` gives the uniform distribution on `S`. -/
theorem cond_eq_unif_cond (pos : 0 < μ.pr S) (level : ∀ x y, S x → S y → μ.mass x = μ.mass y) :
    μ.cond S = (unif X).cond S := by
  classical
  exact eq_unif_cond (fun _ drawn => ((Law.mem_support_cond pos).1 drawn).2) fun x y hx hy => by
    simp [Law.mass_cond pos, hx, hy, level x y hx hy]

end Uniform

/-- Each field element is represented by exactly one number below `p`. Here `num` reads a number from its binary digits. -/
theorem bijective_num {p : OddPrime} {ℓ : ℕ} (long : p.val ≤ 2 ^ ℓ) :
    Function.Bijective fun digits : {digits : Str ℓ // num digits < p.val} => (num digits.val : 𝔽 p) := by
  refine ⟨fun x y same => Subtype.ext (num_injective (CharP.natCast_injOn_Iio (𝔽 p) p.val x.2 y.2 same)), fun x => ?_⟩
  have digits : num (bin ℓ x.val) = x.val := num_bin (x.val_lt.trans_le long)
  exact ⟨⟨bin ℓ x.val, digits.trans_lt x.val_lt⟩, by simp [digits]⟩

/-! ## Sampling -/

universe u
variable {α : Type u} {e : α → Tree} {X : α → Type} [∀ a, Coded (X a)] {μ : ∀ a, Law (X a)} {p : α → OddPrime}

/-- It is enough to approximate approximations. -/
theorem papprox_of_close {ν : ∀ x : Σ _ : α, ℕ, Law (X x.1)} (h : PApprox (ext e fun _ => ℕ) ν)
    (close : ∀ x, Close (1 / 2 ^ x.2) (ν x) (μ x.1)) : PApprox e μ := by
  have finer : PApprox (ext e fun _ => ℕ) fun x => ν ⟨x.1, x.2 + 1⟩ := h.pull _ (ptree_ext.node PTime.var.succ)
  obtain ⟨ρ, fast, near⟩ := finer.exists_sample PTime.var.succ
  exact ⟨ρ, fast, fun x => ((near x).trans (close ⟨x.1, x.2 + 1⟩)).mono (by rw [pow_succ, ← div_div, add_halves])⟩

/-- **Rejection sampling.** If an event has probability at least `1 / N`, then one of `N k` samples lies in it, except with
probability `2⁻ᵏ`. -/
theorem papprox_cond {μ : ∀ a, Law (X a)} {E : ∀ a, X a → Prop} {N : α → ℕ} (h : PApprox e μ)
    (hE : PDec (ext e X) fun x => E x.1 x.2) (hN : PTime e N) (likely : ∀ a, 1 ≤ N a * (μ a).pr (E a)) :
    PApprox e fun a => (μ a).cond (E a) := by
  classical
  have unlucky (a : α) (k : ℕ) : (1 - (μ a).pr (E a)) ^ (N a * k) ≤ 1 / 2 ^ k := by
    have half : (1 - (μ a).pr (E a)) ^ N a ≤ 1 / 2 := calc
      _ ≤ Real.exp (-(N a * (μ a).pr (E a))) := Real.one_sub_pow_le_exp_neg_mul (Law.pr_le_one ..) _
      _ ≤ Real.exp (-1) := Real.exp_le_exp.2 (neg_le_neg (likely a))
      _ ≤ 1 / 2 := Real.exp_neg_one_lt_half.le
    rw [pow_mul, ← one_div_pow]
    exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 (Law.pr_le_one ..)) _) half k
  refine papprox_of_close (ν := fun x => (μ x.1).bind fun fallback => ((μ x.1).iid (Fin (N x.1 * x.2))).map fun samples =>
    ((List.ofFn samples).find? (E x.1 ·)).getD fallback) (by polytime) fun ⟨a, k⟩ => ?_
  rw [← Law.bind_const (μ a) ((μ a).cond (E a))]
  exact Close.bind _ fun fallback => ((μ a).close_iid_find? (E a) (N a * k) fallback).mono (unlucky a k)

/-- If the outcomes in `S` are equally likely and not too rare, then a uniform element of `S` can be drawn. -/
theorem papprox_unif_cond [∀ a, Finite (X a)] [∀ a, Nonempty (X a)] {S : ∀ a, X a → Prop} {N : α → ℕ} (h : PApprox e μ)
    (hS : PDec (ext e X) fun x => S x.1 x.2) (hN : PTime e N) (likely : ∀ a, 1 ≤ N a * (μ a).pr (S a))
    (level : ∀ a x y, S a x → S a y → (μ a).mass x = (μ a).mass y) : PApprox e fun a => (unif (X a)).cond (S a) :=
  (papprox_cond h hS hN likely).congr fun a =>
    (cond_eq_unif_cond (pos_of_mul_pos_right (one_pos.trans_le (likely a)) (Nat.cast_nonneg _)) (level a)).symm

@[ptime] theorem puniform_bool : PUniform e fun _ => Bool :=
  ⟨inferInstance, inferInstance, PApprox.congr (ν := fun _ => law fun b : F2 => decide (b = 1)) (by polytime) fun _ =>
    (law_bijective (by decide : Function.Bijective fun b : F2 => decide (b = 1))).symm⟩

/-- **A uniform field element:** draw numbers with as many digits as `p` until one is below `p`. -/
@[ptime] theorem puniform_field (hp : PTime e p) : PUniform e fun a => 𝔽 (p a) := by
  have bijective (a : α) := bijective_num (p := p a) Nat.lt_log2_self.le
  have below : PApprox e fun a => (unif (Str ((p a).val.log2 + 1))).cond (num · < (p a).val) := by
    refine papprox_cond (by polytime) (by polytime) (.const 2) fun a => ?_
    have half : (2 : ℝ) ^ (p a).val.log2 ≤ (p a).val := by exact_mod_cast Nat.log2_self_le (p a).prime.ne_zero
    rw [pr_unif', Nat.card_congr (.ofBijective _ (bijective a)), ← mul_div_assoc, one_le_div (Nat.cast_pos.2 Nat.card_pos)]
    simpa [pow_succ'] using half
  refine ⟨inferInstance, inferInstance, (below.map (f := fun a digits => (num digits : 𝔽 (p a))) ?_).congr fun a => ?_⟩
  · exact BTime.natCastZMod (q := fun x : Σ a, Str ((p a).val.log2 + 1) => (p x.1).val) (by polytime) (by polytime)
  · have := (bijective a).2.nonempty
    rw [unif_cond_eq_law, law_map, law_bijective (bijective a)]

end EquivalenceEncryption
