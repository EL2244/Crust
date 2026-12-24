import ConcreteGap.Extraction.Field
import Shared.Algebra.Codes.Independence
import Shared.Algebra.Polynomial.Lagrange

/-!
# The masks of any `θ` buckets are independent

The masks are linear in the seed, so it suffices that any `θ` of them can take any values. That is interpolation.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset Polynomial

variable {W : Modulus} {θ ℓ : ℕ}

theorem mask_add (π π' : ℕ → F2) (β i : ℕ) : mask W θ ℓ (π + π') β i = mask W θ ℓ π β i + mask W θ ℓ π' β i := by
  simp only [mask, skip_add, Modulus.ofBits_add, add_mul, sum_add_distrib, Modulus.toBits_add, Pi.add_apply]
  ring

/-- The masks read only the first `ℓ + (θ - 1) w` bits of the seed. -/
theorem mask_congr {π π' : ℕ → F2} (same : ∀ k < ℓ + (θ - 1) * W.degree, π k = π' k) (β : ℕ) {i : ℕ} (hi : i < ℓ) :
    mask W θ ℓ π β i = mask W θ ℓ π' β i := by
  rw [mask, mask, same i (by omega)]
  congr 2
  refine sum_congr rfl fun h hh => ?_
  have : (h + 1) * W.degree ≤ (θ - 1) * W.degree := Nat.mul_le_mul_right _ (mem_range.1 hh)
  congr 1
  exact W.ofBits_inj.2 fun k hk => same _ (by linarith)

/-- Every polynomial with `θ` coefficients arises from a seed. -/
theorem exists_seed_mask_eq (pos : 0 < W.degree) (c : ℕ → W.Residue) :
    ∃ π, ∀ β, ∀ i < ℓ, mask W (θ + 1) ℓ π β i = W.toBits (∑ h ∈ range (θ + 1), c h * W.ofDigits β ^ h) i := by
  refine ⟨fun k => if k < ℓ then W.toBits (c 0) k else W.toBits (c ((k - ℓ) / W.degree + 1)) ((k - ℓ) % W.degree),
    fun β i hi => ?_⟩
  rw [mask, ite_eq_left hi, sum_range_succ', Modulus.toBits_add, pow_zero, mul_one, add_comm, Nat.add_sub_cancel]
  congr 2
  refine sum_congr rfl fun h _ => ?_
  congr 1
  refine W.ofBits_eq_iff.2 fun k hk => ?_
  rw [skip, ite_eq_right (by omega), show ℓ + h * W.degree + k - ℓ = k + h * W.degree by omega,
    Nat.add_mul_div_right _ _ pos, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, zero_add]

/-- For a uniform seed of `n` bits, the masks of `N` buckets are uniform and `θ`-wise independent. -/
theorem kWiseUniform_mask {n N : ℕ} (field : W.IsField) (hθ : 1 ≤ θ) (hℓ : ℓ ≤ W.degree) (hN : N ≤ 2 ^ W.degree)
    (hn : ℓ + (θ - 1) * W.degree ≤ n) :
    (law fun (π : Fin n → F2) (β : Fin N) (i : Fin ℓ) => mask W θ ℓ (pad π) β i).KWiseUniform θ := by
  have : Fact (Irreducible W.poly) := ⟨field⟩
  obtain ⟨θ, rfl⟩ : ∃ k, θ = k + 1 := ⟨θ - 1, by omega⟩
  let masks : (Fin n → F2) →+ Fin N → Fin ℓ → F2 := .mk' (fun π β i => mask W (θ + 1) ℓ (pad π) β i) fun π π' => by
    funext β i
    simp only [pad_add, mask_add, Pi.add_apply]
  refine (Law.kWiseUniform_addMonoidHom_iff masks).2 fun T few y => ?_
  obtain ⟨p, small, values⟩ := exists_mem_degreeLT_eval_eq (s := T) (v := fun β : Fin N => W.ofDigits β)
    (fun a _ b _ h => Fin.ext (W.ofDigits_inj (a.2.trans_le hN) (b.2.trans_le hN) h)) fun β => W.ofBits (pad (y β))
  obtain ⟨π, hπ⟩ := exists_seed_mask_eq (θ := θ) (ℓ := ℓ) field.degree_pos p.coeff
  refine ⟨fun k => π k, fun β hβ => funext fun i => ?_⟩
  calc mask W (θ + 1) ℓ (pad fun k : Fin n => π k) β i
      = mask W (θ + 1) ℓ π β i := mask_congr (fun k hk => pad_of_lt _ (by omega)) _ i.2
    _ = W.toBits (p.eval (W.ofDigits β)) i := by
      rw [hπ β i i.2, eval_eq_sum_of_mem_degreeLT (degreeLT_mono few small), sum_range]
    _ = y β i := by rw [values β hβ, W.toBits_ofBits, ite_eq_left (i.2.trans_le hℓ), pad_val]

end ConcreteGap
