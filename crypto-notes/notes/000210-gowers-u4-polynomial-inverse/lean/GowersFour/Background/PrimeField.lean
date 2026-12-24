import GowersFour.Background.Averages
import GowersFour.Background.Dimension
/-! # Finite vector spaces over a prime field -/

noncomputable section

open BigOperators Module

namespace GowersFour

section
variable (p : ℕ) [Fact p.Prime] (G : Type) [AddCommGroup G] [Module (ZMod p) G]

abbrev LinearForm := Dual (ZMod p) G
abbrev BilinearForm := G →ₗ[ZMod p] LinearForm p G
abbrev TrilinearForm := G →ₗ[ZMod p] BilinearForm p G

end

variable {p : ℕ} [Fact p.Prime] {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y]

theorem smul_eq_val_smul (c : ZMod p) (x : X) : c • x = c.val • x := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

/-- Over a prime field, an additive map is linear. -/
def linearOfAdd (f : X → Y) (add : ∀ x y, f (x + y) = f x + f y) : X →ₗ[ZMod p] Y :=
  (AddMonoidHom.mk' f add).toZModLinearMap p

@[simp] theorem linearOfAdd_apply (f : X → Y) (add) (x : X) : (linearOfAdd f add : X →ₗ[ZMod p] Y) x = f x := rfl

variable [Finite X]

instance [Finite Y] : Finite (X →ₗ[ZMod p] Y) := DFunLike.finite _

theorem card_eq_rpow : (Nat.card X : ℝ) = (p : ℝ) ^ (finrank (ZMod p) X : ℝ) := by
  rw [natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, Real.rpow_natCast, Nat.cast_pow]

theorem card_subspace (V : Submodule (ZMod p) X) : (Nat.card V : ℝ) = (p : ℝ) ^ dim V := card_eq_rpow

theorem pr_mem_subspace (V : Submodule (ZMod p) X) : Pr[x, x ∈ V] = (p : ℝ) ^ (-codim V) := by
  rw [pr_unif', card_subspace, card_eq_rpow (p := p), ← Real.rpow_sub prime_pos, codim, neg_sub]

/-- A map of rank `r` sends a fraction `p ^ (-r)` of all vectors to zero. -/
theorem pr_apply_eq_zero (f : X →ₗ[ZMod p] Y) : Pr[x, f x = 0] = (p : ℝ) ^ (-rank f) :=
  codim_ker f ▸ pr_mem_subspace (LinearMap.ker f)

theorem large_pr_iff (r : ℝ) (E : X → Prop) :
    Large p r ((unif X).pr E) ↔ (p : ℝ) ^ (finrank (ZMod p) X - r) ≤ {x | E x}.ncard := by
  rw [Large, pr_unif', card_eq_rpow (p := p) (X := X), le_div_iff₀ (prime_rpow_pos _), ← Real.rpow_add prime_pos,
    neg_add_eq_sub, ← Nat.card_coe_set_eq]
  rfl

/-- The uniform distribution on a subspace. -/
def uniformOn (V : Submodule (ZMod p) X) : Law X := law (Subtype.val : V → X)

theorem mem_support_uniformOn {V : Submodule (ZMod p) X} {x : X} : x ∈ (uniformOn V).support ↔ x ∈ V := by
  simp [uniformOn]

open Classical in
theorem mean_subspace [Fintype X] (V : Submodule (ZMod p) X) (φ : X → ℝ) :
    (p : ℝ) ^ (-codim V) * (uniformOn V).ex φ = 𝔼 x, if x ∈ V then φ x else 0 := by
  rw [← ex_unif_eq_expect, ← pr_mem_subspace, ← Law.pr_mul_ex_cond, unif_cond_eq_law (· ∈ V), uniformOn]

end GowersFour
