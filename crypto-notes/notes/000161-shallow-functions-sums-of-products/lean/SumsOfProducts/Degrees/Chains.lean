import SumsOfProducts.Degrees.DedekindMertens
import SumsOfProducts.Degrees.Interpolation
import SumsOfProducts.Degrees.Phases

/-!
# Chains (Lemma 13.3)

A chain starts with the vector `β`. Each further vector is the link of `α` and the vector before it, multiplied by a
scalar `θ` and added to a mask. For `θ = 0` the further vectors are just the masks, so interpolation can put a chain in
the place of any long enough vector. For `θ ≠ 0` they halve the degree in `α`.

The paper makes one chain for each degree in `β`. Here the chain for the largest degree serves for the others too.
-/

noncomputable section

namespace SumsOfProducts.Degrees

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] {L V x τ : ℕ}

/-- The number `V*`, which exceeds the length of every vector of the chain. -/
def maxLength (L V : ℕ) : ℕ := (links L + 1) * (V + 1)

/-- The positions of the masks: one for each link and each entry. -/
abbrev Slot (L V : ℕ) : Type := Fin (links L) × Fin (maxLength L V)

/-- The masks `d`, with zeros at all other positions. -/
def maskAt (d : Slot L V → R) (τ l : ℕ) : R :=
  if h : τ < links L ∧ l < maxLength L V then d (⟨τ, h.1⟩, ⟨l, h.2⟩) else 0

/-- The vector `y_τ` of equation (13.1). Only its first `V + τ (V + 1)` entries are used. -/
def chainVector (x : ℕ) (α β : Fin V → R) (d : Slot L V → R) (θ : k) : (τ : ℕ) → ℕ → R
  | 0 => padded β
  | τ + 1 => fun l =>
    maskAt d τ l + θ • link (stride L x τ) α (fun i : Fin (V + τ * (V + 1)) => chainVector x α β d θ τ i) l

/-- The tuple `Y(α, β, d, θ)`: the vectors of the chain after the first, each in the place of its mask. -/
def chain (x : ℕ) (α β : Fin V → R) (d : Slot L V → R) (θ : k) (z : Slot L V) : R :=
  chainVector x α β d θ (z.1 + 1) z.2

variable {α β : Fin V → R} {d : Slot L V → R} {θ : k} {𝔄 : Subalgebra k R}

theorem chain_zero : chain x α β d (0 : k) = d := funext fun z => by
  simp only [chain, chainVector, zero_smul, add_zero]
  exact dite_eq_left ⟨z.1.2, z.2.2⟩

/-- The chain has low degree in `θ`. -/
theorem chain_mem_curves (z : Slot L V) : (fun θ : k => chain x α β d θ z) ∈ curves k R (links L) := by
  suffices ∀ τ l, (fun θ : k => chainVector x α β d θ τ l) ∈ curves k R τ from curves_mono z.1.2 (this _ _)
  intro τ
  induction τ with
  | zero => exact fun l => const_mem_curves (padded β l)
  | succ τ ih =>
    intro l
    simp only [chainVector, link, convolution]
    refine add_mem_curves (const_mem_curves _) (smul_mem_curves (sum_mem_curves fun i => sum_mem_curves fun j => ?_))
    have entry : (fun θ : k => padded (fun i : Fin (V + τ * (V + 1)) => chainVector x α β d θ τ i) j) ∈
        curves k R τ := by
      by_cases hj : j < V + τ * (V + 1)
      · simpa only [padded, dite_eq_left hj] using ih j
      · simpa only [padded, dite_eq_right hj] using const_mem_curves 1
    by_cases e : i + j = l
    · simpa only [ite_eq_left e, Nat.zero_add] using
        mul_mem_curves (const_mem_curves (δ := 0) (padded α i ^ stride L x τ)) entry
    · simpa only [ite_eq_right e] using const_mem_curves 0

theorem maskAt_mem (hd : ∀ z, d z ∈ 𝔄) (τ l : ℕ) : maskAt d τ l ∈ 𝔄 := by
  unfold maskAt
  split_ifs
  exacts [hd _, 𝔄.zero_mem]

/-- For someone who knows `α` and the masks, the chain is affine in `β`. -/
theorem chainVector_mem (hα : ∀ i, α i ∈ 𝔄) (hd : ∀ z, d z ∈ 𝔄) (τ l : ℕ) :
    chainVector x α β d θ τ l ∈ 𝔄.toSubmodule * aff k β := by
  have left : 𝔄.toSubmodule ≤ 𝔄.toSubmodule * aff k β := le_mul_of_one_le_right' one_le_aff
  have right : aff k β ≤ 𝔄.toSubmodule * aff k β := le_mul_of_one_le_left' one_le_subalgebra
  induction τ generalizing l with
  | zero => exact right (padded_mem β l)
  | succ τ ih =>
    have previous := aff_le (one_le_aff.trans right) fun i : Fin (V + τ * (V + 1)) => ih i
    have product :=
      mul_pow_le_subalgebra_mul (n := 1) (pow_le_subalgebra (n := stride L x τ) (aff_le_subalgebra hα)) previous
    rw [pow_one, pow_one] at product
    exact Submodule.add_mem _ (left (maskAt_mem hd τ l)) (Submodule.smul_mem _ θ (product (link_mem _ _)))

/-- Whoever knows `α`, `β` and the masks knows the chain. -/
theorem chain_mem (hα : ∀ i, α i ∈ 𝔄) (hβ : ∀ i, β i ∈ 𝔄) (hd : ∀ z, d z ∈ 𝔄) (z : Slot L V) :
    chain x α β d θ z ∈ 𝔄 :=
  mul_le_subalgebra le_rfl (aff_le_subalgebra hβ) (chainVector_mem hα hd _ _)

/-- **Lemma 13.3.** Where `β` and the chain may be used freely, a polynomial in `α` and `β` is the sum of one that has
half the degree in `α`, and one that has low degree in `β` for someone who knows `α` and the masks. -/
theorem chain_halves {W : Submodule k R} (hx : 0 < x) (hθ : θ ≠ 0) (hα : ∀ i, α i ∈ 𝔄) (hd : ∀ z, d z ∈ 𝔄)
    (hβ : aff k β ≤ W) (hW : ∀ z, chain x α β d θ z ∈ W) :
    Halves (2 ^ L) (maxLength L V) 𝔄 W (aff k α ^ halfDegree L x) (aff k β) := by
  let y (τ : ℕ) (i : Fin (V + τ * (V + 1))) : R := chainVector x α β d θ τ i
  have short {τ : ℕ} (hτ : τ ≤ links L) : V + τ * (V + 1) < maxLength L V := by
    have := Nat.mul_le_mul_right (V + 1) hτ
    rw [maxLength, Nat.succ_mul]
    omega
  have visible (τ : ℕ) (hτ : τ ≤ links L) : aff k (y τ) ≤ W := aff_le (one_le_aff.trans hβ) fun i => by
    obtain _ | τ := τ
    · exact hβ (padded_mem β i)
    · exact hW (⟨τ, hτ⟩, ⟨i, i.2.trans (short hτ)⟩)
  have start : aff k β ≤ aff k (y 0) := aff_le one_le_aff fun i => by
    rw [← padded_val β i]
    exact mem_aff (y 0) ⟨i, by omega⟩
  have linear (τ : ℕ) : aff k (y τ) ≤ 𝔄.toSubmodule * aff k β :=
    aff_le (one_le_aff.trans (le_mul_of_one_le_left' one_le_subalgebra)) fun i => chainVector_mem hα hd τ i
  refine halves_of_links (fun τ => aff k (y τ)) hx (Nat.zero_lt_of_lt (short le_rfl)) one_le_aff one_le_aff
    (aff_le_subalgebra hα) start visible linear fun τ hτ e i many room => ?_
  have longer : (τ + 1) * (V + 1) = τ * (V + 1) + (V + 1) := Nat.succ_mul _ _
  have := short (τ := τ + 1) hτ
  refine replace_by_link (γ := y τ) (by unfold stride; positivity)
    (le_trans (Nat.mul_le_mul_left _ (by omega)) room) (fun l hl => ?_) i
  -- Equation (13.2): the link is a multiple of the next vector minus its mask.
  have next : maskAt d τ l + θ • link (stride L x τ) α (y τ) l ∈ aff k (y (τ + 1)) :=
    mem_aff (y (τ + 1)) ⟨l, by omega⟩
  have mask : maskAt d τ l ∈ aff k α ^ stride L x τ * W := by
    have raise : W ≤ aff k α ^ stride L x τ * W := le_mul_of_one_le_left' one_le_aff_pow
    simpa only [add_sub_cancel_right] using Submodule.sub_mem _ (raise (visible (τ + 1) hτ next))
      (Submodule.smul_mem _ θ (mul_le_mul_right (visible τ hτ.le) _ (link_mem (l := l) α (y τ))))
  have both := Submodule.smul_mem _ θ⁻¹
    (Submodule.sub_mem_sup next (Submodule.mem_inf.2 ⟨show _ ∈ 𝔄.toSubmodule from maskAt_mem hd τ l, mask⟩))
  rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hθ, one_smul] at both

end SumsOfProducts.Degrees
