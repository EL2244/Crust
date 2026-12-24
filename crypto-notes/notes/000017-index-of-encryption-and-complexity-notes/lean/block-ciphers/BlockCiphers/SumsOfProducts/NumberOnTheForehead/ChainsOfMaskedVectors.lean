import Mathlib
import BlockCiphers.SumsOfProducts.NumberOnTheForehead.AdmissibleDegrees
import BlockCiphers.SumsOfProducts.NumberOnTheForehead.SpansOfCoefficients
import Foundations.Math.PolyFun

/-! A `chain` starts at a vector `β`, and each step convolves with powers of `α`, scales the result and adds a mask.
Using its entries, a polynomial of suitable degrees in `α` and `β` splits into a part with half the degree in `α`
and a part of small degree in `β` (`aff_pow_mul_le_chain`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {L V : ℕ}

/-- The number `R'` of steps that use the same exponent. -/
def phase (L : ℕ) : ℕ := 24 * (L + 1)

/-- The total number `R` of steps. -/
def steps (L : ℕ) : ℕ := (L + 1) * phase L

/-- The length `V_τ` that the vector has after `τ` steps. -/
def width (V : ℕ) : ℕ → ℕ
  | 0 => V
  | τ + 1 => V + width V τ + 1

theorem width_eq (V τ : ℕ) : width V τ = V + τ * (V + 1) := by
  induction τ with
  | zero => simp [width]
  | succ τ ih => rw [width, ih, Nat.succ_mul]; omega

theorem width_mono (V : ℕ) : Monotone (width V) := monotone_nat_of_le_succ fun τ => by rw [width]; omega

/-- The chain given by `y_0 = β` and `y_(τ+1) = d_(τ+1) + θ (1, α ^ (2 ^ s ρ₀)) ⋆ (1, y_τ)`. -/
def chain (L : ℕ) (α β : Fin V → R) (d : ∀ τ, Fin (width V (τ + 1)) → R) (θ : R) (ρ₀ : ℕ) :
    ∀ τ, Fin (width V τ) → R
  | 0 => β
  | τ + 1 => fun l => d τ l + θ * link α (chain L α β d θ ρ₀ τ) (2 ^ (τ / phase L) * ρ₀) l

variable {α β : Fin V → R} {d : ∀ τ, Fin (width V (τ + 1)) → R} {ρ₀ : ℕ}

theorem isPolyFun_link {V' n : ℕ} {γ : R → Fin V' → R} (hγ : ∀ j, IsPolyFun n fun θ => γ θ j) (ρ : ℕ)
    (l : Fin (V + V' + 1)) : IsPolyFun n fun θ => link α (γ θ) ρ l := by
  unfold link conv
  refine .sum fun i _ => .sum fun j _ => ?_
  split_ifs
  · refine .const_mul _ ?_
    induction j using Fin.cases with
    | zero => exact .const n 1
    | succ j => exact hγ j
  · exact .const n 0

theorem isPolyFun_chain (τ : ℕ) (l : Fin (width V τ)) : IsPolyFun τ fun θ => chain L α β d θ ρ₀ τ l := by
  induction τ with
  | zero => exact .const 0 (β l)
  | succ τ ih =>
    have hid : IsPolyFun 1 fun θ : R => θ := ⟨.X, Polynomial.natDegree_X_le, by simp⟩
    exact (IsPolyFun.const _ (d τ l)).add ((hid.mul (isPolyFun_link ih _ l)).mono (add_comm 1 τ).le)

theorem chain_succ (θ : K) (τ : ℕ) (l : Fin (width V (τ + 1))) :
    chain L α β d (algebraMap K R θ) ρ₀ (τ + 1) l =
      d τ l + θ • link α (chain L α β d (algebraMap K R θ) ρ₀ τ) (2 ^ (τ / phase L) * ρ₀) l := by
  rw [Algebra.smul_def, chain]

theorem chain_mem {A : Subalgebra K R} (θ : K) {τ : ℕ} (hα : ∀ i, α i ∈ A) (hd : ∀ τ' < τ, ∀ l, d τ' l ∈ A)
    (l : Fin (width V τ)) : chain L α β d (algebraMap K R θ) ρ₀ τ l ∈ A.toSubmodule * aff K β := by
  induction τ with
  | zero => exact le_mul_of_one_le_left' (one_le_toSubmodule A) (mem_aff β l)
  | succ τ ih =>
    have hlink : aff K α ^ (2 ^ (τ / phase L) * ρ₀) * aff K (chain L α β d (algebraMap K R θ) ρ₀ τ) ≤
        A.toSubmodule * aff K β :=
      mul_le_toSubmodule_mul (aff_pow_le_toSubmodule hα _)
        (aff_le.2 ⟨one_le_mul (one_le_toSubmodule A) (one_le_aff β), ih fun τ' h => hd τ' (by omega)⟩)
    rw [chain_succ]
    exact add_mem (le_mul_of_one_le_right' (one_le_aff β) (hd τ τ.lt_succ_self l))
      (Submodule.smul_mem _ θ (hlink (link_mem α _ _ l)))

section Graded

variable (B : Subalgebra K R) (U W : Submodule K R)

/-- The product of spaces `B U ^ p W ^ c`. -/
def graded (p c : ℕ) : Submodule K R := B.toSubmodule * U ^ p * W ^ c

variable {B U W} {p p' c c' : ℕ}

theorem graded_mono (hU : 1 ≤ U) (hW : 1 ≤ W) (hp : p ≤ p') (hc : c ≤ c') : graded B U W p c ≤ graded B U W p' c' :=
  mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_right' hU hp)) (pow_le_pow_right' hW hc)

theorem pow_le_graded (p : ℕ) : U ^ p ≤ graded B U W p 0 := by
  rw [graded, pow_zero, mul_one]
  exact le_mul_of_one_le_left' (one_le_toSubmodule B)

theorem mul_le_graded {X Y : Submodule K R} (hX : X ≤ graded B U W p c) (hY : Y ≤ graded B U W p' c') :
    X * Y ≤ graded B U W (p + p') (c + c') :=
  calc X * Y ≤ graded B U W p c * graded B U W p' c' := mul_le_mul' hX hY
    _ = B.toSubmodule * B.toSubmodule * U ^ (p + p') * W ^ (c + c') := by simp only [graded]; ring
    _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_toSubmodule le_rfl le_rfl) le_rfl) le_rfl

theorem pow_le_graded_mul {X : Submodule K R} (hX : X ≤ graded B U W p c) (k : ℕ) :
    X ^ k ≤ graded B U W (p * k) (c * k) := by
  induction k with
  | zero => exact pow_le_graded 0
  | succ k ih => exact (pow_succ X k).trans_le (mul_le_graded ih hX)

end Graded

section Descent

variable {A B : Subalgebra K R} {W : Submodule K R} {θ : K}

local notation "y" => chain L α β d (algebraMap K R θ) ρ₀
local notation "𝒬" p:max c:max => A.toSubmodule ⊓ graded B (aff K α) W p c

theorem aff_chain_le (hβ : ∀ i, β i ∈ B) (hW : 1 ≤ W) (hy : ∀ τ < steps L, ∀ l, y (τ + 1) l ∈ W) {τ : ℕ}
    (hτ : τ ≤ steps L) : aff K (y τ) ≤ graded B (aff K α) W 0 1 := by
  rw [graded, pow_zero, mul_one, pow_one]
  cases τ with
  | zero => exact (aff_le.2 ⟨one_le_toSubmodule B, hβ⟩).trans (le_mul_of_one_le_right' hW)
  | succ τ => exact (aff_le.2 ⟨hW, hy τ hτ⟩).trans (le_mul_of_one_le_left' (one_le_toSubmodule B))

/-- Each entry of `link α γ ρ` is a combination of entries of the next vector `γ'` and of the mask `m`. -/
theorem lin_link_le {V' ρ : ℕ} {γ : Fin V' → R} {m γ' : Fin (V + V' + 1) → R} (hθ : θ ≠ 0) (hW : 1 ≤ W)
    (h : ∀ l, γ' l = m l + θ • link α γ ρ l) (hm : ∀ l, m l ∈ A) (hγ : aff K γ ≤ graded B (aff K α) W 0 1)
    (hγ' : aff K γ' ≤ graded B (aff K α) W 0 1) : lin K (link α γ ρ) ≤ aff K γ' ⊔ 𝒬 ρ 1 := by
  refine lin_le.2 fun l => (Submodule.smul_mem_iff _ hθ).1 ?_
  have hlink : aff K α ^ ρ * aff K γ ≤ graded B (aff K α) W (ρ + 0) (0 + 1) := mul_le_graded (pow_le_graded ρ) hγ
  have hnext : aff K γ' ≤ graded B (aff K α) W ρ 1 := hγ'.trans (graded_mono (one_le_aff α) hW ρ.zero_le le_rfl)
  have hmask : m l ∈ graded B (aff K α) W ρ 1 := by
    rw [eq_sub_of_add_eq (h l).symm]
    exact sub_mem (hnext (mem_aff γ' l)) (Submodule.smul_mem _ θ (hlink (link_mem α γ ρ l)))
  rw [eq_sub_of_add_eq' (h l).symm]
  exact sub_mem (Submodule.mem_sup_left (mem_aff γ' l)) (Submodule.mem_sup_right ⟨hm l, hmask⟩)

/-- The inclusion for admissible triples, by downward induction on the number of steps. -/
theorem le_of_admissible {κ D : ℕ} (hθ : θ ≠ 0) (hρ : 1 ≤ ρ₀) (hκL : κ ≤ 2 ^ L) (hD : 6 * (L + 1) * (ρ₀ * κ) ≤ D)
    (hD' : 2 * D < phase L * (ρ₀ * κ)) (hα : ∀ i, α i ∈ A) (hd : ∀ τ < steps L, ∀ l, d τ l ∈ A)
    (hy : ∀ τ ≤ steps L, aff K (y τ) ≤ graded B (aff K α) W 0 1) (hW : 1 ≤ W) {τ e i p c : ℕ} (hτ : τ ≤ steps L)
    (h : Admissible κ ρ₀ D (τ / phase L) (τ % phase L) e i p) (hc : c + i = κ) :
    (𝒬 p c) * aff K α ^ e * aff K (y τ) ^ i ≤ graded B (aff K α) W (D / 2) κ ⊔
      (graded B (aff K α) W D κ ⊓ A.toSubmodule * aff K β ^ width V (steps L)) := by
  induction hn : steps L - τ using Nat.strong_induction_on generalizing τ e i p c with | _ n ih => ?_
  have hgraded {D' : ℕ} (hle : e + p ≤ D') : (𝒬 p c) * aff K α ^ e * aff K (y τ) ^ i ≤ graded B (aff K α) W D' κ :=
    (mul_le_graded (mul_le_graded inf_le_right (pow_le_graded e)) (pow_le_graded_mul (hy τ hτ) i)).trans
      (graded_mono (one_le_aff α) hW (by omega) (by omega))
  -- First case: small degree in `β`.
  rcases le_or_gt i (width V (steps L)) with hi | hi
  · refine le_sup_of_le_right (le_inf (hgraded h.degree) ?_)
    have hyA : aff K (y τ) ≤ A.toSubmodule * aff K β :=
      aff_le.2 ⟨one_le_mul (one_le_toSubmodule A) (one_le_aff β), chain_mem θ hα fun τ' h => hd τ' (by omega)⟩
    exact mul_le_toSubmodule_mul (mul_le_toSubmodule inf_le_left (aff_pow_le_toSubmodule hα e))
      ((pow_le_toSubmodule_mul_pow hyA i).trans (mul_le_mul' le_rfl (aff_pow_mono β hi)))
  have hs : τ / phase L ≤ L := h.exponent_le (by omega) hκL
  -- Second case: small degree in `α`.
  rcases lt_or_ge e (2 * (ρ₀ * κ)) with he | he
  · exact le_sup_of_le_left (hgraded (h.degree_le_half hs hD he))
  -- Third case: take a further step.
  have hlt : τ < steps L := (Nat.div_lt_iff_lt_mul (by simp [phase])).1 (Nat.lt_succ_of_le hs)
  set ρ := 2 ^ (τ / phase L) * ρ₀
  have hcost : ρ * i ≤ ρ₀ * κ := h.cost_le
  have hplay : ρ * (i + width V (τ + 1)) ≤ e := by
    have : ρ * width V (τ + 1) ≤ ρ * i := Nat.mul_le_mul_left _ ((width_mono V hlt).trans hi.le)
    rw [mul_add]
    omega
  have hstep : aff K α ^ e * aff K (y τ) ^ i ≤ aff K α ^ (e - ρ * i) * (aff K (y (τ + 1)) ⊔ 𝒬 ρ 1) ^ i :=
    (aff_pow_mul_le_link α (y τ) (Nat.mul_pos (Nat.two_pow_pos _) hρ) hplay).trans
      (mul_le_mul' le_rfl (pow_le_pow_left' (lin_link_le hθ hW (chain_succ θ τ) (hd τ hlt) (hy τ hτ) (hy _ hlt)) i))
  rw [mul_assoc]
  refine (mul_le_mul' le_rfl hstep).trans ((mul_assoc ..).symm.trans_le (mul_sup_pow_le ?_))
  rintro i' k rfl
  have hmasks : (𝒬 p c) * (𝒬 ρ 1) ^ k ≤ 𝒬 (p + ρ * k) (c + 1 * k) :=
    le_inf (mul_le_toSubmodule inf_le_left (pow_le_toSubmodule inf_le_left k))
      (mul_le_graded inf_le_right (pow_le_graded_mul inf_le_right k))
  calc (𝒬 p c) * aff K α ^ (e - ρ * (i' + k)) * aff K (y (τ + 1)) ^ i' * (𝒬 ρ 1) ^ k
      = (𝒬 p c) * (𝒬 ρ 1) ^ k * aff K α ^ (e - ρ * (i' + k)) * aff K (y (τ + 1)) ^ i' := by ring
    _ ≤ (𝒬 (p + ρ * k) (c + 1 * k)) * aff K α ^ (e - ρ * (i' + k)) * aff K (y (τ + 1)) ^ i' :=
      mul_le_mul' (mul_le_mul' hmasks le_rfl) le_rfl
    _ ≤ _ := ih _ (by omega) hlt ((h.step (hcost.trans (by omega))).succ_div_mod hD') (by omega) rfl

end Descent

/-- Here `α` and `d` lie in `A`, `β` lies in `B`, and both `1` and the chain lie in `W`. -/
theorem aff_pow_mul_le_chain {A B : Subalgebra K R} {W : Submodule K R} {θ : K} {κ D : ℕ} (hL : 1 ≤ L) (hθ : θ ≠ 0)
    (hκ : 1 ≤ κ) (hκL : κ ≤ 2 ^ L) (hD : 6 * (L + 1) * κ ≤ D) (hα : ∀ i, α i ∈ A)
    (hd : ∀ τ < steps L, ∀ l, d τ l ∈ A) (hβ : ∀ i, β i ∈ B) (hW : 1 ≤ W)
    (hy : ∀ τ < steps L, ∀ l, chain L α β d (algebraMap K R θ) (D / (6 * (L + 1) * κ)) (τ + 1) l ∈ W) :
    aff K α ^ D * aff K β ^ κ ≤ B.toSubmodule * aff K α ^ (D / 2) * W ^ κ ⊔
      (B.toSubmodule * aff K α ^ D * W ^ κ ⊓ A.toSubmodule * aff K β ^ width V (steps L)) := by
  set ρ₀ := D / (6 * (L + 1) * κ)
  have hpos : 0 < 6 * (L + 1) * κ := by positivity
  have hρ : 1 ≤ ρ₀ := Nat.div_pos hD hpos
  have hlow : 6 * (L + 1) * (ρ₀ * κ) ≤ D := le_of_eq_of_le (by ring) (Nat.div_mul_le_self D (6 * (L + 1) * κ))
  have hhigh : 2 * D < phase L * (ρ₀ * κ) :=
    calc 2 * D < 2 * (6 * (L + 1) * κ * (ρ₀ + 1)) := by gcongr; exact Nat.lt_mul_div_succ D hpos
      _ ≤ 2 * (6 * (L + 1) * κ * (ρ₀ + ρ₀)) := by gcongr
      _ = phase L * (ρ₀ * κ) := by rw [phase]; ring
  have hone : 1 ≤ A.toSubmodule ⊓ graded B (aff K α) W 0 0 := le_inf (one_le_toSubmodule A) (pow_le_graded 0)
  refine .trans ?_ (le_of_admissible (τ := 0) hθ hρ hκL hlow hhigh hα hd (fun _ => aff_chain_le hβ hW hy) hW
    (Nat.zero_le _) (by simpa using Admissible.start κ ρ₀ D) (zero_add κ))
  exact mul_le_mul' (le_mul_of_one_le_left' hone) le_rfl

end Pke.Keys.Forehead
