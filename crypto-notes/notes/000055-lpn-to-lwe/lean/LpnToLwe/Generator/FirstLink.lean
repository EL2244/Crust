import LpnToLwe.Generator.HardCore
import LpnToLwe.Generator.Tree
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.OneWay.ManyBits
import Shared.Probability.LeftoverHash
import Shared.Probability.RandomLinear

/-!
# One more bit

Step 3 of Proposition 14.4. On the regular hard core, a random linear map takes a few more than `i` pseudorandom bits
from the input `σ`, even given the image `y`, by the Goldreich–Levin theorem. A second one takes nearly `ℓ - i` bits
from `y`, by the leftover hash lemma. Together these are more than `ℓ` bits. (The paper's matrices `A₂` and `A₃` are one
matrix here.)
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Finset Matrix

variable {P : Type} [Fintype P] {ℓ m s S t : ℕ} {f : (P → F2) → Str ℓ → Str m}

/-- A key and two matrices, written as one string. -/
def publish {a₁ a₂ : ℕ} (k : P → F2) (A : Fin a₁ → Str m) (B : Fin a₂ → Str ℓ) :
    P ⊕ Fin a₁ × Fin m ⊕ Fin a₂ × Fin ℓ → F2 := Sum.elim k (Sum.elim (fun p => A p.1 p.2) fun p => B p.1 p.2)

/-- The link with the output `(A y, B σ)`, for public uniform matrices `A` and `B`. -/
@[reducible] def hashLink (f : (P → F2) → Str ℓ → Str m) (μ : Law ((P → F2) × Str ℓ)) (a₁ a₂ : ℕ) :
    Link ℓ (Fin a₁ ⊕ Fin a₂) where
  Pub := P ⊕ Fin a₁ × Fin m ⊕ Fin a₂ × Fin ℓ
  law := (unif _).bind fun A => μ.bind fun z => law fun B => (publish z.1 A B, z.2)
  out pub σ := Sum.elim (fun i => ∑ j, pub (.inr (.inl (i, j))) * f (fun p => pub (.inl p)) σ j)
    fun i => ∑ j, pub (.inr (.inr (i, j))) * σ j

variable {μ : Law ((P → F2) × Str ℓ)} {a₁ a₂ : ℕ}

/-- Each output bit is a running sum, for which `f` is run once for each bit of the image. -/
theorem hashLink_computable (h : ComputableIn f S t) :
    ComputableIn (hashLink f μ a₁ a₂).out (S + 3) ((m + ℓ) * (t + 2) + 1) := by
  rintro Y A pub seed hp hs (i | i)
  · have term (j : Fin m) := (h (pub := fun y p => pub y (.inl p)) (bitsOf_subset.2 fun _ => hp ⟨_, rfl⟩) hs j).trans
      (.op (· * ·) (.inr (.inl (hp ⟨.inr (.inl (i, j)), rfl⟩))) (.inr (.inr rfl)))
    exact (Computes.longSum univ term).le le_rfl (by rw [card_fin]; nlinarith)
  · have term (j : Fin ℓ) := Computes.op (· * ·) (.inr (hp ⟨.inr (.inr (i, j)), rfl⟩)) (.inr (hs ⟨j, rfl⟩))
    exact (Computes.longSum univ term).le (by omega) (by rw [card_fin]; nlinarith)

/-- If the input is hard to find and the image is spread out, first `B σ` and then `A y` can be made uniform. -/
theorem hashLink_hides {M s' : ℕ} {ε p δ : ℝ} (hM : 0 < M) (size : s + a₁ * (m + 1) ≤ s')
    (hidden : Unpredictable (μ.map fun z => ((z.1, f z.1 z.2), z.2)) (glSize ℓ s' M) ε)
    (spread : ∀ g : (P → F2) → Str m, (μ.pr fun z => g z.1 = f z.1 z.2) ≤ p)
    (error : a₂ * glError ℓ M (2 ^ a₂ * ε) + √(2 ^ a₁ * p) / 2 ≤ δ) : (hashLink f μ a₁ a₂).Hides s (δ + δ) := by
  have goldreichLevin := Unpredictable.mulVec (ι := Fin ℓ) (by rwa [Fintype.card_fin]) hM a₂
  have leftover := leftover_hash_given (κ := unif (Matrix (Fin a₁) (Fin m) F2)) isUniversalHash_mulVec μ
    (fun z => f z.1 z.2) Prod.fst spread
  have hash (A : Fin a₁ → Str m) : HasCirc (fun x : (((P → F2) × Str m) × (Fin a₂ → Str ℓ)) × Str a₂ =>
      (publish x.1.1.1 A x.1.2, Sum.elim (fun i => ∑ j, A i j * x.1.1.2 j) x.2)) (a₁ * (m + 1)) := by
    have linear := IsAffine.hasCirc (f := fun (y : Str m) (i : Fin a₁) => ∑ j, A i j * y j) (by fun_prop)
    exact (HasCirc.share (linear.comp_proj IsProj.id.fst.fst.snd)
      (g := fun x : ((((P → F2) × Str m) × (Fin a₂ → Str ℓ)) × Str a₂) × Str a₁ =>
        (publish x.1.1.1.1 A x.1.1.2, Sum.elim x.2 x.1.2))
      (IsProj.hasCirc (s := 0) (by unfold publish; fun_prop))).mono (by simp)
  have inputReplaced := Indist.bind (unif _) fun A => Indist.map goldreichLevin (hash A) size
  have imageReplaced := leftover.bind_left fun x => (unif (Fin a₂ → Str ℓ)).bind fun B =>
    law fun v : Str a₂ => (publish x.2.1 x.1 B, Sum.elim x.2.2 v)
  refine Link.hides_of_pseudorandom (ν := (hashLink f μ a₁ a₂).law.map Prod.fst)
    (((inputReplaced.trans imageReplaced.indist).trans (.of_eq ?_)).mono le_rfl (by simpa using error))
  rw [show unif (Fin a₁ ⊕ Fin a₂ → F2) = (unif _).bind fun u => (unif _).map (Sum.elim u) by
    simp only [unif_fun]; exact Law.pi_sumElim _]
  exact Law.bind_congr (unif (Fin a₁ → Str m)) fun A => Law.bind_congr μ fun z =>
    Law.bind_comm (unif (Str a₁)) (unif (Fin a₂ → Str ℓ)) fun u B =>
      law fun v : Str a₂ => (publish z.1 A B, Sum.elim u v)

/-- The error of the Goldreich–Levin theorem for `a ≤ R` bits, if the input is guessed with probability `R⁻⁸`. -/
theorem glError_le {a R : ℕ} (two : 2 ≤ R) (hℓ : ℓ + 1 ≤ R) (ha : a ≤ R) :
    a * glError ℓ (R ^ 2) (1 / R ^ 8) ≤ 2 / R := by
  have hℓ' : (ℓ + 1 : ℝ) ≤ R := mod_cast hℓ
  have two' : (2 : ℝ) ≤ R := mod_cast two
  calc _ ≤ R * (1 / R ^ 2 + R * (R * (R ^ 2) ^ 2) * (1 / R ^ 8) : ℝ) := by
        rw [glError, Nat.cast_pow]
        gcongr ?_ * (_ + ?_ * ?_ * _)
        · exact Nat.cast_le.2 ha
        · nlinarith [show (1 : ℝ) ≤ (R ^ 2) ^ 2 from one_le_pow₀ (one_le_pow₀ (by linarith))]
    _ = 2 / R := by field_simp; ring

/-- **Step 3.** A weakly one-way function gives a link with `ℓ + 1` output bits. All losses are powers of
`R = 2 ^ ρ`. -/
theorem hasLink_of_oneWayFamily {keys : Law (P → F2)} {R ρ : ℕ} (hR : R = 2 ^ ρ) (two : 2 ≤ R) (hℓ : ℓ + 1 ≤ R)
    (hm : m ≤ R) (ht : t ≤ R) (computable : ComputableIn f S t)
    (hard : OneWayFamily keys f (R ^ 40) (1 - (ℓ + 1) / R)) :
    HasLink ℓ R (ℓ + 1) (6 / R) (Fintype.card P + (ℓ + 1) * (m + ℓ)) (ℓ + (S + 3)) ((m + ℓ) * (t + 2) + 1) := by
  have short : ℓ ≤ R := by omega
  have two' : (2 : ℝ) ≤ R := mod_cast two
  have size : R ^ 12 * (2 * glSize ℓ (R + R * (m + 1)) (R ^ 2) + m * t + 2 * m + 3 * ℓ) ≤ R ^ 40 := by
    unfold glSize; monomial_bound two
  obtain ⟨μ, i, hidden, spread⟩ := exists_regular_core (t := R ^ 12) (s := glSize ℓ (R + R * (m + 1)) (R ^ 2))
    (fun A hA => hard A (hA.mono (by simpa using size))) computable.hasCirc (by positivity) (by positivity)
  have power : (2 : ℝ) ^ (i + ρ * 3) = 2 ^ i * R ^ 3 := by simp [hR, pow_add, pow_mul]
  have guessed : (2 : ℝ) ^ (i + ρ * 3) * (R * (1 / (R ^ 12 : ℕ) / 2 ^ i)) = 1 / R ^ 8 := by
    rw [power, Nat.cast_pow]; field_simp
  -- A fixed guess of the input is right with probability `2 ^ (-ℓ)`, so there is room for the hash of the image.
  obtain ⟨a, total⟩ : ∃ a, a + (i + ρ * 3) = ℓ + 1 := by
    have guess := μ.pr_exists_le_card_mul_const (E := fun σ z => σ = z.2) fun σ => hidden _ (IsProj.const σ).hasCirc
    rw [μ.pr_eq_one fun z => ⟨z.2, rfl⟩, show (Fintype.card (Str ℓ) : ℝ) = 2 ^ ℓ by simp] at guess
    have := (guessed.trans_le (div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))).trans guess
    have := (pow_le_pow_iff_right₀ one_lt_two).1 (le_of_mul_le_mul_right this (by positivity))
    exact ⟨ℓ + 1 - (i + ρ * 3), by omega⟩
  have inputError := glError_le two hℓ (show i + ρ * 3 ≤ R by omega)
  have imageError : 2 ^ a * (R * (2 ^ (i + 1) / 2 ^ ℓ)) = (2 / R : ℝ) ^ 2 := by
    rw [show (2 : ℝ) ^ a = 2 ^ (ℓ + 1) / (2 ^ i * R ^ 3) by rw [← power, ← total, pow_add _ a]; field_simp]
    field_simp; ring
  have hides := hashLink_hides (s := R) (a₁ := a) (a₂ := i + ρ * 3) (δ := 2 / R + 2 / R / 2) (by positivity)
    (by gcongr; omega) hidden spread (by rw [guessed, imageError, Real.sqrt_sq (by positivity)]; linarith)
  refine (hides.hasLink ((hashLink_computable computable).inPlace le_rfl) le_rfl le_rfl).mono (by simp [total])
    (le_of_eq (by ring)) ?_ le_rfl
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_add (ℓ + 1)]
  gcongr _ + (?_ * _ + ?_ * _) <;> omega

end LpnToLwe
