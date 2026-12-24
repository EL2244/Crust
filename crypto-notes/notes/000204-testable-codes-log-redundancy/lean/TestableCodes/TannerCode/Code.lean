import Tanner.Twists.Code
import TestableCodes.TannerCode.Expansion

/-!
# The Tanner code (Section 3.3)

On each left coset of `Hₖ = F³` a codeword is a polynomial of a special form: its exponents leave the binary digits in
one of three parts unused. Raising to a power of `2` only rotates the digits, so a product of `r` such powers still has
low degree after a change of variables, and hence few zeros. The surprise is that the code has constant rate.
-/

noncomputable section

namespace TestableCodes
open Finset Tanner

/-- A choice of the three **local codes**, for products of `r` factors with at most a fraction `δ` of zeros. It is a
partition `J` of the digits such that any `r` shifts of one part share `L` consecutive digits. -/
structure LocalCodes (F : Type) [Field F] [Fintype F] [Alphabet F] (r : ℕ) (δ : ℝ) where
  L : ℕ
  J : ZMod (bits F) → ZMod 3
  runs : Twists.SharesRuns J r L
  runs_long : 12 * r / 2 ^ L ≤ δ
  r_pos : 0 < r
  δ_le : δ ≤ 1 / 100

namespace LocalCodes
variable {F : Type} [Field F] [Fintype F] [Alphabet F] {r ν : ℕ} {δ : ℝ} (Λ : LocalCodes F r δ) {k : ZMod 3}

/-! ## The local codes -/

/-- The local code `Λₖ` on `F³`. -/
def code (k : ZMod 3) : LinearCode F (Fin 3 → F) := Twists.localCode F (Fin 3) Λ.J k

include Λ in
theorem δ_pos : 0 < δ := lt_of_lt_of_le (by have := Λ.r_pos; positivity) Λ.runs_long

theorem one_mem : (fun _ => 1) ∈ Λ.code k :=
  Submodule.subset_span ⟨fun _ _ => 1, fun _ => .const 1, by simp⟩

/-- The local codes are closed under affine substitutions. -/
theorem comp_mem {f : (Fin 3 → F) → F} (hf : f ∈ Λ.code k) {φ : (Fin 3 → F) → Fin 3 → F}
    (affine : ∀ i, HasDegreeLE (fun x => φ x i) 1) : (fun x => f (φ x)) ∈ Λ.code k :=
  Twists.comp_mem_localCode affine f hf

/-- **Lemma 3.7, the degree.** After a change of variables, the words of a local code have degree at most `δ q`. -/
theorem low_degree (k : ZMod 3) :
    ∃ y d : ℕ, d ≤ δ * Fintype.card F ∧ Λ.code k ≤ lowDegreeIn (fun x i => x i ^ 2 ^ y) d := by
  obtain ⟨y, run⟩ := Λ.runs k fun _ => (0 : ℕ)
  refine ⟨y.val, _, ?_, fun f hf => Twists.frobeniusTwist_localCode_le Alphabet.card_eq (run ⟨0, Λ.r_pos⟩)
    (Submodule.subset_span ⟨f, hf, by simp⟩)⟩
  have one_le : (1 : ℝ) ≤ r := Nat.one_le_cast.2 Λ.r_pos
  calc ((2 ^ bits F / 2 ^ Λ.L * 12 : ℕ) : ℝ)
    _ ≤ (2 ^ bits F : ℕ) / (2 ^ Λ.L : ℕ) * 12 := by rw [Nat.cast_mul, Nat.cast_ofNat]; gcongr; exact Nat.cast_div_le
    _ = 12 * 1 / 2 ^ Λ.L * Fintype.card F := by rw [Alphabet.card_eq]; push_cast; ring
    _ ≤ δ * Fintype.card F := by gcongr; exact le_trans (by gcongr) Λ.runs_long

/-- **Lemma 3.7, the distance.** Take a sum of products of at most `r` words of a local code, where the `p`th factor is
raised to the power `2 ^ s p`. It vanishes everywhere, or on at most a fraction `δ` of `F³`. -/
theorem few_zeros_of_products {M ι : Type} [Fintype M] [Fintype ι] (few : Fintype.card ι ≤ r) (c : M → F) (s : ι → ℕ)
    {f : M → ι → (Fin 3 → F) → F} (hf : ∀ m p, f m p ∈ Λ.code k) {x₀ : Fin 3 → F}
    (nonzero : ∑ m, c m * ∏ p, f m p x₀ ^ 2 ^ s p ≠ 0) :
    ((unif (Fin 3 → F)).pr fun x => ∑ m, c m * ∏ p, f m p x ^ 2 ^ s p = 0) ≤ δ := by
  classical
  let σ := (Fintype.equivFin ι).symm
  have runs : Twists.SharesRuns Λ.J (Fintype.card ι) Λ.L := fun k t =>
    (Λ.runs k (Function.extend (Fin.castLE few) t 0)).imp fun y h p => by
      simpa only [(Fin.castLE_injective few).extend_apply] using h (p.castLE few)
  have product : (∑ m, c m • fun x => ∏ p, f m p x ^ 2 ^ s p) ∈ ∏ p, frobeniusTwist (Λ.code k) (s (σ p)) := by
    rw [prod_eq_span]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ <| Submodule.subset_span
      ⟨_, fun p => Submodule.subset_span ⟨_, hf m (σ p), rfl⟩, funext fun x => (σ.prod_comp _).symm⟩
  rw [show (∑ m, c m • fun x => ∏ p, f m p x ^ 2 ^ s p) = fun x => ∑ m, c m * ∏ p, f m p x ^ 2 ^ s p by
    ext x; simp] at product
  have heavy := Twists.relDistance_product_localCode Alphabet.card_eq runs k _ _ product
    fun zero => nonzero (congrFun zero x₀)
  rw [← le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos), hammingNorm, ← pr_unif, Law.pr_not] at heavy
  have : 12 * (Fintype.card ι : ℝ) / 2 ^ Λ.L ≤ 12 * r / 2 ^ Λ.L := by gcongr
  linarith [Λ.runs_long]

/-- In particular the local codes have relative distance at least `1 - δ`. -/
theorem few_zeros {f : (Fin 3 → F) → F} (hf : f ∈ Λ.code k) {x₀ : Fin 3 → F} (nonzero : f x₀ ≠ 0) :
    ((unif (Fin 3 → F)).pr fun x => f x = 0) ≤ δ := by
  simpa using Λ.few_zeros_of_products (M := Unit) (ι := Unit) Λ.r_pos (fun _ => 1) (fun _ => 0) (fun _ _ => hf)
    (x₀ := x₀) (by simpa using nonzero)

/-! ## The code -/

variable (ν) in
/-- The code `𝒜ₖ` (Definition 3.8) has a word of `Λₖ` on every left coset of `Hₖ`. The Tanner code `𝒜` is the
intersection of the three. -/
def left (k : ZMod 3) : LinearCode F (G F ν) := tannerCode (fun g x => g * heis k x) fun _ => Λ.code k

theorem mem_left {f : G F ν → F} : f ∈ Λ.left ν k ↔ ∀ g, (fun x => f (g * heis k x)) ∈ Λ.code k := Iff.rfl

theorem translate_mem_left {f : G F ν → F} (hf : f ∈ Λ.left ν k) (h : G F ν) : (fun g => f (h * g)) ∈ Λ.left ν k :=
  fun g => by simpa only [mul_assoc] using hf (h * g)

/-- **Lemma 3.9.** Some word of `𝒜` has linearly independent left translates by a subgroup of index at most `q ^ 12`. -/
theorem exists_independent_translates (ν : ℕ) : ∃ (P : Subgroup (G F ν)) (f : G F ν → F),
    P.index ≤ Fintype.card F ^ 12 ∧ (∀ k, f ∈ Λ.left ν k) ∧ LinearIndependent F fun (p : P) g => f (p * g) := by
  obtain ⟨x, sum⟩ := Twists.exists_sum_Φ_ne_zero (m := 3 * ν) Alphabet.card_eq Λ.J
  have index : (Twists.deep F (3 * ν)).index ≤ Fintype.card F ^ 12 := by
    have size := Twists.card_group_le (F := F) (m := 3 * ν)
    rw [← Nat.card_eq_fintype_card, ← (Twists.deep F (3 * ν)).index_mul_card, Nat.card_eq_fintype_card] at size
    exact Nat.le_of_mul_le_mul_right size Fintype.card_pos
  have independent := Twists.linearIndependent_translates
    (IsPGroup.to_subgroup (G := Twists.group F (3 * ν)) G.isPGroup _) sum
  exact ⟨Twists.deep F (3 * ν), fun g => Twists.Φ Λ.J (x * mat g), index,
    fun k g => Twists.translate_Φ_mem_code x (k, g),
    .of_comp (LinearMap.funLeft F F (Subtype.val : Twists.deep F (3 * ν) → _)) independent⟩

end LocalCodes

end TestableCodes
