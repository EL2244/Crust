import ArbitraryGates.Definitions
import ArbitraryGates.Background.Characters

/-! # Luck with one bit is as useful as luck with all the words (Section 5.2)

Regard a predictor of the inner product ⟨f x, z⟩ as a function of `z`. Its squared Fourier coefficients form a
probability distribution, which a signed sum samples with two copies of the predictor. The sample is a guess of `f x`,
and its chance of being right is at least the square of the correlation. From here on, a predictor is treated like a
lucky circuit. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {α β α' β' ω : Type} [Strings α] [Strings β] [Strings α'] [Strings β'] [Strings ω] {L T W j k s μ : ℕ}

/-- A signed sum of size `s` that behaves like an honest randomized circuit: its weights are probabilities. -/
structure IsGuesser (G : α → β → ℝ) (s : ℕ) : Prop where
  cheap : IsSignedSum (fun p : α × β => G p.1 p.2) s
  nonneg : ∀ x y, 0 ≤ G x y
  norm : NormLE G 1

/-- The input and the output may be rewired. -/
theorem IsGuesser.rewire {G : α → β → ℝ} (h : IsGuesser G s) (f : α' → α) (g : β' → β) (injective : Injective g)
    (input : HasCirc f 0 := by gates) (output : HasCirc g 0 := by gates) : IsGuesser (fun x y => G (f x) (g y)) s where
  cheap := h.cheap.comp (g := fun p : α' × β' => (f p.1, g p.2)) (t := 0) (by gates)
  nonneg _ _ := h.nonneg _ _
  norm := h.norm.comp f injective

theorem IsGuesser.side_by_side {G : α → β → ℝ} (h : IsGuesser G s) (Λ : Type) [Fintype Λ] :
    IsGuesser (tensor Λ G) (Fintype.card Λ * (s + 2)) where
  cheap := isSignedSum_tensor Λ h.cheap
  nonneg _ _ := prod_nonneg fun _ _ => h.nonneg _ _
  norm := (NormLE.side_by_side fun _ : Λ => h.norm).mono (by simp)

/-- On a uniform input, some guesser of size `s` finds the value of `f` with a probability of at least `1 / 2 ^ μ`. -/
def HasLuckyGuesser (f : α → β) (s μ : ℕ) : Prop := ∃ G, IsGuesser G s ∧ 1 / 2 ^ μ ≤ (unif α).ex fun x => G x (f x)

theorem HasLuckyGuesser.mono {f : α → β} {s' μ' : ℕ} (h : HasLuckyGuesser f s μ) (size : s ≤ s') (luck : μ ≤ μ') :
    HasLuckyGuesser f s' μ' :=
  h.imp fun _ h => ⟨⟨h.1.cheap.mono size, h.1.nonneg, h.1.norm⟩, (half_pow_le luck).trans h.2⟩

/-- **Fourier sampling.** A predictor of ⟨f x, z⟩ gives a guesser of `f x`, whose luck is the squared correlation. -/
theorem fourier_sampling [Fintype β] (f : α → β) {predictor : α × β → F2} (circuit : HasCirc predictor s)
    (correlated : 1 / 2 ^ μ ≤ |(unif α).ex fun x => coefficient (fun z => bitSign (predictor (x, z))) (f x)|) :
    HasLuckyGuesser f (2 * s + 6 * len β + 6) (2 * μ) := by
  have sign : IsSignedSum (fun p : (α × β) × β => bitSign (predictor (p.1.1, p.2))) s := .sign (by gates)
  have amplitude := (sign.mul (isSignedSum_character (fun p : (α × β) × β => p.1.2) fun p => p.2)).average
  have guesser : IsGuesser (fun x y => coefficient (fun z => bitSign (predictor (x, z))) y ^ 2)
      (2 * s + 6 * len β + 6) :=
    { cheap := ((amplitude.mul amplitude).congr fun p => sq _).mono (by omega)
      nonneg _ _ := sq_nonneg _
      norm := .of_sum fun x => by
        simp only [abs_of_nonneg (sq_nonneg (_ : ℝ)), parseval]
        exact Law.ex_le_const _ fun z => by rw [sq, bitSign_mul_self] }
  exact ⟨_, guesser, ((half_pow_le_sq correlated).trans_eq (sq_abs _)).trans (Law.ex_sq_le _ _)⟩

/-- A predictor of the sorting form gives a lucky guesser of the sorted words. -/
theorem guesser_of_predictor {predictor : Keys L j T × Words L j T × Words L j T → F2} (circuit : HasCirc predictor s)
    (correlated : 1 / 2 ^ μ ≤ correlation predictor (sortingForm L j T)) :
    HasLuckyGuesser (sortBlocks L j T) (2 * s + 6 * len (Words L j T) + 6) (2 * μ) := by
  refine fourier_sampling _ (predictor := fun p => predictor (p.1.1, p.1.2, p.2)) (by gates) (correlated.trans_eq ?_)
  simp only [correlation, coefficient, ex_unif_pair, bitSign_add, sortingForm, character_pi, character_bit, bitSign_sum]

/-! ## More blocks -/

/-- Sorting blocks of `W` words by keys of `k` bits, for any set of blocks. -/
def sortEach (Block : Type) (W k : ℕ) (ω : Type)
    (x : (Block → Fin W → Word k) × (Block → Fin W → ω)) : Block → Fin W → ω :=
  fun t => sortBlock (x.1 t) (x.2 t)

/-- Copies of a guesser on independent inputs are just as lucky for their length. -/
theorem HasLuckyGuesser.copies {Copy Block Block' : Type} [Fintype Copy] [Fintype Block] [Fintype Block']
    (h : HasLuckyGuesser (sortEach Block W k ω) s μ) (e : Copy × Block ≃ Block') :
    HasLuckyGuesser (sortEach Block' W k ω) (Fintype.card Copy * (s + 2)) (Fintype.card Copy * μ) := by
  obtain ⟨G, guesser, lucky⟩ := h
  -- Each copy gets its part of the blocks.
  let parts (γ : Type) : (Block' → γ) ≃ (Copy → Block → γ) := (e.symm.arrowCongr (.refl γ)).trans (Equiv.curry _ _ γ)
  let inputs :=
    ((parts (Fin W → Word k)).prodCongr (parts (Fin W → ω))).trans (Equiv.arrowProdEquivProdArrow Copy _ _).symm
  have all := (guesser.side_by_side Copy).rewire (α' := (Block' → Fin W → Word k) × (Block' → Fin W → ω))
    (fun x l => (fun t => x.1 (e (l, t)), fun t => x.2 (e (l, t))))
    (fun (Y : Block' → Fin W → ω) l t => Y (e (l, t))) (parts _).injective
  refine ⟨_, all, ?_⟩
  calc _ = ∏ _l : Copy, (1 : ℝ) / 2 ^ μ := by rw [prod_const, card_univ, pow_mul', ← one_div_pow]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => lucky
    _ = _ := (ex_unif_prod fun (_ : Copy) x => G x (sortEach Block W k ω x)).symm
    _ = _ := (ex_unif_equiv inputs _).symm

end ArbitraryGates
