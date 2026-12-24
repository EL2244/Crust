import RandomShortening.Round.Link

/-!
# Types, and the tower of a chain of links (Lemma 10.3)

The maps of a tower are chosen independently of each other, while the map of a run is known to work only for the code
that it came from. To get round this we sort the codes into *types*, so finely that whatever a sequence of maps between
lists does for one code it does for all codes of its type.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F : Type} [Field F] {p : Params F} {𝔅 : CodeClass F} {K k e : ℕ} {σ f h s : ℝ}

/-- All the advice that the observer ever needs. -/
structure Book (p : Params F) (𝔅 : CodeClass F) (e : ℕ) (f : ℝ) where
  page : ∀ K, Set (Advice F K)
  few : ∀ K : ℕ, K ≤ 2 ^ p.κ → Few (p.D ^ 15 * K) (page K)
  short : ∀ K ≤ 2 ^ p.κ, ∀ Y ∈ page K, #Y.list ≤ 2 ^ p.D
  fits : ∀ K ≤ 2 ^ p.κ, ∀ ν ∈ 𝔅 K, ∃ Y ∈ page K, Fits p e f ν Y

theorem State.nonempty_book (S : State p 𝔅 σ e f) : Nonempty (Book p 𝔅 e f) := by
  choose! page few fits used using fun K hK => ((S.advice K hK).mono (S.cost_le K)).exists_few
  exact ⟨page, few, fun K hK Y hY => (used K hK Y hY).elim fun _ h => h.2.hasList.short, fits⟩

namespace Book

variable (B : Book p 𝔅 e f)

/-- The tests of depth `d`: apply up to `d` maps between lists, and check some advice against the result. -/
def tests : ℕ → ∀ K, Set ((Fin K → F) → ℝ)
  | 0, K => ⋃ Y ∈ B.page K, Y.tests p
  | d + 1, K => (⋃ Y ∈ B.page K, Y.tests p) ∪
      ⋃ k ∈ Set.Icc 1 K, ⋃ Y ∈ B.page K, ⋃ Y' ∈ B.page k, ⋃ ψ ∈ {ψ | Joins Y.list Y'.list ψ}, (· ∘ ψ) '' tests d k

theorem tests_bounded (d K : ℕ) : ∀ t ∈ B.tests d K, ∀ x, 0 ≤ t x ∧ t x ≤ p.D := by
  induction d generalizing K with simp only [tests, Set.mem_union, Set.mem_iUnion]
  | zero => exact fun t ⟨Y, _, ht⟩ => Y.tests_bounded t ht
  | succ d ih =>
    rintro t (⟨Y, -, ht⟩ | ⟨k, -, -, -, -, -, ψ, -, t, ht, rfl⟩) x
    exacts [Y.tests_bounded t ht x, ih k t ht _]

theorem subset_tests (d : ℕ) {Y : Advice F K} (hY : Y ∈ B.page K) : Y.tests p ⊆ B.tests d K := fun _ ht =>
  match d with
  | 0 => Set.mem_biUnion hY ht
  | _ + 1 => .inl (Set.mem_biUnion hY ht)

theorem few_tests (d : ℕ) (pos : 1 ≤ K) (hK : K ≤ 2 ^ p.κ) : Few ((d + 1) * (p.D ^ 16 * K)) (B.tests d K) := by
  induction d generalizing K with
    (have own := (B.few K hK).biUnion (T := Advice.tests p) fun _ _ => Few.pair _ _
     have : (1 : ℝ) ≤ K := by exact_mod_cast pos
     have := p.absorb 0 1 K
     have := p.absorb 1 15 K
     have := p.absorb 15 16 K)
  | zero => exact own.mono (by push_cast; linarith)
  | succ d ih =>
    have : 0 ≤ (d : ℝ) * (p.D ^ 16 * K) := by positivity
    have deeper := ((Few.numbers K).subset (S' := Set.Icc 1 K) fun _ => And.right).biUnion fun k hk =>
      have le : (k : ℝ) ≤ K := Nat.cast_le.2 hk.2
      have hk' := hk.2.trans hK
      (B.few K hK).biUnion fun Y hY => ((B.few k hk').mono (σ' := p.D ^ 15 * K) (by gcongr)).biUnion fun Y' hY' =>
        (few_joins (B.short K hK Y hY) (B.short k hk' Y' hY')).biUnion fun ψ _ =>
          ((ih hk.1 hk').mono (σ' := (d + 1) * (p.D ^ 16 * K)) (by gcongr)).image (· ∘ ψ)
    exact ((own.mono (by linarith)).union deeper).mono (by push_cast; linarith)

/-- The type of `ν₀`: the codes of the class that no test of depth `d` tells from it. -/
def type (d : ℕ) (ν₀ : Law (Fin K → F)) : Set (Law (Fin K → F)) :=
  {ν ∈ 𝔅 K | Alike (B.tests d K) ((p.D : ℝ)⁻¹ ^ 52) ν ν₀}

/-- There are few types. -/
theorem canName_type {d : ℕ} (hd : d ≤ p.m) (large : p.D ^ 55 ≤ K) (hK : K ≤ 2 ^ p.κ) :
    CanName (p.D ^ 126 * K) (𝔅 K) fun ν 𝓕 => 𝓕 ∈ B.type d '' 𝔅 K ∧ ν ∈ 𝓕 := by
  have pos : 1 ≤ K := (Nat.pow_pos p.D_pos).trans_le large
  have few : Few (p.D ^ 17 * K : ℕ) (B.tests d K) := (B.few_tests d pos hK).mono <| by
    have : d + 1 ≤ p.D := by have := p.sizes; unfold Params.m at hd; omega
    exact_mod_cast (Nat.mul_le_mul_right (p.D ^ 16 * K) this).trans_eq (by ring)
  refine (((B.few K hK).canName (B.fits K hK)).bind (σ' := p.D ^ (2 * 52 + 4) * (p.D ^ 17 * K : ℕ)) fun Y => ?_).mono ?_
  · exact (canName_alike (fun ν hν => hν.2.hasList) few (Nat.mul_pos (Nat.pow_pos p.D_pos) pos) (B.tests_bounded d K) 52
      large).map (B.type d) fun ν hν ν₀ ⟨h₀, alike⟩ => ⟨⟨ν₀, h₀.1, rfl⟩, hν.1, alike⟩
  · push_cast
    linarith [p.absorb 0 15 K, p.absorb 15 125 K, p.absorb 125 126 K, K.cast_nonneg (α := ℝ)]

variable [Finite F]

/-- A map that takes one code of a type into another type takes everything close to the first close to the second. -/
theorem alike_map (persistent : Persistent p 𝔅) (large : p.D ^ 2 ≤ k) (hk : k ≤ K) (hK : K ≤ 2 ^ p.κ) {d : ℕ} {δ : ℝ}
    {ν₀ ν ρ : Law (Fin K → F)} {ν₁ : Law (Fin k → F)} {ψ : Map F K k} (before : ν ∈ B.type (d + 1) ν₀)
    (after : ν.map ψ ∈ B.type d ν₁) (close : Alike (B.tests (d + 1) K) δ ρ ν₀) :
    Alike (B.tests d k) (δ + 2 * (p.D : ℝ)⁻¹ ^ 52) (ρ.map ψ) ν₁ := by
  intro t ht
  obtain ⟨Y, hY, fits⟩ := B.fits K hK ν before.1
  obtain ⟨Y', hY', fits'⟩ := B.fits k (hk.trans hK) _ after.1
  have joins := fits.hasList.joins fits'.hasList ((persistent.smallBias ν before.1).flat p.β_pos.le) large hk
  have test : t ∘ ψ ∈ B.tests (d + 1) K := .inr <| Set.mem_biUnion ⟨(Nat.pow_pos p.D_pos).trans_le large, hk⟩ <|
    Set.mem_biUnion hY <| Set.mem_biUnion hY' <| Set.mem_biUnion joins ⟨t, ht, rfl⟩
  have h₁ : |(ρ.map ψ).ex t - ν₀.ex (t ∘ ψ)| ≤ δ := close _ test
  have h₂ : |(ν.map ψ).ex t - ν₀.ex (t ∘ ψ)| ≤ _ := before.2 _ test
  have h₃ := after.2 t ht
  rw [abs_le] at *
  constructor <;> linarith

/-- **A chain of `m` links is a tower.** The rows of layer `j` can have any flat distribution that is close to the type at
that layer. -/
theorem exists_tower (persistent : Persistent p 𝔅) (dim : ℕ → ℕ) (center : ∀ j, Law (Fin (dim j) → F))
    (large : ∀ j ≤ p.m, p.D ^ 53 ≤ dim j) (small : ∀ j ≤ p.m, dim j ≤ 2 ^ p.κ) (mem : ∀ j ≤ p.m, center j ∈ 𝔅 (dim j))
    (descends : ∀ j < p.m, dim (j + 1) ≤ dim j)
    (linked : ∀ j < p.m, Linked p h s (B.type (p.m - j) (center j)) (B.type (p.m - (j + 1)) (center (j + 1)))) :
    ∃ T : Tower p e ((p.D : ℝ)⁻¹ ^ 50) (f + 4) h s, T.dim = dim := by
  have (K : ℕ) : Nonempty (Advice F K) := ⟨∅, ⊥, Law.pure 0⟩
  choose! maps spread takes using linked
  choose! Y hY fits using fun j hj => B.fits _ (small j hj) _ (mem j hj)
  let drift (j : ℕ) : ℝ := j * (2 * (p.D : ℝ)⁻¹ ^ 52)
  let rows (j : ℕ) := {ν | Flat F p.β ν ∧ Alike (B.tests (p.m - j) (dim j)) (drift j) ν (center j)}
  have near {j} (hj : j ≤ p.m) {ν} (hν : ν ∈ rows j) (t) (ht : t ∈ (Y j).tests p) :
      ν.ex t ≤ (center j).ex t + (p.D : ℝ)⁻¹ ^ 51 := by
    have : (2 * j : ℝ) ≤ p.D := by have := p.sizes; unfold Params.m at hj; norm_cast; omega
    have small := mul_le_mul_of_nonneg_right this (p.inv_pow_pos 52).le
    have : p.D * (p.D : ℝ)⁻¹ ^ 52 = (p.D : ℝ)⁻¹ ^ 51 := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ p.D_pos_real.ne', one_mul]
    have : ν.ex t - (center j).ex t ≤ j * (2 * (p.D : ℝ)⁻¹ ^ 52) := (abs_le.1 (hν.2 t (B.subset_tests _ (hY j hj) ht))).2
    linarith
  refine ⟨{
    dim, rows, maps, spread
    list := fun j => (Y j).list
    Θ := fun j => (Y j).predictor.Θ
    top := ⟨center 0, (persistent.smallBias _ (mem 0 p.m.zero_le)).flat p.β_pos.le, fun t _ => by simp [drift]⟩
    onto := fun j hj ψ hψ => (takes j hj ψ hψ).1
    short := fun j hj => (fits j hj).hasList.short
    excess := fun j hj => (fits j hj).predicts.excess
    flat := fun _ _ _ => And.left
    feeds := fun j hj ρ hρ μ support => ?feeds
    misses := fun j hj ν hν => ?misses
    entropy := fun j hj ν hν => ?entropy }, rfl⟩
  case feeds =>
    refine ⟨Flat.bind fun ψ hψ => hρ.1.map (takes j hj ψ (support hψ)).1, fun t ht => ?_⟩
    rw [Law.ex_bind, ← μ.ex_const ((center (j + 1)).ex t), ← Law.ex_sub]
    refine (μ.abs_ex_le _).trans (μ.ex_le_const_support fun ψ hψ => ?_)
    obtain ⟨-, ν, before, after⟩ := takes j hj ψ (support hψ)
    have close := hρ.2
    rw [show p.m - j = p.m - (j + 1) + 1 by omega] at before close
    exact (B.alike_map persistent ((Nat.pow_le_pow_right p.D_pos (by decide)).trans (large _ hj)) (descends j hj)
      (small j hj.le) before after close t ht).trans_eq (by simp only [drift]; push_cast; ring)
  case misses =>
    have := near hj hν _ (.inl rfl)
    rw [ex_missTest, ex_missTest] at this
    linarith [(fits j hj).hasList.misses_le 52 (large j hj), p.absorb_inv 50 51, p.absorb_inv 50 52, p.inv_pow_pos 50]
  case entropy =>
    linarith [entropy_label_le_value ν (Y j).predictor (fits j hj).hasList.short, near hj hν _ (.inr rfl),
      (fits j hj).predicts.value, p.absorb_inv 0 51]

end Book

end RandomShortening
