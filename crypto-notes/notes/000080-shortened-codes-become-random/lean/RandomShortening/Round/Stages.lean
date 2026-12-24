import RandomShortening.Round.SpreadOrCovered

/-!
# Stages (Section 2.5 and Lemma 10.7)

Suppose that, wherever a run stops, its kernel is nearly always caught by one of a few proper subspaces. One such subspace
is much larger than the kernel. But we can carry the run on to a later stage, at which the part that is in excess is all
there is, and catch the kernel again. Each stage removes a hundredth of the excess, so the intersection of `O(log D)` of
the subspaces is hardly larger than the kernel.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F : Type} [Field F] {K ω k : ℕ} {ν : Law (Fin K → F)}

namespace Stages

/-- The intersections of at most `i` subspaces from `S`. -/
def meets (S : Set (Submodule F (Fin K → F))) : ℕ → Set (Submodule F (Fin K → F))
  | 0 => {⊤}
  | i + 1 => ⋃ Φ ∈ meets S i, (Φ ⊓ ·) '' S ∪ {Φ}

theorem few_meets {S : Set (Submodule F (Fin K → F))} {τ : ℝ} (few : Few τ S) (hτ : 0 ≤ τ) :
    ∀ i : ℕ, Few (i * (τ + 1)) (meets S i)
  | 0 => (Few.singleton _).mono (by simp)
  | i + 1 => ((few_meets few hτ i).biUnion fun Φ _ => (few.image _).union ((Few.singleton Φ).mono hτ)).mono
      (by push_cast; linarith)

variable {p : Params F}

/-- The dimensions at which a run that has reached `ω` may stop next. -/
def IsStage (p : Params F) (ω k : ℕ) : Prop := k < ω ∧ ω ≤ k * p.D ^ 5

/-- The excess shrinks geometrically, provided that at every stage some continuation sends the excess onto everything and
is caught. -/
theorem exists_meet {S : Set (Submodule F (Fin K → F))} {ψ : Map F K ω} (onto : Function.Surjective ψ) (large : p.D ^ 5 ≤ ω)
    (next : ∀ k, IsStage p ω k → ∀ U : Submodule F (Fin ω → F), k + 3 * p.g ≤ finrank F U →
      ∃ χ : Map F ω k, U.map χ = ⊤ ∧ ∃ H ∈ S, LinearMap.ker (χ ∘ₗ ψ) ≤ H ∧ k ≤ 40 * codim H) (i : ℕ) :
    ∃ Φ ∈ meets S i, LinearMap.ker ψ ≤ Φ ∧ ((ω - codim Φ) * p.D ^ 4 ≤ ω ∨ (ω - codim Φ) * 100 ^ i ≤ ω * 99 ^ i) := by
  induction i with
  | zero => exact ⟨⊤, rfl, le_top, .inr (by omega)⟩
  | succ i ih =>
    obtain ⟨Φ, hΦ, inside, excess⟩ := ih
    by_cases done : (ω - codim Φ) * p.D ^ 4 ≤ ω
    · exact ⟨Φ, Set.mem_biUnion hΦ (.inr rfl), inside, .inl done⟩
    have dim : finrank F (Φ.map ψ) + codim Φ = ω := by
      have := (finrank_add_codim (Φ.map ψ)).trans (finrank_fin_fun F)
      rwa [← codim_comap onto, comap_map_eq, sup_eq_left.2 inside] at this
    have sizes := p.sizes
    have big : p.D < ω - codim Φ := Nat.lt_of_mul_lt_mul_right (a := p.D ^ 4) (by linarith [not_le.1 done])
    have stage : IsStage p ω ((ω - codim Φ) / 2) := ⟨by omega, (not_le.1 done).le.trans <| by
      rw [Nat.pow_succ' (n := 4), ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul_left _ (by omega : 3 ≤ p.D)))⟩
    obtain ⟨χ, full, H, hH, caught, proper⟩ := next _ stage (Φ.map ψ) (by omega)
    have transversal : Φ ⊔ H = ⊤ := by
      refine top_unique (le_trans ?_ (sup_le_sup_left caught Φ))
      rw [← comap_map_eq, map_comp, full, comap_top]
    have shrinks : 100 * (ω - codim (Φ ⊓ H)) ≤ 99 * (ω - codim Φ) := by
      have sum := finrank_sup_add_finrank_inf_eq Φ H
      rw [transversal, finrank_top] at sum
      have := finrank_add_codim Φ
      have := finrank_add_codim H
      have := finrank_add_codim (Φ ⊓ H)
      omega
    refine ⟨Φ ⊓ H, Set.mem_biUnion hΦ (.inl ⟨H, hH, rfl⟩),
      le_inf inside ((LinearMap.ker_le_ker_comp ψ χ).trans caught), .inr ?_⟩
    have := excess.resolve_left done
    have := Nat.mul_le_mul_right (100 ^ i) shrinks
    rw [pow_succ, pow_succ]
    linarith

theorem decay (p : Params F) : 99 ^ (400 * p.ℓ) * p.D ^ 4 ≤ 100 ^ (400 * p.ℓ) := by
  rw [p.D_eq, ← pow_mul, show 400 * p.ℓ = 100 * (p.ℓ * 4) by ring, pow_mul 99, pow_mul 100, ← mul_pow]
  exact Nat.pow_le_pow_left (by norm_num) _

end Stages

open Stages

/-- The probability that a run down to `k` stays in the class while its kernel escapes all the subspaces in `S` that have
codimension `k / 40` or more. -/
def escapePr (𝔅 : CodeClass F) (S : Set (Submodule F (Fin K → F))) (ν : Law (Fin K → F)) (k : ℕ) : ℝ :=
  runPr ν k fun ψ => ν.map ψ ∈ 𝔅 k ∧ ¬Caught {H ∈ S | k ≤ 40 * codim H} ψ

variable [Finite F] {p : Params F} {𝔅 : CodeClass F}

/-- **From loose subspaces to tight ones.** If at each stage `k` the kernel is nearly always caught by a subspace of
codimension `k / 40`, then with noticeable probability it is caught at `ω` by an intersection of a few of these that has
codimension nearly `ω`. -/
theorem Persistent.caught_by_meet (h : Persistent p 𝔅) (hν : ν ∈ 𝔅 K) (hK : K ≤ 2 ^ p.κ) (hω : ω < K) (large : p.D ^ 6 ≤ ω)
    {S : Set (Submodule F (Fin K → F))} (caught : ∀ k, IsStage p ω k → escapePr 𝔅 S ν k ≤ 2 * p.chance ^ 3) :
    p.chance ^ 3 ≤ runPr ν ω (Caught {Φ ∈ meets S (400 * p.ℓ) | ω ≤ codim Φ + ω / p.D ^ 4}) := by
  classical
  have pos := p.chance_pos
  have N_le {k} (hk : ω ≤ k * p.D ^ 5) : p.N ≤ k :=
    p.N_le_D.trans (Nat.le_of_mul_le_mul_right (by rw [← Nat.pow_succ']; exact large.trans hk) (Nat.pow_pos p.D_pos))
  -- Few runs down to `ω` have many continuations that escape.
  let escapes (k : ℕ) (ψ : Map F K ω) := p.chance / 2 ≤
    runPr (ν.map ψ) k fun χ => ν.map (χ ∘ₗ ψ) ∈ 𝔅 k ∧ ¬Caught {H ∈ S | k ≤ 40 * codim H} (χ ∘ₗ ψ)
  let stages := (range ω).filter (IsStage p ω)
  have rare : (runPr ν ω fun ψ => ∃ k ∈ stages, escapes k ψ) ≤ 2 ^ p.κ * (4 * p.chance ^ 2) := by
    refine (runPr_exists_le stages fun k hk => ?_).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    · have stage := (mem_filter.1 hk).2
      exact le_of_mul_le_mul_right
        (((runPr_comp hω.le stage.1.le _ _).trans (caught k stage)).trans_eq (by ring)) (half_pos pos)
    · exact_mod_cast (card_filter_le _ _).trans ((card_range ω).trans_le (hω.le.trans hK))
  -- All the others are caught.
  have split := (h.survives (N_le (Nat.le_mul_of_pos_right _ (Nat.pow_pos p.D_pos))) hω hK ν hν).trans <|
    runPr_le_add (E₁ := fun ψ => ∃ k ∈ stages, escapes k ψ)
      (E₂ := Caught {Φ ∈ meets S (400 * p.ℓ) | ω ≤ codim Φ + ω / p.D ^ 4}) fun ψ onto _ => by
    refine or_iff_not_imp_left.2 fun stays => ?_
    obtain ⟨Φ, hΦ, inside, excess⟩ := exists_meet (S := S) onto ((Nat.pow_le_pow_right p.D_pos (by decide)).trans large)
      (fun k stage U hU => by
        obtain ⟨χ, full, kept, fine⟩ := h.exists_onto_avoiding ‹ν.map ψ ∈ 𝔅 ω› (hω.le.trans hK) (N_le stage.2) U hU
          (not_le.1 fun many => stays ⟨k, mem_filter.2 ⟨mem_range.2 stage.1, stage⟩, many⟩)
        obtain ⟨H, ⟨hH, proper⟩, inside⟩ := not_not.1 (not_and.1 fine kept)
        exact ⟨χ, full, H, hH, inside, proper⟩) (400 * p.ℓ)
    have : ω - codim Φ ≤ ω / p.D ^ 4 := (Nat.le_div_iff_mul_le (Nat.pow_pos p.D_pos)).2 <| excess.elim id fun small =>
      Nat.le_of_mul_le_mul_right (le_trans (by linarith [Nat.mul_le_mul_left (ω - codim Φ) (decay p)]) small)
        (Nat.pow_pos (by decide))
    exact ⟨Φ, ⟨hΦ, by omega⟩, inside⟩
  have small := p.chance_small.1
  have : p.chance ≤ 1 / 8 := (le_mul_of_one_le_left pos.le (one_le_pow₀ one_le_two)).trans small
  linarith [mul_le_mul_of_nonneg_right small pos.le, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le this 2) pos.le]

end RandomShortening
