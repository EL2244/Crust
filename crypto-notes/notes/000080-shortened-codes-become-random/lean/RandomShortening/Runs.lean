import RandomShortening.Basic.Naming
import RandomShortening.Bias.LongSums

/-!
# Runs, lasting structure and lists

A *run* of shortenings takes a code from dimension `K` down to `ω`. It draws `K - ω` rows and applies to every row one
linear map that kills those drawn. This file defines the two notions that the two halves of the proof are about: a
property of codes that *persists* under runs, and one that lets an observer write a short *list* of the rows.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F : Type} [Field F] {K ω k : ℕ}

variable (F) in
/-- Linear maps from dimension `K` to dimension `ω`. -/
abbrev Map (K ω : ℕ) : Type := (Fin K → F) →ₗ[F] (Fin ω → F)

/-- The probability that a run down to dimension `ω` has, in some basis, a map with the property `E`. -/
def runPr (ν : Law (Fin K → F)) (ω : ℕ) (E : Map F K ω → Prop) : ℝ :=
  (ν.iid (Fin (K - ω))).pr fun u => ∃ ψ : Map F K ω, Function.Surjective ψ ∧ (∀ i, ψ (u i) = 0) ∧ E ψ

variable (F) in
/-- A property of codes, in every dimension. -/
abbrev CodeClass : Type := ∀ K : ℕ, Set (Law (Fin K → F))

/-- A property of codes of small bias that survives every run with a noticeable probability. -/
structure Persistent (p : Params F) (𝔅 : CodeClass F) : Prop where
  smallBias : ∀ {K}, ∀ ν ∈ 𝔅 K, SmallBias F p.β ν
  survives : ∀ {K ω}, p.N ≤ ω → ω < K → K ≤ 2 ^ p.κ → ∀ ν ∈ 𝔅 K, p.chance ≤ runPr ν ω fun ψ => ν.map ψ ∈ 𝔅 ω

/-- `Ω` is a list of at most `2 ^ D` vectors that holds all but a fraction `D / K` of the rows. -/
structure HasList (p : Params F) (ν : Law (Fin K → F)) (Ω : Finset (Fin K → F)) : Prop where
  short : #Ω ≤ 2 ^ p.D
  misses : ν.pr (· ∉ Ω) ≤ p.D / K

/-- A list for each code of the class can be named in `D` bits per dimension. -/
def ShortLists (p : Params F) (𝔅 : CodeClass F) : Prop := ∀ K : ℕ, K ≤ 2 ^ p.κ → CanName (p.D * K) (𝔅 K) (HasList p)

variable {ν : Law (Fin K → F)}

theorem runPr_mono {E E' : Map F K ω → Prop} (h : ∀ ψ : Map F K ω, Function.Surjective ψ → E ψ → E' ψ) :
    runPr ν ω E ≤ runPr ν ω E' :=
  Law.pr_mono _ fun _ ⟨ψ, onto, kills, hE⟩ => ⟨ψ, onto, kills, h ψ onto hE⟩

theorem runPr_le_add {E E₁ E₂ : Map F K ω → Prop} (h : ∀ ψ : Map F K ω, Function.Surjective ψ → E ψ → E₁ ψ ∨ E₂ ψ) :
    runPr ν ω E ≤ runPr ν ω E₁ + runPr ν ω E₂ :=
  Law.pr_le_add _ fun _ ⟨ψ, onto, kills, hE⟩ => (h ψ onto hE).imp (⟨ψ, onto, kills, ·⟩) (⟨ψ, onto, kills, ·⟩)

theorem runPr_exists_le {ι : Type} (I : Finset ι) {E : ι → Map F K ω → Prop} {ε : ℝ} (h : ∀ i ∈ I, runPr ν ω (E i) ≤ ε) :
    (runPr ν ω fun ψ => ∃ i ∈ I, E i ψ) ≤ #I * ε :=
  (Law.pr_exists_mem_le_card_mul _ I h).trans' <|
    Law.pr_mono _ fun _ ⟨ψ, onto, kills, i, hi, hE⟩ => ⟨i, hi, ψ, onto, kills, hE⟩

/-- A run down to `k` is a run down to `ω` followed by a run of the shortened code. -/
theorem runPr_comp (hω : ω ≤ K) (hk : k ≤ ω) (E : Map F K k → Prop) (ε : ℝ) :
    (runPr ν ω fun ψ => ε ≤ runPr (ν.map ψ) k fun χ => E (χ ∘ₗ ψ)) * ε ≤ runPr ν k E := by
  classical
  let split : Fin (K - k) ≃ Fin (K - ω) ⊕ Fin (ω - k) := (finCongr (by omega)).trans finSumFinEquiv.symm
  conv_rhs => rw [runPr, Law.iid, ← Law.pi_map_comp (fun _ => ν) split.injective, Law.pi_sumElim, Law.pr_map, Law.pr_bind]
  rw [runPr, Law.pr_eq, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun u => ?_
  split_ifs with first
  · obtain ⟨ψ, onto, kills, rest⟩ := first
    rw [runPr, Law.iid, Law.pi_map (fun _ => ν) fun _ => ψ, Law.pr_map] at rest
    rw [one_mul, Law.pr_map]
    refine rest.trans (Law.pr_mono _ fun v ⟨χ, onto', kills', hE⟩ => ⟨χ ∘ₗ ψ, onto'.comp onto, fun i => ?_, hE⟩)
    show χ (ψ (Sum.elim u v (split i))) = 0
    rcases split i with j | j
    · simp [kills j]
    · exact kills' j
  · exact (zero_mul ε).trans_le (Law.pr_nonneg _ _)

variable [Finite F] {p : Params F} {𝔅 : CodeClass F}

/-- Some run keeps a persistent property, sends a large subspace onto everything, and avoids a rare event. -/
theorem Persistent.exists_onto_avoiding (h : Persistent p 𝔅) (hν : ν ∈ 𝔅 K) (hK : K ≤ 2 ^ p.κ) (hk : p.N ≤ k)
    (U : Submodule F (Fin K → F)) (large : k + 3 * p.g ≤ finrank F U) {E : Map F K k → Prop}
    (rare : runPr ν k E < p.chance / 2) : ∃ χ : Map F K k, U.map χ = ⊤ ∧ ν.map χ ∈ 𝔅 k ∧ ¬E χ := by
  have sizes := p.sizes
  have dim := (finrank_add_codim U).trans (finrank_fin_fun F)
  have kept := h.survives hk (by omega) hK ν hν
  have spans := (h.smallBias ν hν).pr_not_span_le (ι := Fin (K - k)) U (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega)
  obtain ⟨u, -, ⟨χ, onto, kills, mem⟩, fine⟩ := Law.exists_of_pr_lt _ <|
    ((Law.pr_or_le _ _ _).trans_lt (add_lt_add_of_le_of_lt spans rare)).trans_le
      (kept.trans' (by linarith [p.chance_small.2]))
  refine ⟨χ, top_unique ?_, mem, fun hE => fine (.inr ⟨χ, onto, kills, hE⟩)⟩
  rw [← LinearMap.range_eq_top.2 onto, LinearMap.range_eq_map, map_le_iff_le_comap, comap_map_eq,
    ← not_not.1 (not_or.1 fine).1]
  exact sup_le_sup_left (span_le.2 (Set.range_subset_iff.2 kills)) U

theorem Persistent.exists_onto (h : Persistent p 𝔅) (hν : ν ∈ 𝔅 K) (hK : K ≤ 2 ^ p.κ) (hω : p.N ≤ ω)
    (U : Submodule F (Fin K → F)) (large : ω + 3 * p.g ≤ finrank F U) :
    ∃ ψ : Map F K ω, U.map ψ = ⊤ ∧ ν.map ψ ∈ 𝔅 ω :=
  (h.exists_onto_avoiding hν hK hω U large (E := fun _ => False) (by simpa [runPr] using p.chance_pos)).imp
    fun _ h => ⟨h.1, h.2.1⟩

end RandomShortening
