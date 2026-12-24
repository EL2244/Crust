import RandomShortening.Round.Ascent
import RandomShortening.Round.Stages

/-!
# There are many ways to shorten (Sections 2.2 and 2.5)

A family of codes that is hard to predict is taken, by a spread set of maps, into another such family in a smaller
dimension. Otherwise its kernels would be few, and the kernel remembers its rows.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F : Type} [Field F] {p : Params F} {𝔅 : CodeClass F} {K k e : ℕ} {σ f h s : ℝ}

/-- The observer's knowledge between rounds. In every dimension, `σ` bits per dimension buy advice with excess `e` and
value `f` for any code of the class. -/
structure State (p : Params F) (𝔅 : CodeClass F) (σ : ℝ) (e : ℕ) (f : ℝ) : Prop where
  persistent : Persistent p 𝔅
  one_le : 1 ≤ e
  cheap : σ ≤ p.D ^ 15
  advice : ∀ K : ℕ, K ≤ 2 ^ p.κ → CanName (σ * K) (𝔅 K) (Fits p e f)

/-- No affordable description predicts the codes of `𝓕` to within `h` bits modulo a small subspace. -/
def Hard (p : Params F) (h : ℝ) (𝓕 : Set (Law (Fin K → F))) : Prop :=
  ¬CanName (p.D ^ 20 * K) 𝓕 (Predicts p (K / p.D ^ 4) h)

/-- There is a spread set of maps, each of which takes some code of `𝓕` to a code of `𝓕'`. -/
def Linked (p : Params F) (h s : ℝ) (𝓕 : Set (Law (Fin K → F))) (𝓕' : Set (Law (Fin k → F))) : Prop :=
  ∃ Ψ : Finset (Map F K k), Spread p h s Ψ ∧ ∀ ψ ∈ Ψ, Function.Surjective ψ ∧ ∃ ν ∈ 𝓕, ν.map ψ ∈ 𝓕'

/-- The dimensions `K` and `k` are so far apart, and so far above the excess, that all that can be said about a code in
dimension `k` is cheap in dimension `K`. -/
structure LongRun (p : Params F) (e K k : ℕ) : Prop where
  top : K ≤ 2 ^ p.κ
  long : k * p.D ^ 130 ≤ K
  bottom : e * p.D ^ 100 ≤ k

theorem LongRun.excess_le (run : LongRun p e K k) : e ≤ k / p.D ^ 4 :=
  (Nat.le_div_iff_mul_le (Nat.pow_pos p.D_pos)).2 (p.gap 4 run.bottom)

theorem LongRun.cheap (run : LongRun p e K k) (c : ℕ) (hc : c < 130 := by decide) : 100 * ((p.D : ℝ) ^ c * k) ≤ K :=
  (p.absorb c 130 k hc).trans (by rw [mul_comm]; exact_mod_cast run.long)

namespace State

theorem cost_le (S : State p 𝔅 σ e f) (K : ℕ) : σ * K ≤ p.D ^ 15 * K := mul_le_mul_of_nonneg_right S.cheap K.cast_nonneg

variable [Finite F] (S : State p 𝔅 σ e f)
include S

/-- Codes with few kernels are predictable. -/
theorem of_few_kernels (run : LongRun p e K k) (hh : h ∈ Set.Icc 0 (p.D : ℝ)) {kernels : Set (Submodule F (Fin K → F))}
    (few : Few ((h + 7) * K) kernels) (tight : ∀ Φ ∈ kernels, k ≤ codim Φ + k / p.D ^ 4) :
    CanName (p.D ^ 16 * K) {ν ∈ 𝔅 K | p.chance ^ 3 ≤ runPr ν k (Caught kernels)} (Predicts p k (h + p.loss f)) := by
  obtain ⟨kernels, rfl, card⟩ := few.exists_finset
  refine (((S.advice K run.top).subset (Set.sep_subset _ _)).bind (σ' := 3 * p.D * K) fun Y => ?_).mono
    (by linarith [S.cost_le K, p.absorb 0 1 K, p.absorb 1 15 K, p.absorb 15 16 K, K.cast_nonneg (α := ℝ)])
  rw [Params.loss, ← add_assoc]
  exact (kernel_remembers p run.top (S.one_le.trans run.excess_le) (Nat.div_mul_le_self _ _) (p.gap 4 run.long)
    (by linarith [hh.1]) (by linarith [hh.2, p.D_large_real]) Y.list Y.predictor kernels card tight).subset
    fun ν ⟨⟨hν, caught⟩, fits⟩ =>
      ⟨S.persistent.smallBias ν hν, fits.hasList, fits.predicts.mono run.excess_le le_rfl, caught⟩

variable {types : Set (Set (Law (Fin k → F)))}

/-- Codes that reach a predictable type are predictable. -/
theorem of_easy_types (run : LongRun p e K k) (hh : h ∈ Set.Icc 0 (p.D : ℝ)) (few : Few (p.D ^ 126 * k) types) :
    CanName ((σ + p.D ^ 13) * K)
      {ν ∈ 𝔅 K | p.chance ^ 3 ≤ runPr ν k fun ψ => ν.map ψ ∈ 𝔅 k ∧ ∃ 𝓕' ∈ types, ν.map ψ ∈ 𝓕' ∧ ¬Hard p h 𝓕'}
      (Fits p k (h + p.loss f)) := by
  -- Below, name the old advice, the type, and a predictor for the type.
  have below : CanName (σ * k + (p.D ^ 126 * k + p.D ^ 20 * k)) {ν ∈ 𝔅 k | ∃ 𝓕' ∈ types, ν ∈ 𝓕' ∧ ¬Hard p h 𝓕'}
      (Fits p (k / p.D ^ 4) h) :=
    ((S.advice k ((p.le_of_gap run.long).trans run.top)).subset (Set.sep_subset _ _)).bind fun Y =>
      (few.canName (R := fun ν 𝓕' => ν ∈ 𝓕' ∧ ¬Hard p h 𝓕') fun _ hν => hν.1.2).bind fun 𝓕' => .of_nonempty fun _ easy =>
        ((not_not.1 easy.2.2).subset fun _ hν => hν.2.1).map (⟨Y.list, ·⟩) fun _ hν _ hP => ⟨hν.1.2.hasList, hP⟩
  replace below := below.mono (σ' := 2 * K)
    (by linarith [S.cost_le k, run.cheap 15, run.cheap 20, run.cheap 126, K.cast_nonneg (α := ℝ)])
  rw [add_mul]
  refine ((S.advice K run.top).subset (Set.sep_subset _ _)).bind fun Y => ?_
  exact ((ascent run.top (S.one_le.trans run.excess_le) (Nat.div_mul_le_self _ _) (p.gap 4 run.long) hh.1 hh.2 below Y).map
    (⟨Y.list, ·⟩) fun _ hν _ hP => Fits.mk hν.2.1.hasList hP).subset fun ν ⟨⟨hν, reaches⟩, fits⟩ =>
      ⟨S.persistent.smallBias ν hν, ⟨fits.hasList, fits.predicts.mono run.excess_le le_rfl⟩, reaches⟩

variable {𝓕 : Set (Law (Fin K → F))}

/-- Suppose that `𝓕` is linked to no hard type in dimension `k`. Then, apart from predictable codes, the kernel of a run down
to `k` is nearly always caught by one of a few proper subspaces. -/
theorem caught_of_not_linked (run : LongRun p e K k) (hh : h ∈ Set.Icc 0 (p.D : ℝ)) (h𝓕 : 𝓕 ⊆ 𝔅 K)
    (few : Few (p.D ^ 126 * k) types) (cover : ∀ ν ∈ 𝔅 k, ∃ 𝓕' ∈ types, ν ∈ 𝓕')
    (unlinked : ∀ 𝓕' ∈ types, Hard p h 𝓕' → ¬Linked p h s 𝓕 𝓕') :
    ∃ loose, Few ((s + 5) * K) loose ∧
      CanName (p.D ^ 17 * K) {ν ∈ 𝓕 | 2 * p.chance ^ 3 < escapePr 𝔅 loose ν k} (Predicts p k (h + p.loss f)) := by
  have hk := p.le_of_gap run.long
  have large : p.D ≤ K := by simpa using (p.pow_le_of_gap 1 S.one_le run.bottom).trans hk
  have K_pos : (1 : ℝ) ≤ K := by exact_mod_cast p.D_pos.trans_le large
  let hard := {𝓕' ∈ types | Hard p h 𝓕'}
  have few_hard : Few K hard := (few.subset (Set.sep_subset _ _)).mono (by linarith [run.cheap 126])
  choose! tight loose few_tight few_loose is_tight is_loose covered using fun 𝓕' (h' : 𝓕' ∈ hard) =>
    covered_of_not_spread p (h := h) (s := s) hk large {ψ | Function.Surjective ψ ∧ ∃ ν ∈ 𝓕, ν.map ψ ∈ 𝓕'}
      (fun _ => And.left) fun Ψ sub spread => unlinked 𝓕' h'.1 h'.2 ⟨Ψ, spread, fun _ hψ => sub hψ⟩
  refine ⟨⋃ 𝓕' ∈ hard, loose 𝓕', (few_hard.biUnion few_loose).mono (by linarith), ?_⟩
  -- A run that is not caught reaches an easy type or has one of the few tight kernels.
  have by_type := ((S.of_easy_types run hh few).map Advice.predictor fun _ _ _ => Fits.predicts).mono (σ' := p.D ^ 16 * K)
    (by linarith [S.cost_le K, p.absorb 0 13 K, p.absorb 13 15 K, p.absorb 15 16 K])
  have by_kernel := S.of_few_kernels run hh ((few_hard.biUnion few_tight).mono (by linarith))
    (by simpa only [Set.mem_iUnion, forall_exists_index] using fun Φ 𝓕' h' => is_tight 𝓕' h' Φ)
  refine ((by_type.union by_kernel).mono (by linarith [p.absorb 0 16 K, p.absorb 16 17 K])).subset fun ν ⟨hν, escapes⟩ => ?_
  refine (le_or_le_of_add_le_add ((two_mul _).symm.trans_le (escapes.le.trans (runPr_le_add ?_)))).imp
    (⟨h𝓕 hν, ·⟩) (⟨h𝓕 hν, ·⟩)
  rintro ψ onto ⟨kept, free⟩
  obtain ⟨𝓕', type, mem⟩ := cover _ kept
  by_cases h' : Hard p h 𝓕'
  · rcases covered 𝓕' ⟨type, h'⟩ ψ ⟨onto, ν, hν, mem⟩ with ⟨Φ, hΦ, inside⟩ | ⟨H, hH, inside⟩
    · exact .inr ⟨Φ, Set.mem_biUnion ⟨type, h'⟩ hΦ, inside⟩
    · exact (free ⟨H, ⟨Set.mem_biUnion ⟨type, h'⟩ hH, is_loose 𝓕' ⟨type, h'⟩ H hH⟩, inside⟩).elim
  · exact .inl ⟨kept, 𝓕', type, mem, h'⟩

/-- **A hard family is linked to a hard type lower down.** The hardness drops by the loss of one run, and the dimension
by at most a factor `D ^ 135`. The types can be any families, as long as they are few and cover the class. -/
theorem exists_link {b : ℕ} (hK : K ≤ 2 ^ p.κ) (long : b * p.D ^ 135 ≤ K) (bottom : e * p.D ^ 100 ≤ b) (h_le : h ≤ p.D)
    (s_nonneg : 0 ≤ s) (s_le : 400 * p.ℓ * (s + 7) ≤ h) (types : ∀ k, Set (Set (Law (Fin k → F))))
    (typed : ∀ k, b ≤ k → k ≤ K → CanName (p.D ^ 126 * k) (𝔅 k) fun ν 𝓕' => 𝓕' ∈ types k ∧ ν ∈ 𝓕')
    (h𝓕 : 𝓕 ⊆ 𝔅 K) (hard : Hard p (h + p.loss f) 𝓕) :
    ∃ k, b ≤ k ∧ k ≤ K ∧ ∃ 𝓕' ∈ types k, Hard p h 𝓕' ∧ Linked p h s 𝓕 𝓕' := by
  by_contra none
  have hh : h ∈ Set.Icc 0 (p.D : ℝ) := ⟨le_trans (by positivity) s_le, h_le⟩
  set ω := b * p.D ^ 5 with hω
  have b_le : b ≤ ω := p.le_of_gap le_rfl
  have run {k} (hb : b ≤ k) (hk : k ≤ ω) : LongRun p e K k :=
    ⟨hK, (Nat.mul_le_mul_right _ hk).trans (le_of_eq_of_le (by rw [hω]; ring) long), bottom.trans hb⟩
  have first := run b_le le_rfl
  have large : p.D ^ 6 ≤ ω := p.pow_le_of_gap 6 S.one_le first.bottom
  have ω_lt : ω < K := ((Nat.lt_mul_iff_one_lt_right ((Nat.pow_pos p.D_pos).trans_le large)).2
    (Nat.one_lt_pow (by decide) (lt_of_lt_of_le (by decide) p.D_large))).trans_le first.long
  have K_pos : (1 : ℝ) ≤ K := by exact_mod_cast Nat.zero_lt_of_lt ω_lt
  have small : ω ≤ K / p.D ^ 4 := (Nat.le_div_iff_mul_le (Nat.pow_pos p.D_pos)).2 (p.gap 4 first.long)
  let stages := {k | Stages.IsStage p ω k}
  have few_stages : Few K stages := (Few.numbers K).subset fun k hk => (hk.1.trans ω_lt).le
  -- At each stage, a few subspaces catch the kernels of all but some predictable codes.
  have at_stage (k) (hk : k ∈ stages) : ∃ loose, Few ((s + 5) * K) loose ∧
      CanName (p.D ^ 17 * K) {ν ∈ 𝓕 | 2 * p.chance ^ 3 < escapePr 𝔅 loose ν k} (Predicts p k (h + p.loss f)) := by
    have hb : b ≤ k := Nat.le_of_mul_le_mul_right hk.2 (Nat.pow_pos p.D_pos)
    have hkK := (hk.1.trans ω_lt).le
    obtain ⟨used, few, cover, are_types⟩ := (typed k hb hkK).exists_few
    exact S.caught_of_not_linked (run hb hk.1.le) hh h𝓕 few (fun ν hν => (cover ν hν).imp fun _ h => ⟨h.1, h.2.2⟩)
      fun 𝓕' h' hard' linked => none ⟨k, hb, hkK, 𝓕', (are_types 𝓕' h').elim fun _ h => h.2.1, hard', linked⟩
  choose! loose few_loose escaping using at_stage
  have by_stage : CanName (K + p.D ^ 17 * K) {ν ∈ 𝓕 | ∃ k ∈ stages, 2 * p.chance ^ 3 < escapePr 𝔅 (loose k) ν k}
      (Predicts p ω (h + p.loss f)) :=
    few_stages.canName_of_cases (fun k hk => (escaping k hk).weaken fun _ _ _ hP => hP.mono hk.1.le le_rfl)
      fun ν ⟨hν, k, hk, escapes⟩ => ⟨k, hk, hν, escapes⟩
  -- The remaining codes have their kernels caught by intersections of these subspaces, which are few and tight.
  have few_meets := Stages.few_meets (few_stages.biUnion few_loose) (by positivity) (400 * p.ℓ)
  have by_meets := S.of_few_kernels first hh (kernels := {Φ ∈ _ | ω ≤ codim Φ + ω / p.D ^ 4})
    ((few_meets.subset (Set.sep_subset _ _)).mono (by
      push_cast
      linarith [mul_le_mul_of_nonneg_right s_le K.cast_nonneg, mul_le_mul_of_nonneg_left K_pos p.ℓ.cast_nonneg]))
    fun _ => And.right
  have costs : K + (p.D : ℝ) ^ 17 * K + 1 ≤ p.D ^ 20 * K := by linarith [p.absorb 0 17 K, p.absorb 17 20 K]
  refine hard ((((by_stage.union (by_meets.mono (by linarith [p.absorb 0 16 K, p.absorb 16 17 K]))).mono costs).weaken
    fun _ _ _ hP => hP.mono small le_rfl).subset fun ν hν => or_iff_not_imp_left.2 fun stays => ⟨h𝓕 hν, ?_⟩)
  refine S.persistent.caught_by_meet (h𝓕 hν) hK ω_lt large fun k hk => ?_
  exact (not_lt.1 fun escapes => stays ⟨hν, k, hk, escapes⟩).trans' <| runPr_mono fun ψ _ =>
    And.imp_right <| mt fun ⟨H, hH, inside⟩ => ⟨H, ⟨Set.mem_biUnion hk hH.1, hH.2⟩, inside⟩

end State

end RandomShortening
