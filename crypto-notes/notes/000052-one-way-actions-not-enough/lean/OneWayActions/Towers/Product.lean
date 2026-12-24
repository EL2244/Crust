import OneWayActions.Towers.Voters

/-!
# One sample for all parameters

The voters of size `s'` give a sample of those of size `s`, by sampling each parameter's key separately. That sample is fair,
and it has short lists: one for each parameter, for which the other keys are extra keys, and one for the numbers. These
are the steps of Lemma 6.4 that go beyond Lemma 5.2.
-/

noncomputable section
namespace OneWayActions
open Classical

namespace RandomHash
variable {ι K K' : Type} [Finite ι] {Ω : ι → Type} {θ L ε δ : ℝ}

/-- The hash `h i`, for voters who see the independent keys of all the hashes. -/
@[reducible] def coordinate (h : ∀ i, RandomHash (Ω i)) (i : ι) : RandomHash (Ω i) :=
  ⟨∀ i, (h i).Key, (h i).Value, .pi fun i => (h i).keys, fun ω => (h i).hash (ω i)⟩

/-- The whole tuple of keys can serve as the extra key, if its `i`-th member is then drawn again. -/
theorem HasShortLists.coordinate {coarse fine : ∀ i, RandomHash (Ω i)} {sample : ∀ i, (fine i).Key → Law (coarse i).Key}
    {i : ι} (lists : ((coarse i).withSide (.pi fun k => (coarse k).keys)).HasShortLists
      ((fine i).withSide (.pi fun k => (fine k).keys))
      (fun ω' => (Law.pi fun k => sample k (ω'.1 k)).prod (sample i ω'.2)) θ L ε) :
    (coordinate coarse i).HasShortLists (coordinate fine i) (fun ω' => .pi fun k => sample k (ω' k)) θ L ε := by
  intro Φ
  obtain ⟨Λ, short, unlisted⟩ := lists fun ω => Φ (Function.update ω.1 i ω.2)
  have again (ω' : ∀ k, (fine k).Key) (key : (fine i).Key) :
      (fun k => sample k (Function.update ω' i key k)) = Function.update (fun k => sample k (ω' k)) i (sample i key) :=
    funext (Function.apply_update sample ω' i key)
  refine ⟨Λ, short, (Law.pr_pi_update _ i _).trans_le ?_⟩
  simp only [again, Law.pi_update, share, Law.ex_bind, Law.ex_map, Meets, Function.update_self]
  exact unlisted

/-- Votes of type S need no tower. If no two candidates ever get the same vote, then a fair sample has short lists. -/
theorem exists_short_list_of_injective {Z V : Type} {μ : Law K} {μ' : Law K'} {sample : K' → Law K}
    (fair : IsFair μ μ' sample δ) (pos : 0 < θ) (Φ : K → Law V) {value : Z → V} (inj : value.Injective) :
    ∃ Λ : Finset Z, Λ.card ≤ 2 / (θ / 8) ∧
      (μ'.pr fun ω' => ∃ u, θ ≤ ((sample ω').ex fun ω => (Φ ω).pr (· = value u)) ∧ u ∉ Λ) ≤ 4096 * δ / θ ^ 4 := by
  have lists :=
    ((identity Z).noFalseWinner_identity pos).hasShortLists_withSide (separates_identity (by positivity)) fair pos
  obtain ⟨Λ, short, unlisted⟩ := lists.piece id (fun _ => value) (fun ω => Φ ω.1) fun _ _ _ same => inj same
  simp only [Meets, exists_eq_right, zero_add] at unlisted
  exact ⟨Λ, short, unlisted⟩

end RandomHash

namespace Towers
open RandomHash
variable {Ω : ℕ → Type} [∀ n, Finite (Ω n)] (T : Towers Ω) {s s' : ℕ}

/-- The candidates that are short enough to stand in a vote of size `s`. -/
abbrev Standing (s : ℕ) : Type := {c : ℕ ⊕ Σ n, Ω n // ∀ z, c = .inr z → T.length z.1 ≤ s}

/-- A position of one of the parameters stands. -/
def standing (n : T.parameters s) (z : Ω n) : T.Standing s :=
  ⟨.inr ⟨n, z⟩, fun _ eq => Sum.inr.inj eq ▸ T.mem_parameters.1 n.2⟩

/-- The voters of size `s'`, as a random hash on the candidates of size `s`. -/
@[reducible] def onCandidates (s s' : ℕ) : RandomHash (T.Standing s) :=
  ⟨T.Keys s', ℕ ⊕ Σ n, Ω n, T.keys s', fun ω c => c.1.map id (T.hashWith ω)⟩

theorem separates_onCandidates (s : ℕ) : (T.onCandidates s s).Separates (1 / 2 ^ levelOfSize s) := by
  rintro ⟨a | z, _⟩ ⟨a' | z', _⟩ ne
  case inr.inr => simpa using T.pr_hashWith_eq_le s (z := z) (z' := z') (by simpa using ne)
  all_goals exact (Law.pr_eq_zero _ (by simp_all)).trans_le (by positivity)

section Sample
variable (le : s ≤ s') (sample : ∀ n : T.parameters s, (T.hashAt s' n).Key → Law (T.hashAt s n).Key)

/-- The fine keys of those parameters that fit into the size `s`. -/
def fineKeys (ω' : T.Keys s') (n : T.parameters s) : (T.hashAt s' n).Key :=
  ω' ⟨n, T.mem_parameters.2 ((T.mem_parameters.1 n.2).trans le)⟩

theorem map_fineKeys : (T.keys s').map (T.fineKeys le) = .pi fun n : T.parameters s => (T.hashAt s' n).keys :=
  Law.pi_map_comp (fun n : T.parameters s' => (T.hashAt s' n).keys)
    (e := fun n : T.parameters s => ⟨n, T.mem_parameters.2 ((T.mem_parameters.1 n.2).trans le)⟩)
    fun _ _ eq => Subtype.ext (Subtype.mk.inj eq)

/-- Sample every parameter separately. -/
def sampleAll (ω' : T.Keys s') : Law (T.Keys s) := .pi fun n => sample n (T.fineKeys le ω' n)

/-- The hashes in that sample can be computed from the fine hash. -/
theorem refines_sampleAll (refines : ∀ n : T.parameters s, (T.hashAt s n).Refines (T.hashAt s' n) (sample n)) :
    (T.onCandidates s s).Refines (T.onCandidates s s') (T.sampleAll le sample) := by
  rintro ω' ω mem ⟨a | ⟨n, z⟩, short⟩ ⟨a' | ⟨n', z'⟩, _⟩ same
  case inr.inr =>
    replace same : T.hashWith ω' ⟨n, z⟩ = T.hashWith ω' ⟨n', z'⟩ := Sum.inr.inj same
    obtain rfl : n = n' := congrArg Sigma.fst same
    have fits : T.length n ≤ s := short _ rfl
    exact congrArg Sum.inr <| (T.hashWith_eq_hashWith ω ⟨n, T.mem_parameters.2 fits⟩).2 <|
      refines _ _ _ (Law.mem_support_pi.1 mem _) _ _ <|
        (T.hashWith_eq_hashWith ω' ⟨n, T.mem_parameters.2 (fits.trans le)⟩).1 same
  case inl.inl => exact same
  all_goals cases same

/-- One term for the numbers and one for each parameter make at most `1 + s` terms. -/
theorem add_sum_parameters_le {x y : ℝ} {f : T.parameters s → ℝ} (nonneg : 0 ≤ y) (first : y ≤ x) (each : ∀ n, f n ≤ x) :
    y + ∑ n, f n ≤ (1 + s) * x := by
  have sum : ∑ n, f n ≤ (T.parameters s).card * x := by simpa using Finset.sum_le_sum (s := .univ) fun n _ => each n
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.2 (T.card_parameters_le s)) (nonneg.trans first)]

/-- A list of numbers and a list of positions for each parameter, as one list of candidates. -/
def joinLists (numbers : Finset ℕ) (Λ : ∀ n : T.parameters s, Finset (Ω n)) : Finset (T.Standing s) :=
  numbers.image (fun a => ⟨.inl a, nofun⟩) ∪ Finset.univ.biUnion fun n => (Λ n).image (T.standing n)

theorem card_joinLists_le (numbers : Finset ℕ) (Λ : ∀ n : T.parameters s, Finset (Ω n)) :
    ((T.joinLists numbers Λ).card : ℝ) ≤ numbers.card + ∑ n, ((Λ n).card : ℝ) := by
  rw [joinLists]
  exact_mod_cast (Finset.card_union_le _ _).trans <| Nat.add_le_add Finset.card_image_le <|
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)

/-- The lists for the numbers and for the parameters, put together, are a short list for the whole sample. -/
theorem hasShortLists_sampleAll {θ ε δ : ℝ} (pos : 0 < θ) (large : 10 ^ 4 ≤ θ ^ 2 * 2 ^ levelOfSize s) (nonneg : 0 ≤ ε)
    (honest : ∀ n : T.parameters s, (T.hashAt s n).NoFalseWinner (T.hashAt s' n) (sample n) θ (θ / 2) ε)
    (fair : IsFair (T.keys s) (.pi fun n : T.parameters s => (T.hashAt s' n).keys)
      (fun ω' => .pi fun n => sample n (ω' n)) δ) :
    (T.onCandidates s s).HasShortLists (T.onCandidates s s') (T.sampleAll le sample) θ ((1 + s) * (2 / (θ / 8)))
      ((1 + s) * (ε + 4096 * δ / θ ^ 4)) := by
  intro Φ
  obtain ⟨numbers, few, unlistedNumber⟩ :=
    exists_short_list_of_injective fair pos Φ ((Option.some_injective _).comp Sum.inl_injective)
  -- Each parameter has short lists, even though the voters see the keys of all the parameters.
  have lists (n : T.parameters s) :=
    HasShortLists.coordinate (coarse := fun n : T.parameters s => T.hashAt s n) (fine := fun n => T.hashAt s' n)
      (sample := sample) ((honest n).hasShortLists_withSide ((T.separates_hashAt s n).of_level large) fair pos)
  choose Λ short unlisted using fun n : T.parameters s =>
    (lists n).piece id (fun ω z => some (.inr (T.hashWith ω ⟨n, z⟩))) Φ
      fun ω _ _ same => (T.hashWith_eq_hashWith ω n).1 (Sum.inr.inj (Option.some.inj same))
  refine ⟨T.joinLists numbers Λ,
    (T.card_joinLists_le numbers Λ).trans (T.add_sum_parameters_le (Nat.cast_nonneg _) few short), ?_⟩
  -- A winner whose class misses the joint list is unlisted among the numbers, or for its own parameter.
  have union := (Law.pr_or_le _ _ _).trans <| (add_le_add le_rfl (Law.pr_exists_le _ _)).trans <|
    T.add_sum_parameters_le (Law.pr_nonneg _ _) (unlistedNumber.trans (le_add_of_nonneg_left nonneg)) unlisted
  rw [← T.map_fineKeys le, Law.pr_map] at union
  refine (Law.pr_mono _ ?_).trans union
  rintro ω' ⟨⟨a | ⟨n, u⟩, stands⟩, wins, new⟩
  · exact .inl ⟨a, wins, fun mem => new ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ mem), rfl⟩⟩
  · have fits : T.length n ≤ s := stands _ rfl
    refine .inr ⟨⟨n, T.mem_parameters.2 fits⟩, u, wins, fun ⟨z, mem, same⟩ => new ⟨T.standing _ z, ?_, ?_⟩⟩
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, Finset.mem_image_of_mem _ mem⟩)
    · exact congrArg Sum.inr ((T.hashWith_eq_hashWith ω' ⟨n, T.mem_parameters.2 (fits.trans le)⟩).2 same)

end Sample

/-- If the level for the size `s'` is at least `3 g` above that for `s`, and far enough above it for the two to be nested, then
one voter of size `s'` gives a good sample of the voters of size `s`. -/
theorem exists_sample {g : ℕ} (pos : 0 < s) (le : s ≤ s') (gap : levelOfSize s + 3 * g ≤ levelOfSize s')
    (apart : 8 * (levelOfSize s + 1) ≤ levelOfSize s') :
    ∃ sample, (T.onCandidates s s).Refines (T.onCandidates s s') sample ∧
      IsFair (T.keys s) (T.keys s') sample (s ^ 3 / (2 ^ g) ^ 3) ∧
      (T.onCandidates s s).HasShortLists (T.onCandidates s s') sample (1 / s) ((1 + s) * (16 * s))
        ((1 + s) * (s ^ 5 / 2 ^ g + 4096 * s ^ 7 / (2 ^ g) ^ 3)) := by
  choose sample refines fair honest using fun n : T.parameters s => T.nested_hashAt (T.mem_parameters.1 n.2) gap apart
  have real : (0 : ℝ) < s := Nat.cast_pos.2 pos
  replace fair := (IsFair.pi fair).mono (ε' := s ^ 3 / (2 ^ g) ^ 3) <|
    calc _ ≤ (s : ℝ) ^ 2 * (s / 2 ^ (3 * g)) := by gcongr; simpa using T.card_parameters_le s
      _ = _ := by rw [pow_mul']; ring
  have lists := T.hasShortLists_sampleAll le sample (one_div_pos.2 real) (inv_size_large pos) (by positivity)
    (fun n => honest n _ (one_div_pos.2 real) (inv_size_large pos)) fair
  refine ⟨_, T.refines_sampleAll le sample refines, ?_, ?_⟩
  · rw [← T.map_fineKeys le] at fair
    exact fair
  · convert lists using 2 <;> field_simp <;> ring

end Towers
end OneWayActions
