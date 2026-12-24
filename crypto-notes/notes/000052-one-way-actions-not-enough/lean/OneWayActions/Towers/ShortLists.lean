import OneWayActions.Towers.Fair
import OneWayActions.Background.Bonferroni

/-!
# Short lists

A voter who names a hash value supports exponentially many positions, so one of them might win in the sample by accident.
To rule this out it is enough to have a short list, fixed before the sample is drawn, that meets the class of every winner.
For then the sample estimates the shares of all the listed positions well.
-/

noncomputable section
namespace OneWayActions.RandomHash
open Classical

variable {Ω : Type} {h coarse fine : RandomHash Ω} {sample : fine.Key → Law coarse.Key} {θ ε δ L : ℝ}

/-! ## Popular positions are few -/

theorem share_nonneg (Φ : h.Voter) (μ : Law h.Key) (z : Ω) : 0 ≤ h.share Φ μ z :=
  μ.ex_nonneg _ fun _ => Law.pr_nonneg _ _

theorem share_le_one (Φ : h.Voter) (μ : Law h.Key) (z : Ω) : h.share Φ μ z ≤ 1 :=
  μ.ex_le_const fun _ => Law.pr_le_one _ _

theorem Separates.mono (separates : h.Separates ε) (le : ε ≤ δ) : h.Separates δ :=
  fun z z' ne => (separates z z' ne).trans le

/-- Two positions rarely get the same vote, so few have a share `θ`. -/
theorem Separates.card_le (separates : h.Separates (θ ^ 2 / 2)) (pos : 0 < θ) (Φ : h.Voter) (S : Finset Ω)
    (popular : ∀ z ∈ S, θ ≤ h.share Φ h.keys z) : S.card ≤ 2 / θ := by
  refine card_le_of_rarely_meet (h.keys.bind fun ω => (Φ ω).map (Prod.mk ω)) S (fun z v => v.2 = some (h.hash v.1 z))
    pos popular fun z _ z' _ ne => le_trans ?_ (separates z z' ne)
  refine h.keys.ex_mono fun ω => le_of_le_of_eq ?_ ((Φ ω).ex_const _)
  exact (Φ ω).pr_mono fun v both => Option.some.inj (both.1.symm.trans both.2)

/-- So a short list contains all the popular positions. -/
theorem Separates.exists_popular (separates : h.Separates (θ ^ 2 / 2)) (pos : 0 < θ) (Φ : h.Voter) :
    ∃ Λ : Finset Ω, Λ.card ≤ 2 / θ ∧ ∀ z, θ ≤ h.share Φ h.keys z → z ∈ Λ := by
  have finite : {z | θ ≤ h.share Φ h.keys z}.Finite :=
    finite_of_card_le ⌊2 / θ⌋₊ fun S popular => Nat.le_floor (separates.card_le pos Φ S popular)
  exact ⟨finite.toFinset, separates.card_le pos Φ _ fun _ => finite.mem_toFinset.1, fun _ => finite.mem_toFinset.2⟩

/-! ## Short lists and false winners -/

/-- In the sample, all the positions of a fine class have the same share. -/
theorem Refines.share_eq (refines : coarse.Refines fine sample) (Φ : coarse.Voter) {ω' : fine.Key} {z u : Ω}
    (same : fine.hash ω' z = fine.hash ω' u) : coarse.share Φ (sample ω') z = coarse.share Φ (sample ω') u :=
  (sample ω').ex_congr_support fun ω mem => by rw [refines ω' ω mem z u same]

/-- A fair sample usually gets the shares of a few given positions right. -/
theorem pr_share_inaccurate_le (fair : IsFair coarse.keys fine.keys sample δ) (Φ : coarse.Voter) {Λ : Finset Ω}
    (short : Λ.card ≤ L) {η : ℝ} (pos : 0 < η) :
    (fine.keys.pr fun ω' => ∃ z ∈ Λ, η < |coarse.share Φ (sample ω') z - coarse.share Φ coarse.keys z|) ≤
      L * δ / η ^ 2 :=
  (fair.pr_inaccurate_le Λ _ (fun _ _ => (abs_of_nonneg (Law.pr_nonneg _ _)).trans_le (Law.pr_le_one _ _)) pos).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right short fair.nonneg) (sq_nonneg η))

/-- The class of `u` contains a member of `Λ`. -/
def Meets (h : RandomHash Ω) (ω : h.Key) (u : Ω) (Λ : Finset Ω) : Prop := ∃ z ∈ Λ, h.hash ω z = h.hash ω u

/-- The paper's condition (Short list). For every voter there is a list of at most `L` positions such that, except with
probability `ε`, every class with a share `θ` in the sample meets the list. -/
def HasShortLists (coarse fine : RandomHash Ω) (sample : fine.Key → Law coarse.Key) (θ L ε : ℝ) : Prop :=
  ∀ Φ : coarse.Voter, ∃ Λ : Finset Ω, Λ.card ≤ L ∧
    (fine.keys.pr fun ω' => ∃ u, θ ≤ coarse.share Φ (sample ω') u ∧ ¬fine.Meets ω' u Λ) ≤ ε

/-- A share is at most 1, so a bound on false winners has to be checked only for `θ ≤ 1`. -/
theorem NoFalseWinner.mono {θ' : ℝ} (honest : coarse.NoFalseWinner fine sample θ θ' ε) (nonneg : 0 ≤ δ)
    (le : θ ≤ 1 → ε ≤ δ) : coarse.NoFalseWinner fine sample θ θ' δ := by
  intro Φ
  by_cases possible : θ ≤ 1
  · exact (honest Φ).trans (le possible)
  · refine (Law.pr_eq_zero _ fun ω' fails => fails fun u wins => ?_).trans_le nonneg
    exact absurd (wins.trans (share_le_one _ _ _)) possible

/-- If there is no false winner, then the popular positions are a short list. -/
theorem NoFalseWinner.hasShortLists {θ' : ℝ} (honest : coarse.NoFalseWinner fine sample θ θ' ε)
    (separates : coarse.Separates (θ' ^ 2 / 2)) (pos : 0 < θ') : coarse.HasShortLists fine sample θ (2 / θ') ε := by
  intro Φ
  obtain ⟨Λ, short, popular⟩ := separates.exists_popular pos Φ
  refine ⟨Λ, short, (Law.pr_mono _ fun ω' ⟨u, wins, unlisted⟩ genuine => ?_).trans (honest Φ)⟩
  obtain ⟨z, same, share⟩ := genuine u wins
  exact unlisted ⟨z, popular z share, same⟩

/-- Conversely, a fair sample with short lists has no false winner. -/
theorem HasShortLists.noFalseWinner (lists : coarse.HasShortLists fine sample θ L ε) (refines : coarse.Refines fine sample)
    (fair : IsFair coarse.keys fine.keys sample δ) (pos : 0 < θ) :
    coarse.NoFalseWinner fine sample θ (θ / 2) (ε + L * δ / (θ / 2) ^ 2) := by
  intro Φ
  obtain ⟨Λ, short, unlisted⟩ := lists Φ
  refine (Law.pr_le_add _ fun ω' fails => ?_).trans
    (add_le_add unlisted (pr_share_inaccurate_le fair Φ short (half_pos pos)))
  by_contra good
  push Not at good
  refine fails fun u wins => ?_
  obtain ⟨z, mem, same⟩ := good.1 u wins
  exact ⟨z, same, by linarith [(abs_le.1 (good.2 z mem)).2, refines.share_eq Φ same]⟩

/-- Let the votes be for the `value` of some larger object, which determines the hash of a `piece` of that object. Then there
is a short list for the pieces of the winners. -/
theorem HasShortLists.piece (lists : coarse.HasShortLists fine sample θ L ε) {Z V : Type} (piece : Z → Ω)
    (value : coarse.Key → Z → V) (Φ : coarse.Key → Law V)
    (determines : ∀ ω u u', value ω u = value ω u' → coarse.hash ω (piece u) = coarse.hash ω (piece u')) :
    ∃ Λ : Finset Ω, Λ.card ≤ L ∧ (fine.keys.pr fun ω' =>
      ∃ u, θ ≤ ((sample ω').ex fun ω => (Φ ω).pr (· = value ω u)) ∧ ¬fine.Meets ω' (piece u) Λ) ≤ ε := by
  obtain ⟨Λ, short, unlisted⟩ := lists fun ω => (Φ ω).map fun v =>
    if valid : ∃ u, value ω u = v then some (coarse.hash ω (piece valid.choose)) else none
  refine ⟨Λ, short, (Law.pr_mono _ fun ω' ⟨u, wins, new⟩ => ⟨piece u, wins.trans ?_, new⟩).trans unlisted⟩
  refine (sample ω').ex_mono fun ω => (Φ ω).pr_mono fun v vote => ?_
  have valid : ∃ u, value ω u = v := ⟨u, vote.symm⟩
  exact (dite_eq_left valid).trans (congrArg some (determines ω _ _ (valid.choose_spec.trans vote)))

/-! ## Voters who also see other keys -/

/-- The same hash, with an independent extra key that only the voters look at. -/
@[reducible] def withSide {O : Type} (h : RandomHash Ω) (ν : Law O) : RandomHash Ω :=
  ⟨O × h.Key, h.Value, ν.prod h.keys, fun ω => h.hash ω.2⟩

/-- An extra key that is fairly sampled creates no false winner. This is the main step of Lemma 6.4. For a fixed fine extra
key, the coarse one is just a coin of the voter, so a winner's class has a position that is popular given the fine extra key.
And few positions are popular given any one extra key, so none of them is overrated. -/
theorem NoFalseWinner.withSide {O O' : Type} {ν : Law O} {ν' : Law O'} {side : O' → Law O}
    (honest : coarse.NoFalseWinner fine sample θ (θ / 2) ε) (separates : coarse.Separates ((θ / 4) ^ 2 / 2))
    (fair : IsFair ν ν' side δ) (pos : 0 < θ) :
    (coarse.withSide ν).NoFalseWinner (fine.withSide ν') (fun ω => (side ω.1).prod (sample ω.2)) θ (θ / 8)
      (ε + 4096 * δ / θ ^ 4) := by
  intro Φ
  let given (z : Ω) (o : O) : ℝ := coarse.share (fun ω => Φ (o, ω)) coarse.keys z
  let voter (o' : O') : coarse.Voter := fun ω => (side o').bind fun o => Φ (o, ω)
  have overrated := fair.pr_overrated_le pos given (fun _ _ => share_nonneg _ _ _) (fun _ _ => share_le_one _ _ _)
    fun o => separates.card_le (by positivity) _
  have falseWinner : ((ν'.prod fine.keys).pr fun ω => ¬∀ u, θ ≤ coarse.share (voter ω.1) (sample ω.2) u →
      ∃ z, fine.hash ω.2 z = fine.hash ω.2 u ∧ θ / 2 ≤ coarse.share (voter ω.1) coarse.keys z) ≤ ε :=
    ν'.ex_le_const fun o' => honest (voter o')
  rw [← ν'.prod_map_fst fine.keys, Law.pr_map] at overrated
  refine (Law.pr_le_add _ fun ω bad => ?_).trans (add_le_add falseWinner overrated)
  by_contra good
  push Not at good
  refine bad fun u wins => ?_
  obtain ⟨z, same, popular⟩ := good.1 u (wins.trans_eq ((side ω.1).ex_comm (sample ω.2) _))
  exact ⟨z, same, good.2 z (popular.trans_eq (coarse.keys.ex_comm (side ω.1) _))⟩

/-- So there are short lists for voters who see the extra key. -/
theorem NoFalseWinner.hasShortLists_withSide {O O' : Type} {ν : Law O} {ν' : Law O'} {side : O' → Law O}
    (honest : coarse.NoFalseWinner fine sample θ (θ / 2) ε) (separates : coarse.Separates ((θ / 8) ^ 2 / 2))
    (fair : IsFair ν ν' side δ) (pos : 0 < θ) :
    (coarse.withSide ν).HasShortLists (fine.withSide ν') (fun ω => (side ω.1).prod (sample ω.2)) θ (2 / (θ / 8))
      (ε + 4096 * δ / θ ^ 4) :=
  (honest.withSide (separates.mono (by linarith [sq_nonneg θ])) fair pos).hasShortLists
    (fun z z' ne => ν.ex_le_const fun _ => separates z z' ne) (by positivity)

end OneWayActions.RandomHash
