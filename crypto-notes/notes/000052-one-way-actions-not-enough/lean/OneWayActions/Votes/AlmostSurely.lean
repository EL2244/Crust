import OneWayActions.Votes.Sparse
import OneWayActions.Tables.Unlikely

/-!
# Almost every table

The lemma of Borel and Cantelli says that almost every table avoids all but finitely many of a sequence of exponentially
unlikely events. We take this as the definition of *almost surely*, and prove by compactness that what holds almost surely
holds of some table.
-/

noncomputable section
namespace OneWayActions
open Classical Filter

variable {I : Type} [Entries I]

/-- A property holds almost surely if it holds of every proper table that eventually avoids some exponentially unlikely
events. -/
def almostSurely (I : Type) [Entries I] : Filter (Table I) where
  sets := {S | ∃ (bad : ℕ → Table I → Prop) (C : ℝ), (∀ᶠ n in atTop, Unlikely (bad n) (C / 2 ^ n)) ∧
    ∀ F : Table I, F.Proper → (∀ᶠ n in atTop, ¬bad n F) → F ∈ S}
  univ_sets := ⟨fun _ _ => False, 0, .of_forall fun _ => by simpa using unlikely_false, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨bad, C, unlikely, h⟩ sub => ⟨bad, C, unlikely, fun F proper good => sub (h F proper good)⟩
  inter_sets := fun ⟨bad, C, unlikely, h⟩ ⟨bad', C', unlikely', h'⟩ =>
    ⟨fun n F => bad n F ∨ bad' n F, C + C', (unlikely.and unlikely').mono fun n hn => add_div C C' _ ▸ hn.1.or hn.2,
      fun F proper good => ⟨h F proper (good.mono fun _ => mt .inl), h' F proper (good.mono fun _ => mt .inr)⟩⟩

/-- **Borel and Cantelli.** Almost surely, only finitely many exponentially unlikely events occur. -/
theorem borel_cantelli {bad : ℕ → Table I → Prop} (C : ℝ) (h : ∀ᶠ n in atTop, Unlikely (bad n) (C / 2 ^ n)) :
    ∀ᶠ F in almostSurely I, ∀ᶠ n in atTop, ¬bad n F :=
  ⟨bad, C, h, fun _ _ => id⟩

theorem eventually_proper : ∀ᶠ F in almostSurely I, F.Proper :=
  let ⟨bad, C, unlikely, _⟩ := (almostSurely I).univ_sets
  ⟨bad, C, unlikely, fun _ proper _ => proper⟩

/-- **Compactness.** A sequence of proper tables has a limit point, since each entry has finitely many possible values. -/
theorem exists_limit (F : ℕ → Table I) (proper : ∀ n, (F n).Proper) :
    ∃ L : Table I, L.Proper ∧ ∀ (K : Finset I) (N : ℕ), ∃ n > N, ∀ i ∈ K, F n i = L i := by
  obtain ⟨l, le⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have settles (i : I) : ∃ y ∈ (randomString (width i)).support, ∀ᶠ n in l, F n i = y :=
    (Ultrafilter.eventually_exists_mem_iff (Finset.finite_toSet _)).1 <|
      .of_forall fun n => ⟨F n i, mem_support_randomString.2 ((proper n).valid i), rfl⟩
  choose L _ hL using settles
  have near (K : Finset I) (N : ℕ) : ∃ n > N, ∀ i ∈ K, F n i = L i :=
    (((eventually_gt_atTop N).filter_mono le).and ((eventually_all_finset K).2 fun i _ => hL i)).exists
  refine ⟨L, ⟨fun i => ?_, fun i j hi hj eq => ?_⟩, near⟩
  · obtain ⟨n, hn⟩ := (hL i).exists
    exact hn ▸ (proper n).valid i
  · obtain ⟨n, hn, hn'⟩ := ((hL i).and (hL j)).exists
    exact (proper n).injective i j hi hj (hn.trans (eq.trans hn'.symm))

variable {H : Hashing}

/-- Most tables are proper, so an event of probability one half can be avoided. -/
theorem exists_avoiding {bad : Table H.Query → Prop} (unlikely : Unlikely bad (1 / 2)) :
    ∃ F : Table H.Query, F.Proper ∧ ¬bad F := by
  obtain ⟨F₀, proper⟩ := H.exists_proper
  obtain ⟨E, V, sub, -, -, rare⟩ := unlikely
  have improper := (Hashing.pr_not_proper_le proper V).trans (Hashing.crowding_le (Q := 0) fun z small =>
    absurd (Hashing.mem_small.1 small) (Hashing.card_upTo_pos z).not_ge)
  obtain ⟨F, -, good⟩ := Law.exists_not_of_pr_lt_one _
    (((Law.pr_or_le _ _ _).trans (add_le_add improper (rare F₀ proper))).trans_lt (by norm_num))
  rw [not_or, not_not] at good
  exact ⟨F, good.1, fun h => good.2 ⟨good.1, sub F good.1 h⟩⟩

/-- Events whose probabilities add up to one half can all be avoided. For each `m` some table avoids the first `m` of them,
and a limit point of these tables avoids them all. -/
theorem exists_avoiding_all {bad : ℕ → Table H.Query → Prop} (unlikely : ∀ n, Unlikely (bad n) (1 / 4 / 2 ^ n)) :
    ∃ F : Table H.Query, F.Proper ∧ ∀ n, ¬bad n F := by
  choose E V sub finite nonneg rare using unlikely
  have total (m : ℕ) : ∑ n ∈ Finset.range m, (1 / 4 / 2 ^ n : ℝ) ≤ 1 / 2 := by
    simp only [div_eq_mul_one_div (1 / 4 : ℝ), ← one_div_pow, ← Finset.mul_sum]
    linarith [sum_geometric_two_le m]
  choose F proper good using fun m => exists_avoiding <|
    (Unlikely.sum (Finset.range m) (bad := E) fun n _ => ⟨E n, V n, fun _ _ => id, finite n, nonneg n, rare n⟩).mono
      (fun _ _ => id) (total m)
  obtain ⟨L, limitProper, near⟩ := exists_limit F proper
  refine ⟨L, limitProper, fun n h => ?_⟩
  obtain ⟨K, witness⟩ := finite n L limitProper (sub n L limitProper h)
  obtain ⟨m, later, same⟩ := near K n
  exact good m ⟨n, Finset.mem_range.2 later, witness _ (proper m) same⟩

/-- **What holds almost surely holds of some table.** -/
instance almostSurely_neBot : (almostSurely H.Query).NeBot := by
  refine forall_mem_nonempty_iff_neBot.1 fun S ⟨bad, C, unlikely, h⟩ => ?_
  obtain ⟨N, large⟩ := eventually_atTop.1 (unlikely.and (eventually_ge_atTop ⌈4 * C⌉₊))
  have small : C / 2 ^ N ≤ 1 / 4 := by
    have : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.ceil_le.1 (large N le_rfl).2]
  obtain ⟨F, proper, good⟩ := exists_avoiding_all (bad := fun n => bad (N + n)) fun n =>
    (large _ (Nat.le_add_right N n)).1.mono (fun _ _ => id) (by rw [pow_add, ← div_div]; gcongr)
  exact ⟨F, h F proper (eventually_atTop.2 ⟨N, fun n le => Nat.add_sub_cancel' le ▸ good (n - N)⟩)⟩

end OneWayActions
