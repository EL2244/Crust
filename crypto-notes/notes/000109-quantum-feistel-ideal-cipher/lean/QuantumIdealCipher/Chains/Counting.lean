import QuantumIdealCipher.Chains.Good

/-! # A good Feistel table has few complete cycles

This is the count in Lemma 11.15. Along a cycle, a good order increases in both directions from the oldest entry. Beyond
that entry and its two neighbours, the input of each entry is predicted by the two entries before it, and no entry is
predicted on two cycles. So each complete cycle owns `r - 3` entries, whereas completing it adds at most `r - 4`. -/

noncomputable section
namespace QuantumIdealCipher
variable {net : Network} {V : Type} [AddCommGroup V] {F : Oracle net.roundShape V} {Q R : Set (net.Round V)}
  {Z Z' : Cycle F} {time : net.Round V → ℕ} {a b c : Fin net.r}

/-! ## What a completion adds -/

/-- A cycle has `r - (d + 2)` entries outside a window. -/
theorem Cycle.HasWindow.exists_rest (h : Z.HasWindow Q) :
    ∃ X ⊆ Set.range Z.round, X.ncard ≤ net.r - (net.d + 2) ∧ Z ∈ cycles F (Q ∪ X) := by
  have := net.bounds
  obtain ⟨s, window⟩ := h
  have position (k : Fin (net.r - (net.d + 2))) :
      ∃ j : Fin net.r, j = s + net.d + 2 + k ∨ j + net.r = s + net.d + 2 + k := by
    obtain lt | le := Nat.lt_or_ge (s + net.d + 2 + k) net.r
    exacts [⟨⟨_, lt⟩, .inl rfl⟩, ⟨⟨s + net.d + 2 + k - net.r, by omega⟩, .inr (Nat.sub_add_cancel le)⟩]
  choose beyond spec using position
  refine ⟨(Z.round ∘ beyond) '' Set.univ, fun _ ⟨k, _, same⟩ => ⟨_, same⟩, ?_, fun j => ?_⟩
  · exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  by_cases inside : net.InWindow s j
  · exact .inl (window j inside)
  obtain ⟨k, hk⟩ : ∃ k : Fin (net.r - (net.d + 2)), j = s + net.d + 2 + k ∨ j + net.r = s + net.d + 2 + k := by
    by_cases after : s.val ≤ j
    · exact ⟨⟨j - (s + net.d + 2), by omega⟩, by dsimp only; omega⟩
    · exact ⟨⟨j + net.r - (s + net.d + 2), by omega⟩, by dsimp only; omega⟩
  have := spec k
  exact .inr ⟨k, trivial, congrArg Z.round (Fin.ext (by omega))⟩

/-- Each completion adds only the rounds outside a window. -/
theorem ncard_generated_le [Module F2 V] (finite : (generated F Q).Finite) :
    (generated F Q).ncard ≤ Q.ncard + (net.r - (net.d + 2)) * (cycles F (generated F Q) \ cycles F Q).ncard := by
  induction size : (cycles F (generated F Q) \ cycles F Q).ncard using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
    by_cases saturated : Saturated F Q
    · exact le_add_right (Set.ncard_le_ncard (generated_subset subset_rfl saturated) (finite.subset subset_generated))
    -- Complete one cycle, and go on from there.
    obtain ⟨Z, window, incomplete⟩ : ∃ Z : Cycle F, Z.HasWindow Q ∧ Z ∉ cycles F Q := by
      simpa [Saturated] using saturated
    have complete := saturated_generated Z (window.mono subset_generated)
    obtain ⟨X, onCycle, few, done⟩ := window.exists_rest
    have same : generated F (Q ∪ X) = generated F Q :=
      generated_union_eq (onCycle.trans (Set.range_subset_iff.2 complete))
    have fewer : (cycles F (generated F Q) \ cycles F (Q ∪ X)).ncard < n := by
      refine size ▸ Set.ncard_lt_ncard ⟨?_, fun h => (h ⟨complete, incomplete⟩).2 done⟩ (cycles_finite finite).sdiff
      exact Set.sdiff_subset_sdiff_right (cycles_mono Set.subset_union_left)
    have rest := ih _ fewer (Q := Q ∪ X) (by rwa [same]) (by rw [same])
    have oneLess := Nat.mul_le_mul_left (net.r - (net.d + 2)) fewer
    have := Set.ncard_union_le Q X
    rw [same] at rest
    rw [Nat.mul_succ] at oneLess
    omega

theorem ncard_generated_le_cycles [Module F2 V] {m : ℕ} (finite : (generated F Q).Finite)
    (le : net.r - (net.d + 2) ≤ m) : (generated F Q).ncard ≤ Q.ncard + m * (cycles F (generated F Q)).ncard :=
  (ncard_generated_le finite).trans
    (Nat.add_le_add_left (Nat.mul_le_mul le (Set.ncard_le_ncard (fun _ h => h.1) (cycles_finite finite))) _)

/-! ## What a complete cycle owns -/

/-- Three consecutive rounds, in either direction. -/
abbrev InRow (a b c : Fin net.r) : Prop := b.val = a + 1 ∧ c.val = b + 1 ∨ a.val = b + 1 ∧ b.val = c + 1

/-- The output of a Feistel round is the sum of the inputs of its two neighbours. -/
theorem Cycle.output_eq (Z : Cycle F) (d : net.d = 2) (row : InRow a b c) :
    (Z.round b).sideWord true = (Z.round a).sideWord false + (Z.round c).sideWord false := by
  obtain ⟨hb, hc⟩ | ⟨ha, hb⟩ := row
  · simp [Trace.side, d, hb, hc]
  · simp [Trace.side, d, ha, hb, add_comm (Z.x (c + 1))]

/-- On one side of round `c`, the two nearest entries of the cycle are in order towards it. -/
def Cycle.Predicts (Z : Cycle F) (time : net.Round V → ℕ) (c : Fin net.r) : Prop :=
  ∃ a b, InRow a b c ∧ time (Z.round a) ≤ time (Z.round b)

theorem input_mem_earlier (complete : Z ∈ cycles F R) (ne : a.val ≠ b) (le : time (Z.round a) ≤ time (Z'.round b)) :
    (Z.round a).sideWord false ∈ earlier R time (Z'.round b) :=
  .inr ⟨_, complete a, fun same => ne (congrArg _ (Cycle.position_eq same)), le, false, rfl⟩

namespace GoodOrder

/-- No entry is later than both its neighbours, so an order that rises along a cycle goes on rising. -/
theorem rises (good : GoodOrder R time) (d : net.d = 2) (complete : Z ∈ cycles F R) (row : InRow a b c)
    (le : time (Z.round a) ≤ time (Z.round b)) : time (Z.round b) ≤ time (Z.round c) := by
  refine le_of_not_ge fun ge => good _ (complete b) _ (input_mem_earlier complete (by omega) le)
    _ (input_mem_earlier complete (by omega) ge) 0 (.inl rfl) ?_
  rw [add_zero, Z.output_eq d row]

/-- A cycle predicts all its entries except the oldest and its neighbours. -/
theorem exists_oldest (good : GoodOrder R time) (d : net.d = 2) (complete : Z ∈ cycles F R) :
    ∃ m : Fin net.r, ∀ c : Fin net.r, c + 2 ≤ m.val ∨ m + 2 ≤ c.val → Z.Predicts time c := by
  obtain ⟨m, -, oldest⟩ := Finset.exists_min_image Finset.univ (fun j => time (Z.round j)) ⟨0, Finset.mem_univ _⟩
  -- The order rises at every step away from `m`, by induction on the distance.
  have away (n) (a b : Fin net.r) (step : a + n = m.val ∧ b + 1 = a.val ∨ a.val = m + n ∧ b.val = a + 1) :
      time (Z.round a) ≤ time (Z.round b) := by
    induction n generalizing a b with
    | zero => exact (Fin.ext (by omega) : m = a) ▸ oldest b (Finset.mem_univ _)
    | succ n ih =>
      obtain ⟨a', _⟩ : ∃ a' : Fin net.r, a' + b.val = 2 * a.val := ⟨⟨2 * a - b, by omega⟩, by dsimp only; omega⟩
      exact good.rises d complete (a := a') (by omega) (ih a' a (by omega))
  refine ⟨m, ?_⟩
  rintro c (left | right)
  · exact ⟨⟨c + 2, by omega⟩, ⟨c + 1, by omega⟩, .inr ⟨rfl, rfl⟩, away (m - c - 2) _ _ (by dsimp only; omega)⟩
  · refine ⟨⟨c - 2, by omega⟩, ⟨c - 1, by omega⟩, .inl ?_, away (c - m - 2) _ _ ?_⟩ <;> dsimp only <;> omega

variable [Module F2 V]

/-- At most one cycle predicts an entry. Two predictions of one input would be a coincidence among four words. -/
theorem eq_of_predicts (good : GoodOrder R time) (d : net.d = 2) (hZ : Z ∈ cycles F R) (hZ' : Z' ∈ cycles F R)
    (predicts : Z.Predicts time c) (predicts' : Z'.Predicts time c) (same : Z.round c = Z'.round c) : Z = Z' := by
  obtain ⟨a, b, row, le⟩ := predicts
  obtain ⟨a', b', row', le'⟩ := predicts'
  wlog order : time (Z'.round b') ≤ time (Z.round b) generalizing Z Z' a b a' b'
  · exact (this hZ' hZ same.symm a' b' row' le' a b row le (le_of_not_ge order)).symm
  by_cases shared : Z'.round b' = Z.round b
  · obtain rfl := Cycle.position_eq shared
    exact Cycle.eq_of_rounds (by omega) same shared.symm
  refine (good _ (hZ b) _ (input_mem_earlier hZ (by omega) le) _ (input_mem_earlier hZ' (by omega) (le'.trans order))
    _ (.inr ⟨_, hZ' b', shared, order, true, rfl⟩) ?_).elim
  rw [Z.output_eq d row, Z'.output_eq d row', same, add_assoc, add_add_cancel_left]

/-- So each complete cycle owns all but three of its entries. -/
theorem ncard_cycles_mul_le (good : GoodOrder R time) (d : net.d = 2) (finite : R.Finite) :
    (cycles F R).ncard * (net.r - 3) ≤ R.ncard := by
  have owns (Z : Cycle F) : ∃ own : Fin (net.r - 3) → Fin net.r,
      Z ∈ cycles F R → Function.Injective own ∧ ∀ k, Z.Predicts time (own k) := by
    by_cases complete : Z ∈ cycles F R
    · obtain ⟨m, predicts⟩ := good.exists_oldest d complete
      refine ⟨fun k => ⟨if k + 2 ≤ m.val then k else k + 3, by grind⟩, fun _ => ⟨fun k k' same => ?_, fun k => ?_⟩⟩
      · grind
      · exact predicts _ (by grind)
    · exact ⟨0, fun h => (complete h).elim⟩
  choose own spec using owns
  have injective : Set.InjOn (fun q : Cycle F × _ => q.1.round (own q.1 q.2)) (cycles F R ×ˢ Set.univ) := by
    rintro ⟨Z, k⟩ ⟨hZ, -⟩ ⟨Z', k'⟩ ⟨hZ', -⟩ same
    have position : own Z k = own Z' k' := Cycle.position_eq same
    obtain rfl : Z = Z' := good.eq_of_predicts d hZ hZ' ((spec Z hZ).2 k) (position ▸ (spec Z' hZ').2 k')
      (same.trans (congrArg _ position.symm))
    rw [(spec Z hZ).1 position]
  simpa [Set.ncard_prod] using Set.ncard_le_ncard_of_injOn (t := R) _ (fun q hq => hq.1 _) injective finite

end GoodOrder

/-- **The first bound of Lemma 11.15 (a).** Every completion uses up one of the original entries. -/
theorem Good.ncard_cycles_le [Module F2 V] (good : Good (generated F Q)) (d : net.d = 2)
    (finite : (generated F Q).Finite) : (cycles F (generated F Q)).ncard ≤ Q.ncard := by
  have := net.bounds
  obtain ⟨time, good⟩ := good d
  have owned := good.ncard_cycles_mul_le (F := F) d finite
  have added := ncard_generated_le_cycles (m := net.r - 4) finite (by omega)
  rw [show net.r - 3 = net.r - 4 + 1 by omega, Nat.mul_succ, Nat.mul_comm] at owned
  omega

end QuantumIdealCipher
