import SatTimeSpace.Definitions.HiddenBits
/-!
# The union bound of Lemma 8.1

The reads of a decision tree are adaptive, but only a new hidden bit can be a surprise: every other
read returns 0 or a value seen earlier. So the first S hidden positions that a tree finds are
determined by the steps at which it finds them and by their values. This leaves few candidates for
the set of these positions, whatever the hiding, and most seeds hide none of the candidates.
-/
namespace SatTimeSpace.HiddenBits
open Complexity (DecisionTree)
open Finset

variable {V β : Type} [DecidableEq V]

/-- The candidates for the next `S` hidden positions that a tree finds, when the hidden bits found so
far are `known`. A new position is either not hidden, or hides 0, or hides 1. -/
def candidates : DecisionTree V β → (V → Option Bool) → ℕ → List (Finset V)
  | _, _, 0 => [∅]
  | .leaf _, _, _ + 1 => []
  | .query v next, known, S + 1 =>
    match known v with
    | some b => candidates (next b) known (S + 1)
    | none => candidates (next false) known (S + 1) ++ [false, true].flatMap fun b =>
        (candidates (next b) (Function.update known v (some b)) S).map (insert v)

/-- A candidate is given by `S` of the `r` steps and `S` bits. -/
theorem length_candidates (T : DecisionTree V β) (known : V → Option Bool) (S r : ℕ)
    (depth : T.depth ≤ r) : (candidates T known S).length ≤ r.choose S * 2 ^ S := by
  induction T generalizing known S r with
  | leaf _ => cases S <;> simp [candidates]
  | query v next ih =>
    rw [DecisionTree.depth] at depth
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have below := fun b known S => ih b known S r (by cases b <;> omega)
    rcases S with _ | S
    · simp [candidates]
    rw [candidates, Nat.choose_succ_succ', add_mul]
    split
    · exact (below _ _ _).trans (Nat.le_add_left _ _)
    · have notHidden := below false known (S + 1)
      have hidesZero := below false (Function.update known v (some false)) S
      have hidesOne := below true (Function.update known v (some true)) S
      simp only [List.length_append, List.flatMap_cons, List.flatMap_nil, List.length_map,
        List.length_nil]
      rw [pow_succ] at *
      linarith

/-- If a tree finds `S` new hidden positions, then some candidate consists of `S` such positions.
Here `Γ` says which positions are hidden, and the input `Z` is 0 elsewhere. -/
theorem exists_hidden_candidate {Γ : V → Prop} {Z : V → Bool} (zeros : ∀ v, ¬ Γ v → Z v = false)
    (T : DecisionTree V β) (known : V → Option Bool) (S : ℕ) (hits : Finset V)
    (correct : ∀ v b, known v = some b → Z v = b) (many : S ≤ #hits)
    (found : ∀ v ∈ hits, Γ v ∧ known v = none ∧ v ∈ queries T Z) :
    ∃ P ∈ candidates T known S, #P = S ∧ ∀ v ∈ P, Γ v ∧ known v = none := by
  induction T generalizing known S hits with
  | leaf _ =>
    rcases S with _ | S
    · simp [candidates]
    obtain ⟨v, mem⟩ := card_pos.1 (show 0 < #hits by omega)
    exact absurd (found v mem).2.2 List.not_mem_nil
  | query v next ih =>
    rcases S with _ | S
    · simp [candidates]
    simp only [queries, List.mem_cons] at found
    rw [candidates]
    split
    next b seen =>
      obtain rfl := correct v b seen
      exact ih _ known _ hits correct many (by grind)
    next new =>
      by_cases hidden : Γ v
      · obtain ⟨P, mem, card, rest⟩ := ih (Z v) (Function.update known v (some (Z v))) S
          (hits.erase v) (by simp only [Function.update_apply]; grind)
          (le_trans (by omega) pred_card_le_card_erase)
          (by simp only [Function.update_apply, mem_erase]; grind)
        simp only [Function.update_apply] at rest
        refine ⟨insert v P, List.mem_append_right _
          (List.mem_flatMap.2 ⟨Z v, by cases Z v <;> simp, List.mem_map_of_mem mem⟩), ?_, ?_⟩
        · rw [card_insert_of_notMem (by grind), card]
        · simp only [mem_insert]; grind
      · obtain ⟨P, mem, rest⟩ := ih (Z v) known _ hits correct many (by grind)
        exact ⟨P, List.mem_append_left _ (zeros v hidden ▸ mem), rest⟩

/-- Each tree finds fewer than `S` of the hidden positions `Γ`, whatever bits these hold. -/
def FindFew (trees : List (DecisionTree V β)) (S : ℕ) (Γ : V → Prop) : Prop :=
  ∀ Z : V → Bool, (∀ v, ¬ Γ v → Z v = false) → ∀ T ∈ trees,
    ∀ hits : Finset V, (∀ v ∈ hits, Γ v ∧ v ∈ queries T Z) → #hits < S

variable {Seed : Type} [Finite Seed] (Γ : Seed → V → Prop) {r S : ℕ} {trees : List (DecisionTree V β)}

/-- **Hidden bits are found slowly.** Let the seed `h` hide the positions `Γ h`, and let any `S`
positions be hidden with probability at most 1/r^S. Then the probability that one of 2^S decision
trees of depth `r` finds `S` hidden positions is at most 4^S / S!. -/
theorem few_bad_seeds (few : trees.length ≤ 2 ^ S) (shallow : ∀ T ∈ trees, T.depth ≤ r)
    (rare : ∀ P : Finset V, #P = S → Nat.card {h // ∀ v ∈ P, Γ h v} * r ^ S ≤ Nat.card Seed) :
    Nat.card {h // ¬ FindFew trees S (Γ h)} * S.factorial ≤ 4 ^ S * Nat.card Seed := by
  classical
  have := Fintype.ofFinite Seed
  -- There are at most 2^S (r choose S) 2^S candidates,
  let all := trees.toFinset.biUnion fun T =>
    (candidates T (fun _ => none) S).toFinset.filter fun P => #P = S
  have count : #all ≤ 2 ^ S * (r.choose S * 2 ^ S) :=
    (card_biUnion_le_card_mul _ _ _ fun T mem => (card_filter_le _ _).trans <|
      (List.toFinset_card_le _).trans <| length_candidates T _ S r <|
      shallow T (by simpa using mem)).trans
      (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans few))
  -- every bad seed hides one of them,
  let hiders (P : Finset V) := univ.filter fun h => ∀ v ∈ P, Γ h v
  have covered (h) (bad : ¬ FindFew trees S (Γ h)) : ∃ P ∈ all, h ∈ hiders P := by
    simp only [FindFew, not_forall, not_lt] at bad
    obtain ⟨Z, zeros, T, tree, hits, found, many⟩ := bad
    obtain ⟨P, mem, card, hidden⟩ := exists_hidden_candidate zeros T (fun _ => none) S hits nofun many
      fun v mem => ⟨(found v mem).1, rfl, (found v mem).2⟩
    exact ⟨P, mem_biUnion.2 ⟨T, by simpa using tree, by simp [mem, card]⟩,
      mem_filter.2 ⟨mem_univ _, fun v mem => (hidden v mem).1⟩⟩
  -- and each of them is hidden by at most a fraction 1/r^S of the seeds.
  obtain ⟨most, likeliest, unlikely⟩ :
      ∃ most, (∀ P ∈ all, #(hiders P) ≤ most) ∧ most * r ^ S ≤ Nat.card Seed := by
    rcases all.eq_empty_or_nonempty with empty | nonempty
    · exact ⟨0, by simp [empty], by simp⟩
    obtain ⟨P, mem, likeliest⟩ := exists_max_image all (fun P => #(hiders P)) nonempty
    obtain ⟨_, -, mem⟩ := mem_biUnion.1 mem
    refine ⟨_, likeliest, ?_⟩
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using rare P (mem_filter.1 mem).2
  have union : Nat.card {h // ¬ FindFew trees S (Γ h)} ≤ #all * most := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (card_le_card fun h mem => mem_biUnion.2 (covered h (mem_filter.1 mem).2)).trans
      (card_biUnion_le_card_mul _ _ _ likeliest)
  calc _ ≤ 2 ^ S * (r.choose S * 2 ^ S) * most * S.factorial :=
        Nat.mul_le_mul_right _ (union.trans (Nat.mul_le_mul_right _ count))
    _ = (2 * 2) ^ S * (most * r.descFactorial S) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_pow]; ring
    _ ≤ 4 ^ S * Nat.card Seed := Nat.mul_le_mul_left _ <|
        (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow r S)).trans unlikely

theorem four_pow_lt_factorial (large : 9 ≤ S) : 4 ^ S < S.factorial := by
  induction S, large using Nat.le_induction with
  | base => decide
  | succ S large ih => rw [pow_succ, Nat.factorial_succ]; nlinarith

/-- For S ≥ 9 that probability is less than 1. -/
theorem exists_seed [Nonempty Seed] (large : 9 ≤ S) (few : trees.length ≤ 2 ^ S)
    (shallow : ∀ T ∈ trees, T.depth ≤ r)
    (rare : ∀ P : Finset V, #P = S → Nat.card {h // ∀ v ∈ P, Γ h v} * r ^ S ≤ Nat.card Seed) :
    ∃ h, FindFew trees S (Γ h) := by
  by_contra! allBad
  have bound := few_bad_seeds Γ few shallow rare
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv allBad), mul_comm] at bound
  exact not_le.2 (four_pow_lt_factorial large) (Nat.le_of_mul_le_mul_right bound Nat.card_pos)

end SatTimeSpace.HiddenBits
