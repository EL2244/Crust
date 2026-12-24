import ParityInterpolation.Games.Instances
import Shared.Complexity.Definitions.Encoding

/-!
# Raising the quotas (Lemma 6.5)

From a solver `B` with any grades we make one that has a short list again. The other lists get longer by a fixed factor, and
their quotas rise by `r`.

The new solver keeps a score for each label. A *trial* guesses `r` labels and concedes others to Alice by degrees, until `B`
answers "won". What was conceded is then a *clue*: it is cheap, and every candidate of Bob meets it. The scores of a clue
are raised. Too many clues rule Bob out, and when no trial finds one, the labels with high scores are the lists.
-/

noncomputable section

namespace ParityInterpolation

open Finset Complexity

/-! ## The algorithm -/

structure Parameters where
  /-- The number of labels in a guess. -/
  r : ℕ
  /-- A bound on the number of labels. -/
  N : ℕ
  /-- The number of times that a weight can be doubled. -/
  D : ℕ
  /-- The number of rounds in a trial. -/
  R : ℕ

/-- Weights that are powers of two, given by how often each can still be doubled before it reaches 1. -/
abbrev Concession (Λ : Type) := Λ → ℕ

/-- The paper's `v`. -/
def conceded {Λ : Type} (k : Concession Λ) (l : Λ) : ℚ := 1 / (2 ^ k l : ℕ)

/-- The paper's `w'`: the weights, raised so that none is tiny. -/
def Parameters.padded {Λ : Type} (P : Parameters) (w : Λ → ℚ) (l : Λ) : ℚ := w l + 1 / P.N

/-- The scores start at `1 / N`, and each clue multiplies them by `1 + η v / w'`, where `η = 1 / 2N`. -/
def Parameters.score {Λ : Type} (P : Parameters) (w : Λ → ℚ) (clues : List (Concession Λ)) (l : Λ) : ℚ :=
  (clues.map fun k => 1 + conceded k l / (2 * P.N * P.padded w l)).prod / P.N

variable {V Λ Γ : Type} [Fintype V] [DecidableEq V] [Fintype Λ] [DecidableEq Λ] [Fintype Γ]

section

variable (P : Parameters) (T : Γ → ℕ) (B : Solver V Γ Λ) (I : Instance V Λ) (π : Λ → ℚ)

def shortList : Finset Λ := {l | 1 / (2 * P.r) < π l}

def longList (g : Γ) : Finset Λ := {l | 1 / (4 * Fintype.card Γ * P.R * T g) < π l}

/-- The instance of a trial. A leaf is won once a total weight of 1 has been conceded on it. -/
def Instance.concede (k : Concession Λ) : Instance V Λ :=
  { I with weight := conceded k, won := {p | p ∈ I.won ∨ 1 ≤ ∑ l ∈ I.labels p, conceded k l} }

/-- One round. Unless `B` answers "won", double the weights of the labels that it lists and that are not `high`. -/
def oneRound (high : Γ → Finset Λ) (k : Concession Λ) : Concession Λ :=
  (B (I.concede k)).elim k fun L l => if ∃ g, l ∈ L g \ high g then k l - 1 else k l

/-- The trial for the guess `K` concedes `K` in full and does `R` rounds. -/
def trial (high : Γ → Finset Λ) (K : Finset Λ) : Concession Λ :=
  (oneRound B I high)^[P.R] fun l => if l ∈ K then 0 else P.D

def guesses : Finset (Finset Λ) := {K | #K ≤ P.r ∧ ∑ l ∈ K, π l ≤ 1 / 2}

variable [Coded Λ]

/-- The first trial that ends with the answer "won". -/
def findClue : Option (Concession Λ) :=
  ((sorted (guesses P π)).map (trial P B I (longList P T π))).find? fun k => (B (I.concede k)).isNone

/-- The clues that `n` searches find, with the newest first. -/
def clues (n : ℕ) : List (Concession Λ) := (fun found => (findClue P T B I (P.score I.weight found)).toList ++ found)^[n] []

/-- The new solver. Its grade `none` is the new short list. -/
def raiseQuotas : Solver V (Option Γ) Λ := fun I =>
  let found := clues P T B I (4 * P.R * P.N)
  if found.length = 4 * P.R * P.N then none
  else some fun g => g.elim (shortList P (P.score I.weight found)) (longList P T (P.score I.weight found))

end

/-- What the proof needs of the parameters, for strategies of size `s`, for `J` grades and for the factor `c` on lengths. -/
structure Parameters.Suffice (P : Parameters) (s J c : ℕ) : Prop where
  r_pos : 0 < P.r
  N_pos : 0 < P.N
  J_pos : 0 < J
  start : 4 * c * P.N ^ 2 ≤ 2 ^ P.D
  rounds : s * P.D < P.R
  room : 16 * P.r * J * P.R ^ 2 ≤ c

variable {P : Parameters} {T : Γ → ℕ} {B : Solver V Γ Λ} {I : Instance V Λ} {π : Λ → ℚ} {G : Arena V} {s m c : ℕ} {j : Γ → ℝ}

/-! ## Trials -/

theorem conceded_pos {Λ : Type} (k : Concession Λ) (l : Λ) : 0 < conceded k l :=
  one_div_pos.2 (Nat.cast_pos.2 (Nat.two_pow_pos _))

theorem conceded_le_one {Λ : Type} (k : Concession Λ) (l : Λ) : conceded k l ≤ 1 :=
  div_le_self zero_le_one (Nat.one_le_cast.2 Nat.one_le_two_pow)

omit [Fintype Λ] [DecidableEq Λ] in
theorem Instance.concede_valid (I : Instance V Λ) (k : Concession Λ) : (I.concede k).Valid :=
  ⟨fun l => (conceded_pos k l).le, conceded_le_one k, fun _ open' =>
    le_of_not_ge fun heavy => open' (mem_filter.2 ⟨mem_univ _, .inr heavy⟩)⟩

/-- A round concedes little, because the lists of `B` are not long and only labels with low scores are doubled. -/
theorem oneRound_cost (hB : Solves G s m j T B) (ok : P.Suffice s (Fintype.card Γ) c) (pos : ∀ g, 0 < T g) (nonneg : ∀ l, 0 ≤ π l)
    (k : Concession Λ) :
    ∑ l, conceded (oneRound B I (longList P T π) k) l * π l ≤ ∑ l, conceded k l * π l + 1 / (4 * P.R) := by
  have R_pos : (0 : ℚ) < P.R := Nat.cast_pos.2 (Nat.zero_lt_of_lt ok.rounds)
  obtain ⟨J, hJ, J_pos⟩ : ∃ J : ℚ, Fintype.card Γ = J ∧ 0 < J := ⟨_, rfl, Nat.cast_pos.2 ok.J_pos⟩
  unfold oneRound
  cases eq : B (I.concede k) with
  | none => exact le_add_of_nonneg_right (by positivity)
  | some L =>
    have each (g) : ∑ l ∈ L g \ longList P T π g, conceded k l * π l ≤ 1 / (4 * J * P.R) := by
      have T_pos : (0 : ℚ) < T g := Nat.cast_pos.2 (pos g)
      calc _ ≤ ∑ l ∈ L g \ longList P T π g, conceded k l * (1 / (4 * J * P.R * T g)) := sum_le_sum fun l hl =>
            mul_le_mul_of_nonneg_left (not_lt.1 fun high => (mem_sdiff.1 hl).2 (mem_filter.2 ⟨mem_univ _, hJ ▸ high⟩))
              (conceded_pos k l).le
        _ ≤ T g * (1 / (4 * J * P.R * T g)) := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg sdiff_subset fun l _ _ =>
              (conceded_pos k l).le).trans (hB.length (I.concede_valid k) eq g)) (by positivity)
        _ = _ := by field_simp
    calc _ ≤ ∑ l, conceded k l * π l + ∑ l with ∃ g, l ∈ L g \ longList P T π g, conceded k l * π l := by
          rw [sum_filter, ← sum_add_distrib]
          refine sum_le_sum fun l _ => ?_
          simp only [Option.elim_some, conceded]
          split_ifs
          · rw [← add_mul]
            refine mul_le_mul_of_nonneg_right ?_ (nonneg l)
            rcases k l with _ | n
            · norm_num
            · refine le_of_eq ?_
              push_cast
              field_simp
              ring
          · simp
      _ ≤ _ := add_le_add le_rfl <| (sum_le_sum_of_covered (fun l => mul_nonneg (conceded_pos k l).le (nonneg l)) _
          fun l hl => (mem_filter.1 hl).2).trans <| (sum_le_sum fun g _ => each g).trans_eq <| by
            rw [sum_const, card_univ, nsmul_eq_mul, hJ]
            field_simp

/-- **A clue is cheap:** `v · π ≤ 1`. The guess costs 1/2, the start 1/4, and all the rounds 1/4. -/
theorem trial_cost (hB : Solves G s m j T B) (ok : P.Suffice s (Fintype.card Γ) c) (pos : ∀ g, 0 < T g) (nonneg : ∀ l, 0 ≤ π l)
    (total : ∑ l, π l ≤ 2 ^ P.D / 4) {K : Finset Λ} (hK : K ∈ guesses P π) :
    ∑ l, conceded (trial P B I (longList P T π) K) l * π l ≤ 1 := by
  have R_pos : (0 : ℚ) < P.R := Nat.cast_pos.2 (Nat.zero_lt_of_lt ok.rounds)
  suffices ∀ n : ℕ, ∑ l, conceded ((oneRound B I (longList P T π))^[n] fun l => if l ∈ K then 0 else P.D) l * π l ≤
      3 / 4 + n * (1 / (4 * P.R)) from (this P.R).trans_eq (by field_simp; norm_num)
  intro n
  induction n with
  | zero =>
    have rest : (∑ l, π l) / 2 ^ P.D ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc _ ≤ ∑ l, ((if l ∈ K then π l else 0) + π l / 2 ^ P.D) := sum_le_sum fun l _ => by
          have : 0 ≤ π l / 2 ^ P.D := div_nonneg (nonneg l) (by positivity)
          by_cases guessed : l ∈ K
          · simpa [conceded, guessed]
          · simp [conceded, guessed, div_eq_inv_mul]
      _ ≤ _ := by
          rw [sum_add_distrib, ← sum_div, ← sum_filter, filter_univ_mem, Nat.cast_zero]
          linarith [(mem_filter.1 hK).2.2]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    exact (oneRound_cost hB ok pos nonneg _).trans (by linarith)

omit [Fintype Λ] in
/-- **A good guess succeeds.** Let few labels of the cover `H` outside `K` have high scores. Then each round doubles the weight
of a label of `H` until `B` answers "won", and these weights cannot be doubled `R` times. -/
theorem trial_succeeds (hB : Solves G s m j T B) (rounds : s * P.D < P.R) {H K : Finset Λ} (cover : IsCover G s m I H)
    (small : #H ≤ s) {high : Γ → Finset Λ} (few : ¬Catches j high (H \ K)) : B (I.concede (trial P B I high K)) = none := by
  suffices ∀ n k, (oneRound B I high)^[n] (fun l => if l ∈ K then 0 else P.D) = k →
      (∀ l ∈ K, k l = 0) ∧ (B (I.concede k) = none ∨ ∑ l ∈ H, k l + n ≤ s * P.D) from
    (this P.R _ rfl).2.resolve_right (by omega)
  intro n
  induction n with
  | zero =>
    rintro _ rfl
    exact ⟨fun l hl => ite_eq_left hl, .inr <| (sum_le_card_nsmul H _ P.D fun l _ => by
      dsimp only [Function.iterate_zero, id]; split_ifs <;> omega).trans (Nat.mul_le_mul_right _ small)⟩
  | succ n ih =>
    rintro _ rfl
    obtain ⟨guessed, progress⟩ := ih _ rfl
    rw [Function.iterate_succ_apply']
    generalize (oneRound B I high)^[n] (fun l => if l ∈ K then 0 else P.D) = k at guessed progress ⊢
    cases eq : B (I.concede k) with
    | none => simpa [oneRound, eq] using guessed
    | some L =>
      -- The labels of `H` that are not yet conceded in full are a cover, so `B` lists one whose score is low.
      obtain ⟨g, caught⟩ := hB.catches (H := {l ∈ H | k l ≠ 0}) (I.concede_valid k) eq <| cover.mono fun p => by
        rintro (won | ⟨l, inH, onLeaf⟩)
        · exact .inl (mem_filter.2 ⟨mem_univ _, .inl won⟩)
        by_cases full : k l = 0
        · exact .inl (mem_filter.2 ⟨mem_univ _, .inr <| le_trans (by simp [conceded, full])
            (single_le_sum (fun l _ => (conceded_pos k l).le) onLeaf)⟩)
        · exact .inr ⟨l, mem_filter.2 ⟨inH, full⟩, onLeaf⟩
      obtain ⟨l, listed, low⟩ := exists_mem_notMem_of_card_lt_card
        (Nat.cast_lt.1 ((not_le.1 (not_exists.1 few g)).trans_le caught))
      simp only [mem_inter, mem_filter, mem_sdiff] at listed low
      have doubled : ∃ g, l ∈ L g \ high g :=
        ⟨g, mem_sdiff.2 ⟨listed.2, fun h => low ⟨⟨listed.1.1, fun h => listed.1.2 (guessed l h)⟩, h⟩⟩⟩
      have falls : ∑ l ∈ H, oneRound B I high k l < ∑ l ∈ H, k l := by
        simp only [oneRound, eq, Option.elim_some]
        exact sum_lt_sum (fun l _ => by split_ifs <;> omega) ⟨l, listed.1.1, by rw [ite_eq_left doubled]; omega⟩
      have := progress.resolve_left (by simp [eq])
      exact ⟨fun l hl => by simp [oneRound, eq, guessed l hl], .inr (by omega)⟩

omit [Fintype Λ] in
/-- The `r` members of `H` with the highest scores. -/
theorem exists_highest (H : Finset Λ) (π : Λ → ℚ) (r : ℕ) :
    ∃ K ⊆ H, #K ≤ r ∧ ∀ y ∈ H \ K, #K = r ∧ ∀ x ∈ K, π y ≤ π x := by
  induction r with
  | zero => exact ⟨∅, by simp⟩
  | succ r ih =>
    obtain ⟨K, sub, card, top⟩ := ih
    obtain empty | nonempty := (H \ K).eq_empty_or_nonempty
    · exact ⟨K, sub, by omega, fun y hy => absurd (empty ▸ hy) (notMem_empty y)⟩
    obtain ⟨x, hx, best⟩ := exists_max_image _ π nonempty
    have card : #(insert x K) = r + 1 := by rw [card_insert_of_notMem (mem_sdiff.1 hx).2, (top x hx).1]
    refine ⟨insert x K, insert_subset (mem_sdiff.1 hx).1 sub, card.le, fun y hy => ?_⟩
    have hy := sdiff_subset_sdiff Subset.rfl (subset_insert x K) hy
    exact ⟨card, (forall_mem_insert ..).2 ⟨best y hy, (top y hy).2⟩⟩

variable [Coded Λ]

/-- **If there is no clue, then the lists catch every cover.** Otherwise the `r` labels of the cover with the highest scores
would be a good guess. -/
theorem catches_of_no_clue (hB : Solves G s m j T B) (ok : P.Suffice s (Fintype.card Γ) c) (j_pos : ∀ g, 0 < j g)
    (stuck : findClue P T B I π = none) {H : Finset Λ} (cover : IsCover G s m I H) (small : #H ≤ s) :
    (H ∩ shortList P π).Nonempty ∨ Catches (fun g => j g + P.r) (longList P T π) H := by
  by_contra missed
  obtain ⟨missedShort, missedLong⟩ := not_or.1 missed
  have r_pos : (0 : ℚ) < P.r := Nat.cast_pos.2 ok.r_pos
  obtain ⟨K, sub, card, top⟩ := exists_highest H π P.r
  have cheap : ∑ l ∈ K, π l ≤ 1 / 2 :=
    calc _ ≤ #K • (1 / (2 * P.r) : ℚ) := sum_le_card_nsmul _ _ _ fun l hl =>
          not_lt.1 fun high => missedShort ⟨l, mem_inter.2 ⟨sub hl, mem_filter.2 ⟨mem_univ _, high⟩⟩⟩
      _ ≤ P.r * (1 / (2 * P.r) : ℚ) :=
        (nsmul_eq_mul ..).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 card) (by positivity))
      _ = 1 / 2 := by field_simp
  have few : ¬Catches j (longList P T π) (H \ K) := fun ⟨g, caught⟩ => missedLong ⟨g, by
    obtain ⟨y, hy⟩ := card_pos.1 (Nat.cast_pos.1 ((j_pos g).trans_le caught))
    obtain ⟨full, higher⟩ := top y (mem_inter.1 hy).1
    have high : K ⊆ H ∩ longList P T π g := fun x hx =>
      mem_inter.2 ⟨sub hx, mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_inter.1 hy).2).2.trans_le (higher x hx)⟩⟩
    rw [← card_sdiff_add_card_eq_card high, full, Nat.cast_add, ← sdiff_inter_right_comm]
    exact add_le_add caught le_rfl⟩
  refine List.find?_eq_none.1 stuck _ (List.mem_map_of_mem (mem_sorted.2 (mem_filter.2 ⟨mem_univ K, card, cheap⟩))) ?_
  rw [trial_succeeds hB ok.rounds cover small few]
  rfl

/-! ## Scores -/

section

variable {Λ : Type} {w : Λ → ℚ}

theorem Parameters.one_le_mul_padded (N_pos : 0 < P.N) (nonneg : ∀ l, 0 ≤ w l) (l : Λ) : 1 ≤ P.N * P.padded w l := by
  rw [padded, mul_add, mul_one_div_cancel (Nat.cast_pos.2 N_pos).ne']
  exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (nonneg l))

theorem Parameters.padded_pos (N_pos : 0 < P.N) (nonneg : ∀ l, 0 ≤ w l) (l : Λ) : 0 < P.padded w l :=
  add_pos_of_nonneg_of_pos (nonneg l) (one_div_pos.2 (Nat.cast_pos.2 N_pos))

theorem Parameters.score_cons (k : Concession Λ) (found : List (Concession Λ)) (l : Λ) :
    P.score w (k :: found) l = (1 + conceded k l / (2 * P.N * P.padded w l)) * P.score w found l := by
  simp only [score, List.map_cons, List.prod_cons, mul_div_assoc]

theorem Parameters.score_pos (N_pos : 0 < P.N) (nonneg : ∀ l, 0 ≤ w l) (found : List (Concession Λ)) (l : Λ) :
    0 < P.score w found l := by
  have : (0 : ℚ) < P.N := Nat.cast_pos.2 N_pos
  have := P.padded_pos N_pos nonneg l
  induction found with
  | nil => simpa [score] using N_pos
  | cons k found ih =>
    have := conceded_pos k l
    rw [score_cons]
    positivity

/-- The score of a label is exponential in what the clues concede on it, since `2 ^ a ≤ 1 + a` for `0 ≤ a ≤ 1`. -/
theorem Parameters.two_rpow_le_score (N_pos : 0 < P.N) (nonneg : ∀ l, 0 ≤ w l) (found : List (Concession Λ)) (l : Λ) :
    (2 : ℝ) ^ (((found.map (conceded · l)).sum / (2 * P.N * P.padded w l) : ℚ) : ℝ) ≤ (P.N * P.score w found l : ℚ) := by
  have large := P.one_le_mul_padded N_pos nonneg l
  induction found with
  | nil => simp [score, N_pos.ne']
  | cons k found ih =>
    have pos : 0 < conceded k l / (2 * P.N * P.padded w l) := div_pos (conceded_pos k l) (by linarith)
    have le : conceded k l / (2 * P.N * P.padded w l) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [conceded_le_one k l])
    rw [score_cons, List.map_cons, List.sum_cons, add_div, mul_left_comm]
    generalize conceded k l / (2 * P.N * P.padded w l) = a at pos le ⊢
    have bernoulli : (2 : ℝ) ^ (a : ℝ) ≤ 1 + a := by
      simpa [one_add_one_eq_two] using
        rpow_one_add_le_one_add_mul_self (s := 1) (p := a) (by norm_num) (mod_cast pos.le) (mod_cast le)
    rw [Rat.cast_mul (1 + a), Rat.cast_add, Rat.cast_add, Rat.cast_one, Real.rpow_add two_pos]
    exact mul_le_mul bernoulli ih (by positivity) (by positivity)

end

theorem clues_succ (n : ℕ) :
    clues P T B I (n + 1) = (findClue P T B I (P.score I.weight (clues P T B I n))).toList ++ clues P T B I n :=
  Function.iterate_succ_apply' ..

/-- Either every search has found a clue, or the next one fails. -/
theorem length_clues (n : ℕ) :
    (clues P T B I n).length = n ∨ findClue P T B I (P.score I.weight (clues P T B I n)) = none := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [clues_succ]
    cases eq : findClue P T B I (P.score I.weight (clues P T B I n)) with
    | none => exact .inr eq
    | some k => exact .inl (by simpa [eq] using ih)

theorem won_of_mem_clues {n : ℕ} {k : Concession Λ} (h : k ∈ clues P T B I n) : B (I.concede k) = none := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rw [clues_succ, List.mem_append, Option.mem_toList] at h
    exact h.elim (fun h => by simpa using List.find?_some h) ih

omit [Fintype V] [DecidableEq V] [DecidableEq Λ] [Coded Λ] in
theorem sum_le_of_padded {J : ℕ} (ok : P.Suffice s J c) (hI : I.Valid) (nonneg : ∀ l, 0 ≤ π l)
    (h : ∑ l, P.padded I.weight l * π l ≤ 4 * P.R) : P.N * ∑ l, π l ≤ 2 ^ P.D / 4 := by
  have N_pos : (0 : ℚ) < P.N := Nat.cast_pos.2 ok.N_pos
  have room : 4 * P.R ≤ c :=
    le_trans (Nat.mul_le_mul (by nlinarith [ok.r_pos, ok.J_pos]) (Nat.le_self_pow two_ne_zero _)) ok.room
  have room : (4 * P.R : ℚ) ≤ c := by exact_mod_cast room
  have start : (4 * c * P.N ^ 2 : ℚ) ≤ 2 ^ P.D := by exact_mod_cast ok.start
  have : ∑ l, π l ≤ P.N * c := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans room) N_pos.le)
    rw [mul_sum]
    exact sum_le_sum fun l _ =>
      (le_mul_of_one_le_left (nonneg l) (P.one_le_mul_padded ok.N_pos hI.nonneg l)).trans_eq (mul_assoc ..)
  linarith [mul_le_mul_of_nonneg_left this N_pos.le]

section

variable (hB : Solves G s m j T B) (ok : P.Suffice s (Fintype.card Γ) c) (pos : ∀ g, 0 < T g) (labels : Fintype.card Λ ≤ P.N)
include hB ok pos labels

/-- **The total score stays small** (6.3), because each clue is cheap. -/
theorem total_score (hI : I.Valid) :
    ∑ l, P.padded I.weight l * P.score I.weight (clues P T B I (4 * P.R * P.N)) l ≤ 4 * P.R := by
  have N_ge : (1 : ℚ) ≤ P.N := Nat.one_le_cast.2 ok.N_pos
  have R_ge : (1 : ℚ) ≤ P.R := Nat.one_le_cast.2 (Nat.zero_lt_of_lt ok.rounds)
  have bound {n : ℕ} (hn : n ≤ 4 * P.R * P.N) : 2 + n / (2 * P.N : ℚ) ≤ 4 * P.R := by
    have hn : (n : ℚ) ≤ 4 * P.R * P.N := by exact_mod_cast hn
    have : n / (2 * P.N : ℚ) ≤ 2 * P.R := (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith
  suffices ∀ n ≤ 4 * P.R * P.N, ∑ l, P.padded I.weight l * P.score I.weight (clues P T B I n) l ≤ 2 + n / (2 * P.N) from
    (this _ le_rfl).trans (bound le_rfl)
  intro n hn
  induction n with
  | zero =>
    calc _ ≤ ∑ _l : Λ, 2 * (1 / P.N : ℚ) := sum_le_sum fun l _ => by
          rw [show clues P T B I 0 = [] from rfl, Parameters.score, List.map_nil, List.prod_nil, Parameters.padded]
          exact mul_le_mul_of_nonneg_right (by linarith [hI.le_one l, div_le_self zero_le_one N_ge]) (by positivity)
      _ ≤ P.N * (2 * (1 / P.N : ℚ)) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 labels) (by positivity)
      _ = _ := by push_cast; field_simp; ring
  | succ n ih =>
    have ih := ih (by omega)
    rw [clues_succ, Nat.cast_succ, add_div]
    have nonneg (l) := (P.score_pos ok.N_pos hI.nonneg (clues P T B I n) l).le
    cases eq : findClue P T B I (P.score I.weight (clues P T B I n)) with
    | none => exact ih.trans (add_le_add le_rfl (le_add_of_nonneg_right (by positivity)))
    | some k =>
      obtain ⟨K, hK, trialEq⟩ := List.mem_map.1 (List.mem_of_find?_eq_some eq)
      have cheap := trialEq ▸ trial_cost (I := I) hB ok pos nonneg
        ((le_mul_of_one_le_left (sum_nonneg fun l _ => nonneg l) N_ge).trans
          (sum_le_of_padded ok hI nonneg (ih.trans (bound (by omega))))) (mem_sorted.1 hK)
      refine le_trans (le_of_eq ?_) ((add_le_add ih (div_le_div_of_nonneg_right cheap (by positivity))).trans_eq (add_assoc ..))
      rw [sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      have := P.padded_pos ok.N_pos hI.nonneg l
      rw [Option.toList_some, List.singleton_append, P.score_cons]
      field_simp

/-- **If Bob has a candidate, then the clues run out.** Each clue concedes a weight of 1 on its leaves, and the scores of
their labels are bounded. -/
theorem length_clues_lt (hI : I.Valid) (bob : G.Reaches s m false I.root (· ∉ I.won)) :
    (clues P T B I (4 * P.R * P.N)).length < 4 * P.R * P.N := by
  obtain ⟨Z, small, notWon, reach⟩ := bob.exists_leaves
  have N_pos : (0 : ℚ) < P.N := Nat.cast_pos.2 ok.N_pos
  have total := total_score hB ok pos labels hI
  have meets (k) (hk : k ∈ clues P T B I (4 * P.R * P.N)) : 1 ≤ ∑ p ∈ Z, ∑ l ∈ I.labels p, conceded k l := by
    by_contra light
    refine hB.won (I.concede_valid k) (won_of_mem_clues hk) (reach.mono fun p hp won => light ?_)
    exact ((mem_filter.1 won).2.resolve_left (notWon p hp)).trans
      (single_le_sum (f := fun p => ∑ l ∈ I.labels p, conceded k l) (fun _ _ => sum_nonneg fun l _ => (conceded_pos k l).le) hp)
  generalize clues P T B I (4 * P.R * P.N) = found at total meets ⊢
  have score_pos := P.score_pos ok.N_pos hI.nonneg found
  have label (l) : (found.map (conceded · l)).sum ≤ P.D * (2 * P.N * P.padded I.weight l) := by
    have bounded : P.N * P.score I.weight found l ≤ 2 ^ P.D :=
      (mul_le_mul_of_nonneg_left (single_le_sum (fun l _ => (score_pos l).le) (mem_univ l)) N_pos.le).trans <|
        (sum_le_of_padded ok hI (fun l => (score_pos l).le) total).trans (div_le_self (by positivity) (by norm_num))
    have := (P.two_rpow_le_score ok.N_pos hI.nonneg found l).trans (Rat.cast_le.2 bounded)
    rw [Rat.cast_pow, Rat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff one_lt_two] at this
    rwa [← div_le_iff₀ (mul_pos (by positivity) (P.padded_pos ok.N_pos hI.nonneg l)), ← Rat.cast_le (K := ℝ), Rat.cast_natCast]
  have leaf (p) (hp : p ∈ Z) : ∑ l ∈ I.labels p, P.padded I.weight l ≤ 2 := by
    have : #(I.labels p) * (1 / P.N : ℚ) ≤ 1 := by
      rw [mul_one_div, div_le_one N_pos]
      exact Nat.cast_le.2 ((card_le_univ _).trans labels)
    simp only [Parameters.padded, sum_add_distrib, sum_const, nsmul_eq_mul]
    linarith [hI.leaf p (notWon p hp)]
  have : (found.length : ℚ) ≤ #Z * (P.D * (2 * P.N * 2)) :=
    calc (found.length : ℚ) ≤ ∑ p ∈ Z, ∑ l ∈ I.labels p, (found.map (conceded · l)).sum := by
          have := Multiset.sum_map_le_sum_map (s := (found : Multiset (Concession Λ))) _ _ meets
          simp only [Multiset.sum_map_sum] at this
          simpa using this
      _ ≤ ∑ _p ∈ Z, P.D * (2 * P.N * 2 : ℚ) := sum_le_sum fun p hp => (sum_le_sum fun l _ => label l).trans <| by
          rw [← mul_sum, ← mul_sum]
          gcongr
          exact leaf p hp
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  calc found.length ≤ #Z * (P.D * (2 * P.N * 2)) := by exact_mod_cast this
    _ ≤ 4 * (s * P.D) * P.N := (Nat.mul_le_mul_right _ small).trans_eq (by ring)
    _ < _ := Nat.mul_lt_mul_of_pos_right (by linarith [ok.rounds]) ok.N_pos

/-- **The lists are not long,** by Markov's inequality. -/
theorem weight_high_scores (hI : I.Valid) {t : ℚ} (t_pos : 0 < t) :
    ∑ l with 1 / t < P.score I.weight (clues P T B I (4 * P.R * P.N)) l, I.weight l ≤ 4 * P.R * t := by
  rw [← div_le_iff₀ t_pos, sum_div, sum_filter]
  refine le_trans (sum_le_sum fun l _ => ?_) (total_score hB ok pos labels hI)
  have padded := P.padded_pos ok.N_pos hI.nonneg l
  split_ifs with high
  · exact (div_eq_mul_one_div ..).trans_le
      (mul_le_mul (le_add_of_nonneg_right (by positivity)) high.le (by positivity) padded.le)
  · exact (mul_pos padded (P.score_pos ok.N_pos hI.nonneg _ l)).le

/-- **Lemma 6.5.** The grades `(j, T)` become `(j + r, c T)`, and there is a new grade `(1, c)`. -/
theorem Solves.raiseQuotas (j_pos : ∀ g, 0 < j g) :
    Solves G s m (fun g : Option Γ => g.elim 1 (j · + P.r)) (fun g => g.elim c (c * T ·)) (raiseQuotas P T B) where
  won hI eq bob := by simp [ParityInterpolation.raiseQuotas, (length_clues_lt hB ok pos labels hI bob).ne] at eq
  length hI eq g := by
    obtain ⟨-, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 eq
    have r_ge : (1 : ℚ) ≤ P.r := Nat.one_le_cast.2 ok.r_pos
    have R_ge : (1 : ℚ) ≤ P.R := Nat.one_le_cast.2 (Nat.zero_lt_of_lt ok.rounds)
    have J_ge : (1 : ℚ) ≤ Fintype.card Γ := Nat.one_le_cast.2 ok.J_pos
    have room : (16 * P.r * Fintype.card Γ * P.R ^ 2 : ℚ) ≤ c := by exact_mod_cast ok.room
    cases g with
    | none =>
      refine (weight_high_scores hB ok pos labels hI (t := 2 * P.r) (by positivity)).trans (le_trans ?_ room)
      generalize (Fintype.card Γ : ℚ) = J at J_ge ⊢
      calc (4 * P.R * (2 * P.r) : ℚ) = 8 * P.r * 1 * P.R ^ 1 := by ring
        _ ≤ _ := by gcongr <;> first | assumption | norm_num
    | some g =>
      have T_pos : (0 : ℚ) < T g := Nat.cast_pos.2 (pos g)
      have := weight_high_scores hB ok pos labels hI (t := 4 * Fintype.card Γ * P.R * T g)
      simp only [Option.elim_some, longList, Nat.cast_mul]
      generalize (Fintype.card Γ : ℚ) = J at J_ge room this ⊢
      calc _ ≤ 16 * 1 * J * P.R ^ 2 * T g := (this (by positivity)).trans_eq (by ring)
        _ ≤ 16 * P.r * J * P.R ^ 2 * T g := by gcongr
        _ ≤ _ := by gcongr
  catches hI eq cover := by
    obtain ⟨early, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 eq
    obtain ⟨H, sub, small, cover⟩ := cover.exists_small
    refine Catches.mono ?_ sub
    obtain short | ⟨g, long⟩ := catches_of_no_clue hB ok j_pos ((length_clues _).resolve_left early) cover small
    · exact ⟨none, Nat.one_le_cast.2 short.card_pos⟩
    · exact ⟨some g, long⟩

end

end ParityInterpolation
