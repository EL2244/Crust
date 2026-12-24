import Shared.Probability.Basic

/-!
# Many trials at one input

Section 16.2. Choose M trials at random, add all of their histories, and pad the result to about k ones. For each trial,
the other histories and the padding form a starting set that is independent of it. The padding depends on the trial only
through one of h numbers, so many trials take place at the very same input.
-/

namespace Majority.Circuits
open Finset

variable {ι P : Type} [DecidableEq ι]

/-- A way to draw a trial `π`, which consists of a variable of `Λ` and its history. -/
structure Trials (ι P : Type) (Λ : Finset ι) (h : ℕ) where
  law : Law P
  var : P → ι
  history : P → Finset ι
  var_mem : ∀ π, var π ∈ Λ
  var_notMem : ∀ π, var π ∉ history π
  history_subset : ∀ π, history π ⊆ Λ
  card_history : ∀ π, #(history π) < h
  spread : ∀ B : Finset ι, (law.pr fun π => var π ∈ B) ≤ #B / #Λ

namespace Trials
variable {Λ : Finset ι} {h M : ℕ} (T : Trials ι P Λ h)

/-- Everything that the trial adds. -/
def added (π : P) : Finset ι := insert (T.var π) (T.history π)

theorem card_added (π : P) : #(T.added π) ≤ h := (card_insert_le _ _).trans (T.card_history π)

/-- The union of the sets `H` of all trials but the `i`-th. -/
def others (H : P → Finset ι) (π : Fin M → P) (i : Fin M) : Finset ι := (univ.erase i).biUnion fun j => H (π j)

theorem others_update (H : P → Finset ι) (π : Fin M → P) (i : Fin M) (a : P) :
    others H (Function.update π i a) i = others H π i :=
  biUnion_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.1 hj).1]

theorem card_others {H : P → Finset ι} (small : ∀ a, #(H a) ≤ h) (π : Fin M → P) (i : Fin M) : #(others H π i) ≤ M * h :=
  (card_biUnion_le_card_mul _ _ h fun j _ => small (π j)).trans (Nat.mul_le_mul_right h (card_finset_fin_le _))

/-- Rᵢ: the histories of the other trials, padded to `k` variables. -/
def start (pad : ℕ → Finset ι) (k : ℕ) (π : Fin M → P) (i : Fin M) : Finset ι :=
  others T.history π i ∪ pad (k - #(others T.history π i))

/-- A trial succeeds if its variable is quiet and is not added by anything else. -/
def Succeeds (quiet : Finset ι → ι → Prop) (pad : ℕ → Finset ι) (k : ℕ) (A : Finset ι) (π : Fin M → P) (i : Fin M) : Prop :=
  quiet (T.start pad k π i ∪ A ∪ T.history (π i)) (T.var (π i)) ∧ T.var (π i) ∉ A ∪ others T.added π i

variable (quiet : Finset ι → ι → Prop) {pad : ℕ → Finset ι} {k : ℕ} {A Pad : Finset ι}

/-- Collisions are rare. -/
theorem le_pr_succeeds (i : Fin M) :
    ((T.law.iid (Fin M)).ex fun π => T.law.pr fun a => quiet (T.start pad k π i ∪ A ∪ T.history a) (T.var a)) -
      (#A + M * h : ℕ) / #Λ ≤ (T.law.iid (Fin M)).pr fun π => T.Succeeds quiet pad k A π i := by
  rw [Law.pr_pi_update _ i, sub_le_iff_le_add, ← (T.law.iid (Fin M)).ex_const (_ / _), ← Law.ex_add]
  refine Law.ex_mono _ fun π => ?_
  simp only [Succeeds, start, others_update, Function.update_self]
  refine (T.law.pr_le_add (G := fun a => T.var a ∈ A ∪ others T.added π i) fun a q => (em' _).imp_left (And.intro q)).trans ?_
  refine add_le_add le_rfl ((T.spread _).trans (div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)))
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_others T.card_added π i) _)

/-- The variables `Y` are all quiet at the input `X`, which contains their histories and has just over `k` ones. -/
structure Gathered (k extra : ℕ) (Pad X Y : Finset ι) : Prop where
  subset : X ⊆ Λ ∪ Pad
  card_ge : k ≤ #X
  card_le : #X ≤ k + extra
  quiet : ∀ y ∈ Y, y ∉ X ∧ quiet X y ∧ ∃ π, T.var π = y ∧ T.history π ⊆ X

/-- One in `h` of the successful trials takes place at the same input. -/
theorem exists_gathered (padding : ∀ j ≤ k, pad j ⊆ Pad ∧ #(pad j) = j) (apart : Disjoint Λ Pad) (room : M * h ≤ k) (hA : A ⊆ Λ)
    (hM : 0 < M) (π : Fin M → P) {I : Finset (Fin M)} (success : ∀ i ∈ I, T.Succeeds quiet pad k A π i) :
    ∃ X Y, T.Gathered quiet k (#A + h) Pad X Y ∧ #I ≤ h * #Y := by
  let all := univ.biUnion fun j => T.history (π j)
  let size (i) := #(others T.history π i)
  have split (i) : others T.history π i ∪ T.history (π i) = all := by
    rw [union_comm, others, ← biUnion_insert (t := fun j => T.history (π j)), insert_erase (mem_univ i)]
  have input (i) : T.start pad k π i ∪ A ∪ T.history (π i) = all ∪ A ∪ pad (k - size i) := by
    rw [← split i, start]; ac_rfl
  have range (i) : size i ≤ #all ∧ #all < size i + h :=
    split i ▸ ⟨card_le_card subset_union_left, (card_union_le _ _).trans_lt (Nat.add_lt_add_left (T.card_history _) _)⟩
  -- Take the most popular amount of padding.
  obtain ⟨i, -, popular⟩ := exists_max_image univ (fun i => #{j ∈ I | size j = size i}) ⟨⟨0, hM⟩, mem_univ _⟩
  obtain ⟨padSubset, padCard⟩ := padding (k - size i) (Nat.sub_le _ _)
  have fits : size i ≤ k := (card_others (fun a => (T.card_history a).le) π i).trans room
  have allSubset : all ∪ A ⊆ Λ := union_subset (biUnion_subset.2 fun j _ => T.history_subset _) hA
  have card := card_union_of_disjoint (apart.mono allSubset padSubset)
  have fresh {j l} (hj : j ∈ I) (e : T.var (π j) ∈ T.added (π l)) : l = j := by_contra fun ne =>
    (success j hj).2 (mem_union_right _ (mem_biUnion.2 ⟨l, mem_erase.2 ⟨ne, mem_univ l⟩, e⟩))
  refine ⟨all ∪ A ∪ pad (k - size i), {j ∈ I | size j = size i}.image fun j => T.var (π j),
    ⟨union_subset_union allSubset padSubset, ?_, ?_, ?_⟩, ?_⟩
  · have := card_le_card (subset_union_left (s₁ := all) (s₂ := A)); have := range i; omega
  · have := card_union_le all A; have := range i; omega
  · simp only [mem_image, mem_filter]
    rintro _ ⟨j, ⟨hj, same⟩, rfl⟩
    refine ⟨?_, same ▸ input j ▸ (success j hj).1, π j, rfl, same ▸ input j ▸ subset_union_right⟩
    simp only [mem_union, not_or]
    refine ⟨⟨fun mem => ?_, fun mem => (success j hj).2 (mem_union_left _ mem)⟩,
      fun mem => disjoint_left.1 apart (T.var_mem _) (padSubset mem)⟩
    obtain ⟨l, -, mem⟩ := mem_biUnion.1 mem
    exact T.var_notMem _ (fresh hj (mem_insert_of_mem mem) ▸ mem)
  · rw [card_image_of_injOn fun j hj l _ (e : T.var (π j) = T.var (π l)) =>
      (fresh (mem_filter.1 hj).1 (e ▸ mem_insert_self _ _)).symm, mul_comm]
    refine (card_le_mul_card_image (f := size) I #{j ∈ I | size j = size i} fun s hs => ?_).trans (Nat.mul_le_mul_left _ ?_)
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hs
      exact popular j (mem_univ j)
    · refine (card_le_card (t := Icc (#all + 1 - h) #all) fun s hs => ?_).trans (by rw [Nat.card_Icc]; omega)
      obtain ⟨j, -, rfl⟩ := mem_image.1 hs
      exact mem_Icc.2 (by have := range j; omega)

/-- **Lemma 16.4.** There is a random starting set `R` with this property: if a trial from `R ∪ A` is often quiet, then
many variables are quiet at one input. -/
theorem exists_random_start (apart : Disjoint Λ Pad) (enough : k ≤ #Pad) (room : M * h ≤ k) (hM : 0 < M) :
    ∃ R : Law (Finset ι), ∀ A ⊆ Λ, ∃ X Y, T.Gathered quiet k (#A + h) Pad X Y ∧
      M * ((R.ex fun S => T.law.pr fun a => quiet (S ∪ A ∪ T.history a) (T.var a)) - (#A + M * h : ℕ) / #Λ) ≤ (h * #Y : ℕ) := by
  classical
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  choose! pad padding using fun j (hj : j ≤ k) => exists_subset_card_eq (hj.trans enough)
  refine ⟨(unif (Fin M)).bind fun i => (T.law.iid (Fin M)).map fun π => T.start pad k π i, fun A hA => ?_⟩
  obtain ⟨π, many⟩ := (T.law.iid (Fin M)).exists_ex_le fun π => (#{i | T.Succeeds quiet pad k A π i} : ℝ)
  obtain ⟨X, Y, gathered, count⟩ := T.exists_gathered quiet padding apart room hA hM π
    (I := {i | T.Succeeds quiet pad k A π i}) fun i hi => (mem_filter.1 hi).2
  refine ⟨X, Y, gathered, le_trans ?_ (many.trans (Nat.cast_le.2 count))⟩
  rw [Law.ex_card_filter, sum_eq_card_mul_ex_unif, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (Law.ex_mono _ (T.le_pr_succeeds quiet))) (Nat.cast_nonneg M)
  rw [Law.ex_sub, Law.ex_const]
  rfl

/-- A bounded function cannot keep growing. So after at most `N` trials have been added to `A`, one more adds little to
it. -/
theorem exists_settled {f : Finset ι → ℝ} {ε : ℝ} (hε : 0 < ε) {N : ℕ} (nonneg : 0 ≤ f ∅) (bounded : ∀ A, f A ≤ N * ε) :
    ∃ A ⊆ Λ, #A ≤ N * h ∧ (T.law.ex fun π => f (A ∪ T.added π)) ≤ f A + ε := by
  by_contra! grows
  have greedy (j : ℕ) (hj : j ≤ N + 1) : ∃ A ⊆ Λ, #A ≤ j * h ∧ j * ε ≤ f A := by
    induction j with
    | zero => exact ⟨∅, empty_subset _, by simp, by simpa using nonneg⟩
    | succ j ih =>
      obtain ⟨A, hA, small, large⟩ := ih (by omega)
      obtain ⟨π, best⟩ := T.law.exists_ex_le fun π => f (A ∪ T.added π)
      refine ⟨A ∪ T.added π, union_subset hA (insert_subset (T.var_mem π) (T.history_subset π)), ?_, ?_⟩
      · rw [Nat.succ_mul]; exact (card_union_le _ _).trans (Nat.add_le_add small (T.card_added π))
      · push_cast; linarith [grows A hA (small.trans (Nat.mul_le_mul_right h (by omega)))]
  obtain ⟨A, -, -, large⟩ := greedy (N + 1) le_rfl
  push_cast at large
  linarith [bounded A]

end Trials

end Majority.Circuits
