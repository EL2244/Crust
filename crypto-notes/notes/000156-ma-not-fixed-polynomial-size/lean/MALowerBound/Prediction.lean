import Shared.Probability.Basic
import Shared.Probability.Fourier.Bias

/-!
# Predicting one value from the others (Section 7)

A function has a description `τ` of `S` bits. Among any `2 S + 1` of its values, one lies in a short list that is
determined by the others. Candidates for `τ` have to match some of the first `S + 1` values. Each of the other `S`
values, the spare values, is stretched into a linear equation on `τ`, where a random equation would ordinarily be used.
Either the equation leaves a candidate, as a random one would, or the spare value is one of a few exceptions, and is
predicted for that reason.

Bits and equations are numbered from 0 here, and from 1 in the paper.
-/

noncomputable section

namespace MALowerBound.Prediction

open Finset Classical

variable {S : ℕ} {Symbol : Type}

/-- The places of the values `u₀, …, u_S` that are matched, and of the `S` spare values `v_j`. -/
abbrev Place (S : ℕ) : Type := Fin (S + 1) ⊕ Fin S

/- `G` stretches a symbol, `Γ τ` lists the values of the candidate `τ`, and `a` holds the true values. -/
variable (G : Symbol → Fin S → ZMod 2) (Γ : (Fin S → ZMod 2) → Fin (S + 1) → Symbol) (a : Place S → Symbol)

/-- The linear form (7.1). The equation `form G j σ τ = 0` determines bit `j` of `τ` from the earlier bits. -/
def form (j : Fin S) (σ : Symbol) (τ : Fin S → ZMod 2) : ZMod 2 := τ j + ∑ t, if t < j then G σ t * τ t else 0

/-- The set `A_j` of Definition 7.1: `τ` matches the values before `j`, and satisfies the equations from `j` on. -/
def IsCandidate (j : ℕ) (τ : Fin S → ZMod 2) : Prop :=
  (∀ i : Fin (S + 1), i.val < j → Γ τ i = a (.inl i)) ∧ ∀ i : Fin S, j ≤ i.val → form G i (a (.inr i)) τ = 0

/-- The lists `P_j` and `Q_j`. For a matched value, the values that the candidates take there. For a spare value, the
symbols whose equation would leave no candidate. -/
def IsListed : Place S → Symbol → Prop
  | .inl j, σ => ∃ τ, IsCandidate G Γ a j τ ∧ Γ τ j = σ
  | .inr j, σ => ¬∃ τ, IsCandidate G Γ a (j + 1) τ ∧ form G j σ τ = 0

/-- The list for the place `s`. -/
def list [Fintype Symbol] (s : Place S) : Finset Symbol := {σ | IsListed G Γ a s σ}

variable {G Γ a}

@[simp] theorem mem_list [Fintype Symbol] {s : Place S} {σ : Symbol} : σ ∈ list G Γ a s ↔ IsListed G Γ a s σ := by
  simp [list]

/-- The list for a place does not depend on the value at that place. -/
theorem list_congr [Fintype Symbol] {a' : Place S → Symbol} {s : Place S} (h : ∀ s' ≠ s, a s' = a' s') :
    list G Γ a s = list G Γ a' s := by
  ext σ
  have same {j : ℕ} (u : ∀ i : Fin (S + 1), i.val < j → .inl i ≠ s) (v : ∀ i : Fin S, j ≤ i.val → .inr i ≠ s) (τ) :
      IsCandidate G Γ a j τ ↔ IsCandidate G Γ a' j τ :=
    and_congr (forall₂_congr fun i hi => by rw [h _ (u i hi)]) (forall₂_congr fun i hi => by rw [h _ (v i hi)])
  rcases s with j | j
  · simp only [mem_list, IsListed, same (j := j) (by rintro i lt ⟨⟩; omega) (by simp)]
  · simp only [mem_list, IsListed, same (j := j + 1) (by simp) (by rintro i lt ⟨⟩; omega)]

/-- **Either a spare value does its job, or it is predicted** (7.2). Both sides say that no candidate survives when the
value `u_j` and the equation from `v_j` are imposed together. -/
theorem isListed_spare_iff (j : Fin S) :
    IsListed G Γ a (.inr j) (a (.inr j)) ↔ ¬IsListed G Γ a (.inl j.castSucc) (a (.inl j.castSucc)) := by
  refine not_congr (exists_congr fun τ => ⟨fun ⟨⟨matched, solved⟩, new⟩ => ?_, fun ⟨⟨matched, solved⟩, new⟩ => ?_⟩)
  · refine ⟨⟨fun i hi => matched i (Nat.lt_succ_of_lt hi), fun i hi => ?_⟩, matched _ (Nat.lt_succ_self _)⟩
    rcases Nat.eq_or_lt_of_le hi with eq | lt
    exacts [Fin.ext (a := j) eq ▸ new, solved i lt]
  · refine ⟨⟨fun i hi => ?_, fun i hi => solved i (Nat.le_of_succ_le hi)⟩, solved j le_rfl⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | lt
    exacts [Fin.ext (b := j.castSucc) eq ▸ new, matched i lt]

/-- The equations determine a candidate from its first `j` bits. -/
theorem IsCandidate.eq_of_agree {j : ℕ} {τ τ' : Fin S → ZMod 2} (h : IsCandidate G Γ a j τ)
    (h' : IsCandidate G Γ a j τ') (agree : ∀ t : Fin S, t.val < j → τ t = τ' t) : τ = τ' := by
  funext ⟨i, hi⟩
  induction i using Nat.strongRecOn with | ind i earlier
  rcases Nat.lt_or_ge i j with lt | le
  · exact agree _ lt
  have same := (h.2 ⟨i, hi⟩ le).trans (h'.2 ⟨i, hi⟩ le).symm
  refine add_right_cancel (same.trans (congrArg _ (sum_congr rfl fun t _ => ?_)))
  split_ifs with lt
  exacts [congrArg _ (earlier t lt t.2).symm, rfl]

section Exceptions

variable [Fintype Symbol] [Nonempty Symbol] {β : ℝ}

/-- A random equation tells two strings apart about half of the time, if they differ in a bit that it reads. -/
theorem correlation_le (biased : (law G).SmallBias β) (hβ : 0 ≤ β) {j : Fin S} {τ τ' : Fin S → ZMod 2}
    (differ : ∃ t ≤ j, τ t ≠ τ' t) :
    ((unif Symbol).ex fun σ => bitSign (form G j σ τ) * bitSign (form G j σ τ')) ≤ β := by
  let y (t : Fin S) : ZMod 2 := if t < j then τ t + τ' t else 0
  have sum (σ : Symbol) : form G j σ τ + form G j σ τ' = τ j + τ' j + y ⬝ᵥ G σ := by
    rw [form, form, add_add_add_comm, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun t _ => by simp only [y]; split_ifs <;> ring)
  have factor : ((unif Symbol).ex fun σ => bitSign (form G j σ τ) * bitSign (form G j σ τ')) =
      bitSign (τ j + τ' j) * (law G).bias y := by
    simp only [Law.bias, ← Law.ex_const_mul, ← bitSign_add, sum]
    rfl
  have unequal : ∀ b c : ZMod 2, b ≠ c → b + c = 1 := by decide
  rw [factor]
  by_cases zero : y = 0
  · -- The strings differ only in bit `j`, and every equation tells them apart.
    obtain ⟨t, le, ne⟩ := differ
    obtain rfl : t = j := le.eq_or_lt.resolve_right fun lt => by simpa [y, lt, unequal _ _ ne] using congrFun zero t
    simpa [zero, unequal _ _ ne, Law.bias] using neg_one_lt_zero.le.trans hβ
  · exact (le_abs_self _).trans (by simpa [abs_mul] using biased y zero)

/-- **Few equations reject all of a large set**, by the second moment method. -/
theorem few_exceptions (biased : (law G).SmallBias β) (hβ : 0 ≤ β) {j : Fin S} {A : Finset (Fin S → ZMod 2)}
    (nonempty : 0 < #A) (differ : ∀ τ ∈ A, ∀ τ' ∈ A, τ ≠ τ' → ∃ t ≤ j, τ t ≠ τ' t) :
    ((unif Symbol).pr fun σ => ∀ τ ∈ A, form G j σ τ ≠ 0) ≤ β + 1 / #A := by
  have pos : (0 : ℝ) < #A := by exact_mod_cast nonempty
  let X (σ : Symbol) : ℝ := ∑ τ ∈ A, bitSign (form G j σ τ)
  have moment : ((unif Symbol).ex fun σ => X σ ^ 2) ≤ ∑ τ ∈ A, ∑ τ' ∈ A, (β + if τ = τ' then 1 else 0) := by
    simp only [X, sq, sum_mul_sum, Law.ex_sum]
    refine sum_le_sum fun τ hτ => sum_le_sum fun τ' hτ' => ?_
    split_ifs with eq
    · simpa [eq] using hβ
    · simpa using correlation_le biased hβ (differ τ hτ τ' hτ' eq)
  have total : ∑ τ ∈ A, ∑ τ' ∈ A, (β + if τ = τ' then 1 else 0) = ∑ _τ ∈ A, (#A * β + 1) :=
    sum_congr rfl fun τ hτ => by simp [sum_add_distrib, hτ]
  have extreme (σ : Symbol) (all : ∀ τ ∈ A, form G j σ τ ≠ 0) : X σ = ∑ _τ ∈ A, -1 :=
    sum_congr rfl fun τ hτ => by simp [(by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ (all τ hτ)]
  calc _ ≤ (unif Symbol).pr fun σ => (#A : ℝ) ^ 2 ≤ X σ ^ 2 := Law.pr_mono _ fun σ all => by simp [extreme σ all]
    _ ≤ ((unif Symbol).ex fun σ => X σ ^ 2) / (#A : ℝ) ^ 2 := Law.pr_ge_le _ (fun _ => sq_nonneg _) (pow_pos pos 2)
    _ ≤ β + 1 / #A := by
      rw [div_le_iff₀ (pow_pos pos 2)]
      refine (moment.trans_eq total).trans_eq ?_
      rw [sum_const, nsmul_eq_mul]
      field_simp

/-- If the list for `u_(j+1)` is long, then there are many candidates, and so the list for `v_j` is short. -/
theorem card_list_spare_le (biased : (law G).SmallBias β) (hβ : 0 ≤ β) {j : Fin S} {θ : ℕ} (hθ : 1 ≤ θ)
    (long : θ ≤ #(list G Γ a (.inl j.succ))) : #(list G Γ a (.inr j)) ≤ (β + 1 / θ) * Fintype.card Symbol := by
  let A : Finset (Fin S → ZMod 2) := {τ | IsCandidate G Γ a (j + 1) τ}
  have many : θ ≤ #A := long.trans <| le_trans (card_le_card fun σ => by simp [A, IsListed])
    (card_image_le (f := fun τ => Γ τ j.succ))
  have few := few_exceptions (j := j) (A := A) biased hβ (hθ.trans many) fun τ hτ τ' hτ' ne => by
    by_contra! agree
    exact ne ((mem_filter.1 hτ).2.eq_of_agree (mem_filter.1 hτ').2 fun t lt => agree t (Nat.le_of_lt_succ lt))
  rw [← div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  calc (#(list G Γ a (.inr j)) / Fintype.card Symbol : ℝ) = (unif Symbol).pr (IsListed G Γ a (.inr j)) := by
        rw [pr_unif, list]
    _ ≤ β + 1 / #A := le_trans (Law.pr_mono _ fun σ => by simp [A, IsListed]) few
    _ ≤ β + 1 / θ := by gcongr

/-- **The prediction lemma** (Lemma 7.2). If `u` is in the range of `Γ`, then whatever the spare values are, some value
lies in its list and that list is short. -/
theorem prediction_lemma (biased : (law G).SmallBias β) (hβ : 0 ≤ β) (described : ∃ τ, ∀ i, Γ τ i = a (.inl i)) {θ : ℕ}
    (hθ : 1 ≤ θ) :
    (∃ j, a (.inl j) ∈ list G Γ a (.inl j) ∧ #(list G Γ a (.inl j)) ≤ θ) ∨
    ∃ j, a (.inr j) ∈ list G Γ a (.inr j) ∧ #(list G Γ a (.inr j)) ≤ (β + 1 / θ) * Fintype.card Symbol := by
  by_contra! long
  -- Trade values for equations, from `j = S` down. As long as nothing is predicted, `u_j` is on its list.
  have listed (j : Fin (S + 1)) : a (.inl j) ∈ list G Γ a (.inl j) := by
    induction j using Fin.reverseInduction with
    | last => exact mem_list.2 (described.imp fun τ h => ⟨⟨fun i _ => h i, fun i le => absurd i.2 le.not_gt⟩, h _⟩)
    | cast j above =>
      have short := card_list_spare_le biased hβ hθ (long.1 _ above).le
      by_contra unlisted
      exact (long.2 j (mem_list.2 ((isListed_spare_iff j).2 (mt mem_list.2 unlisted)))).not_ge short
  -- At `j = 0` all the equations are in force, and they leave only one candidate.
  refine (long.1 0 (listed 0)).not_ge (le_trans (card_le_one.2 fun σ hσ σ' hσ' => ?_) hθ)
  obtain ⟨τ, h, rfl⟩ := mem_list.1 hσ
  obtain ⟨τ', h', rfl⟩ := mem_list.1 hσ'
  rw [h.eq_of_agree h' nofun]

end Exceptions

end MALowerBound.Prediction
