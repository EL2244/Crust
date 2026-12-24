import RigidMatrices.Checking

/-!
# Adding up the terms with equal keys

Given a list of terms, each with a key and a weight, the verifier wants the total weight of any key. The paper sorts the
list. We add along a binary tree: the verifier guesses, for each node and each key, the total of the terms below that
node. A total counts as zero unless the guess also names one of its terms. So there is only one sum to check for each
term and each level, however many keys are possible.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset

section

variable {n P : ℕ} [NeZero P] (key weight : Fin n → ℕ) (guess : ℕ → ℕ → ℕ → Fin n × Fin P)

/-- The total weight of the terms with the key `c`, modulo `P`. -/
def tally (P : ℕ) [NeZero P] (c : ℕ) : Fin P := .ofNat P (∑ x, if key x = c then weight x else 0)

/-- The total weight of the terms with the key `c` below a node. -/
def weightBelow (level node c : ℕ) : ℕ := ∑ x : Fin n, if x / 2 ^ level = node ∧ key x = c then weight x else 0

/-- What the guess says that it is. -/
def subtotal (level node c : ℕ) : Fin P :=
  if (guess level node c).1 / 2 ^ level = node ∧ key (guess level node c).1 = c then (guess level node c).2 else 0

/-- The verifier follows each term from its leaf to the root, and checks the subtotals for its key. -/
def AddsUp (depth : ℕ) : Prop :=
  ∀ x : Fin n, (subtotal key guess 0 x (key x)).val = weight x % P ∧ ∀ l < depth,
    (subtotal key guess (l + 1) (x / 2 ^ (l + 1)) (key x)).val =
      ((subtotal key guess l (2 * (x / 2 ^ (l + 1))) (key x)).val +
        subtotal key guess l (2 * (x / 2 ^ (l + 1)) + 1) (key x)) % P

theorem weightBelow_zero (x : Fin n) : weightBelow key weight 0 x (key x) = weight x :=
  (sum_eq_single_of_mem x (mem_univ _) fun y _ ne => ite_eq_right fun h => ne (Fin.ext (by simpa using h.1))).trans (by simp)

theorem weightBelow_succ (l node c : ℕ) : weightBelow key weight (l + 1) node c =
    weightBelow key weight l (2 * node) c + weightBelow key weight l (2 * node + 1) c := by
  simp only [weightBelow, ← sum_add_distrib, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  exact sum_congr rfl fun x _ => by split_ifs <;> omega

/-- The true subtotals pass the checks. -/
theorem exists_addsUp [Nonempty (Fin n)] (depth : ℕ) :
    ∃ guess : ℕ → ℕ → ℕ → Fin n × Fin P, AddsUp key weight guess depth := by
  let term (l node c : ℕ) := Classical.epsilon fun x : Fin n => x / 2 ^ l = node ∧ key x = c
  let guess (l node c : ℕ) := (term l node c, Fin.ofNat P (weightBelow key weight l node c))
  have correct l node c : (subtotal key guess l node c).val = weightBelow key weight l node c % P := by
    by_cases found : ∃ x : Fin n, x / 2 ^ l = node ∧ key x = c
    · exact congrArg Fin.val (ite_eq_left (Classical.epsilon_spec found))
    · simp [subtotal, weightBelow, not_exists.1 found]
  exact ⟨guess, fun x => by
    simp only [correct, weightBelow_zero, weightBelow_succ, ← Nat.add_mod, implies_true, and_self]⟩

variable {key weight guess} {depth : ℕ}

/-- Only the true subtotals pass the checks. -/
theorem AddsUp.subtotal_eq (h : AddsUp key weight guess depth) :
    ∀ l ≤ depth, ∀ node c, (subtotal key guess l node c).val = weightBelow key weight l node c % P := by
  -- Where there is no term, both sides are zero.
  have of_terms {l} (h : ∀ x : Fin n, (subtotal key guess l (x / 2 ^ l) (key x)).val =
      weightBelow key weight l (x / 2 ^ l) (key x) % P) (node c) :
      (subtotal key guess l node c).val = weightBelow key weight l node c % P := by
    by_cases found : ∃ x : Fin n, x / 2 ^ l = node ∧ key x = c
    · obtain ⟨x, rfl, rfl⟩ := found
      exact h x
    · simp [subtotal, weightBelow, not_exists.1 found]
  intro l le
  induction l with
  | zero => exact of_terms fun x => by simpa [weightBelow_zero] using (h x).1
  | succ l ih =>
    exact of_terms fun x => by rw [(h x).2 l le, ih (by omega), ih (by omega), weightBelow_succ, ← Nat.add_mod]

/-- The subtotals at the root are the totals. -/
theorem AddsUp.root_eq (h : AddsUp key weight guess depth) (fits : n ≤ 2 ^ depth) :
    (fun c => subtotal key guess depth 0 c) = tally key weight P := by
  ext c
  have root (x : Fin n) : x.val / 2 ^ depth = 0 := Nat.div_eq_of_lt (x.2.trans_le fits)
  simp only [h.subtotal_eq _ le_rfl, weightBelow, root, true_and, tally, Fin.val_ofNat]

end

/-- A verifier that can afford to run through the terms has access to the totals of all keys. -/
theorem checkable_tally {Γ : Type} [Context Γ] {e n P : Γ → ℕ} [∀ γ, NeZero (n γ)] [∀ γ, NeZero (P γ)]
    (key weight : ∀ γ, Fin (n γ) → ℕ) (Q : ∀ γ, (ℕ → Fin (P γ)) → Prop) (fits : ∀ γ, n γ ≤ 2 ^ (2 * logOrder γ))
    (hQ : Checkable (fun x : Σ γ, ℕ → Fin (P γ) => e x.1) fun x => Q x.1 x.2 := by checkable)
    (size : HasExponent e n := by checkable) (hn : Accessible n := by checkable) (hP : Accessible P := by checkable)
    (hkey : Accessible key := by checkable) (hweight : Accessible weight := by checkable) :
    Checkable e fun γ => Q γ (tally (key γ) (weight γ) (P γ)) := by
  refine Checks.congr (P := fun γ => ∃ guess, AddsUp (P := P γ) (key γ) (weight γ) guess (2 * logOrder γ) ∧
    Q γ fun c => subtotal (key γ) guess (2 * logOrder γ) 0 c) (by checkable) fun γ => ⟨fun holds => ?_, ?_⟩
  · exact (exists_addsUp ..).imp fun _ h => ⟨h, (h.root_eq (fits γ)).symm ▸ holds⟩
  · exact fun ⟨_, h, holds⟩ => h.root_eq (fits γ) ▸ holds

end RigidMatrices.AlmostLinear
