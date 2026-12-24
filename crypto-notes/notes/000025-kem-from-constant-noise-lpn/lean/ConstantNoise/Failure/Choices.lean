import ConstantNoise.Failure.Candidates
import ConstantNoise.Failure.Profiles

/-!
# The choices that the decoder goes through

A choice consists of five places and a rank for each. The decoder's rule is monotone, so the admissible tuples of
classes can be listed by raising each class until the rule first objects.
-/

noncomputable section
namespace ConstantNoise.Failure

/-! ## The rule is monotone -/

/-- The paper's W(d). -/
def depthCost (d : ℕ) : ℕ := if d < 2 then 0 else 38 + d + d ^ 3 / 4500

/-- The paper's p_o. -/
def penalty (ones : ℕ) : ℕ := [0, 37, 60, 86, 96, 96].getD ones 0

theorem depthCost_mono : Monotone depthCost := fun d d' le => by
  have := Nat.pow_le_pow_left le 3
  unfold depthCost
  split_ifs <;> omega

/-- When a depth rises above 1, its cost rises by more than the penalty can fall. -/
theorem penalty_add_cost_mono {ds ds' : List ℕ} (h : List.Forall₂ (· ≤ ·) ds ds') (ones : ℕ) (short : ones + ds.length ≤ 5) :
    penalty (ones + ds.count 1) + (ds.map depthCost).sum ≤ penalty (ones + ds'.count 1) + (ds'.map depthCost).sum := by
  induction h generalizing ones with
  | nil => exact le_rfl
  | @cons d d' ds ds' le _ ih =>
    rw [List.length_cons] at short
    have steps := (by decide : ∀ k < 5, penalty k ≤ penalty (k + 1) ∧ penalty (k + 1) ≤ penalty k + 37) (ones + ds.count 1)
      (by have := ds.count_le_length (a := 1); omega)
    have cost := depthCost_mono le
    have jump : d = 1 → d' ≠ 1 → depthCost d + 37 ≤ depthCost d' := fun _ _ => by unfold depthCost; split_ifs <;> omega
    have without := ih ones (by omega)
    have within := ih (ones + 1) (by omega)
    simp only [Nat.add_right_comm ones 1] at within
    simp only [List.count_cons, beq_iff_eq, List.map_cons, List.sum_cons]
    split_ifs <;> simp only [Nat.add_zero, ← Nat.add_assoc] <;> omega

/-- An admissible tuple remains admissible if entries are lowered. -/
theorem admissible_of_le {c c' : List ℕ} {c₄ c₄' c₅ c₅' : ℕ} (h : Admissible c' c₄' c₅') (le : List.Forall₂ (· ≤ ·) c c')
    (le₄ : c₄ ≤ c₄') (le₅ : c₅ ≤ c₅') (short : c.length ≤ 3) : Admissible c c₄ c₅ := by
  obtain ⟨depths, deepest, sum⟩ : List.Forall₂ (· ≤ ·) (c.map (max · 1)) (c'.map (max · 1)) ∧
      (c.map (max · 1)).foldr max 0 ≤ (c'.map (max · 1)).foldr max 0 ∧ (c.filter (2 ≤ ·)).sum ≤ (c'.filter (2 ≤ ·)).sum := by
    clear h short
    induction le with
    | nil => simp
    | cons le _ ih =>
      refine ⟨.cons (max_le_max le le_rfl) ih.1, max_le_max (max_le_max le le_rfl) ih.2.1, ?_⟩
      have := ih.2.2
      simp only [List.filter_cons, decide_eq_true_eq, apply_ite List.sum, List.sum_cons]
      split_ifs <;> omega
  simp only [Admissible] at h ⊢
  generalize (c.map (max · 1)).foldr max 0 = d at deepest ⊢
  generalize (c'.map (max · 1)).foldr max 0 = d' at deepest h
  have lift {x x' : ℕ} (le : x ≤ x') : (if x = 0 then d else max d (x + 20)) ≤ if x' = 0 then d' else max d' (x' + 20) := by
    clear h; split_ifs <;> omega
  have classes := Nat.add_le_add (Nat.add_le_add le₄ le₅) sum
  have costs := penalty_add_cost_mono (List.rel_append depths (.cons (lift le₄) (.cons (lift le₅) .nil))) 0 (by simpa using short)
  rw [Nat.zero_add, Nat.zero_add] at costs
  have combine {s s' p p' w w' t t' : ℕ} : s ≤ s' → w ≤ w' → p + t ≤ p' + t' → s + p + w + t ≤ s' + p' + w' + t' := by
    clear h costs; omega
  rw [le.length_eq]
  exact h.imp classes.trans (combine classes (depthCost_mono (lift (max_le_max le₄ le₅))) costs).trans

/-! ## Listing the choices -/

/-- The `r`-tuples of classes that pass a monotone test. -/
def passing : (r : ℕ) → (test : List ℕ → Bool) → List (List ℕ)
  | 0, _ => [[]]
  | r + 1, test => ((List.range 32).takeWhile fun c => test (c :: List.replicate r 0)).flatMap fun c =>
    (passing r fun cs => test (c :: cs)).map (c :: ·)

theorem mem_passing {cs : List ℕ} {test : List ℕ → Bool} (finite : ∀ c ∈ cs, c < 32)
    (h : ∀ lower, List.Forall₂ (· ≤ ·) lower cs → test lower = true) : cs ∈ passing cs.length test := by
  induction cs generalizing test with
  | nil => exact .head _
  | cons c cs ih =>
    rw [List.forall_mem_cons] at finite
    exact List.mem_flatMap.2 ⟨c, mem_takeWhile_range finite.1 fun a le => h _ (.cons le (List.forall₂_iff_get.2 (by simp))),
      List.mem_map.2 ⟨cs, ih finite.2 fun lower le => h _ (.cons le_rfl le), rfl⟩⟩

/-- The admissible tuples, with c₄ and c₅ in front. -/
def admissibleTuples (extra : ℕ) : List (List ℕ) :=
  passing (extra + 2) fun cs => decide (Accepted (cs.drop 2) (entry cs 0) (entry cs 1))

theorem mem_admissibleTuples {c : List ℕ} {c₄ c₅ : ℕ} (h : Accepted c c₄ c₅) (short : c.length ≤ 3) :
    c₄ :: c₅ :: c ∈ admissibleTuples c.length := by
  refine mem_passing h.1 fun lower le => ?_
  have finite {l l' : List ℕ} (le : List.Forall₂ (· ≤ ·) l l') : (∀ x ∈ l', x < 32) → ∀ x ∈ l, x < 32 := by
    induction le with
    | nil => exact id
    | cons le _ ih => simp only [List.forall_mem_cons]; exact And.imp le.trans_lt ih
  have small := finite le h.1
  obtain _ | ⟨le₄, _ | ⟨le₅, le⟩⟩ := le
  exact decide_eq_true ⟨small, admissible_of_le h.2 le le₄ le₅ (le.length_eq.trans_le short)⟩

/-- The ranks of class `c`. -/
def ranksOf (c : ℕ) : List ℕ := if c = 0 then [1] else List.range' (classEnd (c - 1) + 1) (classEnd c - classEnd (c - 1))

def classSize (c : ℕ) : ℕ := if c = 0 then 1 else classEnd c - classEnd (c - 1)

theorem length_ranksOf (c : ℕ) : (ranksOf c).length = classSize c := by unfold ranksOf classSize; split_ifs <;> simp

theorem classOf_finite {t : ℕ} (h : t ≤ 2 ^ 16) : classOf t < 32 := (classOf_mono h).trans_lt (by decide +kernel)

theorem mem_ranksOf {t : ℕ} (lower : 1 ≤ t) (upper : t ≤ 2 ^ 16) : t ∈ ranksOf (classOf t) := by
  have ends : ∀ c < 32, classOf (classEnd c) = c ∧ classOf (classEnd c + 1) = c + 1 := by decide +kernel
  have finite := classOf_finite upper
  have below : t < classEnd (classOf t) + 1 := classOf_mono.reflect_lt (by rw [(ends _ finite).2]; omega)
  rw [ranksOf]
  split_ifs with first
  · rw [first, classEnd] at below
    exact List.mem_singleton.2 (by omega)
  · have above : classEnd (classOf t - 1) < t := classOf_mono.reflect_lt (by rw [(ends _ (by omega)).1]; omega)
    exact List.mem_range'_1.2 (by omega)

/-- All ways to pick one of the options for each entry. -/
@[irreducible] def picks (options : ℕ → List ℕ) (cs : List ℕ) : List (List ℕ) := (cs.map options).sections

theorem length_picks (options : ℕ → List ℕ) (cs : List ℕ) :
    (picks options cs).length = (cs.map fun c => (options c).length).prod := by
  unfold picks
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ih, mul_comm]

theorem mem_picks {options : ℕ → List ℕ} (f : ℕ → ℕ) {ts : List ℕ} (h : ∀ t ∈ ts, t ∈ options (f t)) :
    ts ∈ picks options (ts.map f) := by
  simpa [picks, List.mem_sections] using h

/-- Five distinct places. The first three increase, and so do the last two. -/
def placeLists : List (List ℕ) :=
  (picks (fun _ => [1, 2, 3, 4, 5, 6]) [0, 0, 0, 0, 0]).filter fun p =>
    entry p 0 < entry p 1 ∧ entry p 1 < entry p 2 ∧ entry p 3 < entry p 4 ∧ p.Nodup

/-- The number of blocks that are not leading, less three; the five places; and the ranks t₄, t₅, t_(a+1), …, t₃. -/
abbrev Choice : Type := ℕ × List ℕ × List ℕ

/-- The admissible ranks. The first block after the leading ones may not have rank 1 if it would then be leading too. -/
def rankLists (extra : ℕ) (mayHaveRankOne : Bool) : List (List ℕ) :=
  ((admissibleTuples extra).filter fun cs => mayHaveRankOne || entry cs 2 != 0).flatMap (picks ranksOf)

/-- All the choices: a number of leading blocks, five places that begin with them, and admissible ranks. -/
@[irreducible] def choices : List Choice :=
  [0, 1, 2, 3].flatMap fun extra =>
    (placeLists.filter fun p => ∀ i < 3 - extra, entry p i = i + 1).flatMap fun p =>
      (if extra ≠ 0 ∧ entry p (3 - extra) = 4 - extra then rankLists extra false else rankLists extra true).map
        fun ranks => (extra, p, ranks)

end ConstantNoise.Failure
