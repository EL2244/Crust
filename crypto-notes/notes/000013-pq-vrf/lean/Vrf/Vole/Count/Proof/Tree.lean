import Vrf.Vole.Count.Statement.Tree
import Vrf.Vole.Proof.Val
/-! # The count of openings, level by level

A tree whose leaves must meet ok is a tree of one turn less, whose leaves are the twigs. The count is weighted by the hidden leaf. -/
noncomputable section
namespace Vrf.Vole.Count
open Classical Common Finset
variable {H C : Type} (T : Nodes H) {n : ℕ}

theorem sum_F2 {M : Type} [AddCommMonoid M] (f : F2 → M) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f
theorem forall_F2 {P : F2 → Prop} : (∀ b, P b) ↔ P 0 ∧ P 1 := Fin.forall_fin_two
theorem F2_ne : ∀ a b : F2, a ≠ b ↔ a = b + 1 := by decide
theorem kid_add (p : Idx n) (s : Bits H) : kid T p s 0 + kid T p s 1 = s := by
  funext k; simp only [kid, zero_smul, add_zero, one_smul, Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
theorem regrown_zero (hid : Idx 0) (sib) (j) : regrown T hid sib j = if j = hid then 0 else sib 0 := rfl
theorem regrown_succ (hid : Idx (n + 1)) (sib) (j) : regrown T hid sib j = if j = hid then 0 else
    if Fin.init j = Fin.init hid then sib (Fin.last _) else
      kid T (Fin.init j) (regrown T (Fin.init hid) (Fin.init sib) (Fin.init j)) (j (Fin.last _)) := by
  simp only [regrown, regrowTree, split, val_bind, val_pure, val_all, val_ite, kid, Option.some.injEq]
  split_ifs <;> rfl
/-- The verifier's leaves, on tables. -/
theorem val_regrowTree {Z : Type} {V : Z → Type} (g) (T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H)) (hid : Idx n) (sib) :
    val g (regrowTree T n hid sib) = regrown (fun n p s => val g (T n p s)) hid sib := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext j
    rw [regrown_succ, ← ih]
    simp only [regrowTree, split, val_bind, val_pure, val_all, val_ite, kid, Option.some.injEq]
    split_ifs <;> rfl

def Valid (ok : Idx n → Bits H → Prop) (hid : Idx n) (sib : Fin (n + 1) → Bits H) : Prop :=
  ∀ j, j ≠ hid → ok j (regrown T hid sib j)
/-- Both children meet ok. -/
def both (ok : Idx (n + 1) → Bits H → Prop) (p : Idx n) (s : Bits H) : Prop := ∀ b, ok (Fin.snoc p b) (kid T p s b)
theorem snoc_eq {p p' : Idx n} {b b' : F2} : (Fin.snoc p b : Idx (n + 1)) = Fin.snoc p' b' ↔ p = p' ∧ b = b' :=
  ⟨fun h => ⟨by simpa using congrArg Fin.init h, by simpa using congrFun h (Fin.last _)⟩, fun h => by rw [h.1, h.2]⟩
theorem valid_succ (ok : Idx (n + 1) → Bits H → Prop) (p : Idx n) (b) (sib : Fin (n + 1) → Bits H) (s) :
    Valid T ok (Fin.snoc p b) (Fin.snoc sib s) ↔ Valid T (both T ok) p sib ∧ ok (Fin.snoc p (b + 1)) s := by
  constructor
  · refine fun h => ⟨fun p' hp b' => ?_, ?_⟩
    · have := h (Fin.snoc p' b') (by simp [hp])
      simpa [regrown_succ, snoc_eq, hp] using this
    · have := h (Fin.snoc p (b + 1)) (by simp)
      simpa [regrown_succ, snoc_eq] using this
  · rintro ⟨h, h'⟩ j hj
    obtain ⟨p', b', rfl⟩ : ∃ p' b', j = Fin.snoc p' b' := ⟨_, _, (Fin.snoc_init_self j).symm⟩
    by_cases e : p' = p
    · subst e
      obtain rfl : b' = b + 1 := (F2_ne _ _).1 fun e => hj (by rw [e])
      simpa [regrown_succ, snoc_eq] using h'
    · simpa [regrown_succ, snoc_eq, e] using h p' e b'

variable [Fintype H]
/-- The openings, each with the weight of its hidden leaf. -/
def count (ok : Idx n → Bits H → Prop) (a : Idx n → ℝ) : ℝ := ∑ j, ∑ sib, if Valid T ok j sib then a j else 0
/-- The seeds that meet a test. -/
def fits (ok : Bits H → Prop) : ℝ := ∑ s, if ok s then 1 else 0
theorem sum_snoc {A : Type} [Fintype A] {k : ℕ} (f : (Fin (k + 1) → A) → ℝ) :
    ∑ x, f x = ∑ y : Fin k → A, ∑ b, f (Fin.snoc y b) := by
  rw [← (Fin.snocEquiv fun _ => A).sum_comp, Fintype.sum_prod_type, sum_comm]; rfl
theorem count_succ (ok : Idx (n + 1) → Bits H → Prop) (a) : count T ok a =
    count T (both T ok) fun p => ∑ b, a (Fin.snoc p b) * fits (ok (Fin.snoc p (b + 1))) := by
  unfold count fits
  rw [sum_snoc]
  refine sum_congr rfl fun p _ => ?_
  simp only [sum_snoc (k := n + 1), valid_succ]
  rw [sum_comm]
  refine sum_congr rfl fun sib _ => ?_
  split_ifs with h
  · simp only [h, true_and, mul_sum, mul_ite, mul_one, mul_zero]
  · simp [h]
theorem count_zero (ok : Idx 0 → Bits H → Prop) (a) :
    count T ok a = ∑ b : F2, a (fun _ => b) * fits (ok fun _ => b + 1) := by
  unfold count fits
  rw [← (Equiv.funUnique (Fin 1) F2).symm.sum_comp]
  refine sum_congr rfl fun b _ => ?_
  rw [← (Equiv.funUnique (Fin 1) (Bits H)).symm.sum_comp, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have : Valid T ok (fun _ => b) (fun _ => s) ↔ ok (fun _ => b + 1) s := by
    have ne : ∀ j : Idx 0, j ≠ (fun _ => b) ↔ j = fun _ => b + 1 := fun j => by
      simp [funext_iff, Fin.forall_fin_one, F2_ne]
    refine ⟨fun h => ?_, fun h j hj => ?_⟩
    · have k := (ne _).2 rfl
      simpa [regrown_zero, k] using h _ k
    · rw [regrown_zero, if_neg hj, (ne j).1 hj]; exact h
  exact (if_congr this rfl rfl).trans (by split_ifs <;> simp; rfl)
theorem fits_nonneg (ok : Bits H → Prop) : 0 ≤ fits ok := sum_nonneg fun _ _ => by split_ifs <;> simp
theorem fits_none {ok : Bits H → Prop} (h : ¬ ∃ s, ok s) : fits ok = 0 := by simp [fits, not_exists.1 h]
theorem fits_one {ok : Bits H → Prop} (u : ∀ s s', ok s → ok s' → s = s') {s} (h : ok s) : fits ok = 1 := by
  rw [fits, sum_eq_single s (fun s' _ e => if_neg fun k => e (u _ _ k h)) (by simp), if_pos h]

/-- Two children with at most one seed each. -/
theorem pair {ok : F2 → Bits H → Prop} {a : F2 → ℝ} {w : F2 → Bits H → ℕ} {L x : ℝ} (hL : 0 ≤ L) (hx : 0 ≤ x)
    (u : ∀ b s s', ok b s → ok b s' → s = s') (h : ∀ b s, ok b s → a b ≤ L + w b s) (h' : ∀ b, a b ≤ L + 2 * x)
    (l : ∀ b s, (w b s : ℝ) < x) : ∑ b, a b * fits (ok (b + 1)) ≤ 2 * L + 2 * x := by
  rw [sum_F2, zero_add, show (1 + 1 : F2) = 0 from rfl]
  by_cases h0 : ∃ s, ok 0 s <;> by_cases h1 : ∃ s, ok 1 s
  · obtain ⟨s, h0⟩ := h0; obtain ⟨s', h1⟩ := h1
    rw [fits_one (u 0) h0, fits_one (u 1) h1]; linarith [h 0 s h0, h 1 s' h1, l 0 s, l 1 s']
  · rw [fits_one (u 0) h0.choose_spec, fits_none h1]; linarith [h' 1]
  · rw [fits_one (u 1) h1.choose_spec, fits_none h0]; linarith [h' 0]
  · rw [fits_none h0, fits_none h1]; linarith
omit [Fintype H] in
theorem Light.top {x : ℝ} {w : Idx n → Bits H → ℕ} (l : Light T x n w) : ∀ p s, (w p s : ℝ) < x := by
  cases n
  exacts [l, l.1]
/-- Above the leaves, where at most one seed fits each node. -/
theorem count_le {ok : Idx n → Bits H → Prop} {a : Idx n → ℝ} {w : Idx n → Bits H → ℕ} {L x : ℝ} (hL : 0 ≤ L)
    (u : ∀ p s s', ok p s → ok p s' → s = s') (h : ∀ p s, ok p s → a p ≤ L + w p s) (h' : ∀ p, a p ≤ L + 2 * x)
    (l : Light T x n w) : count T ok a ≤ 2 ^ (n + 1) * L + 2 * x := by
  have hx : 0 ≤ x := (Nat.cast_nonneg _).trans (l.top T 0 0).le
  induction n generalizing L with
  | zero =>
    rw [count_zero, pow_one]
    exact pair (ok := fun b => ok fun _ => b) (w := fun b => w fun _ => b) hL hx (fun _ => u _) (fun _ => h _)
      (fun _ => h' _) fun _ => l _
  | succ n ih =>
    rw [count_succ, pow_succ, mul_assoc]
    refine ih (by positivity) (fun p s s' k k' => ?_) (fun p s k => ?_) (fun p => ?_) l.2
    · rw [← kid_add T p s, ← kid_add T p s', u _ _ _ (k 0) (k' 0), u _ _ _ (k 1) (k' 1)]
    · simp only [fits_one (u _) (k _), mul_one, sum_F2, Nat.cast_add]
      linarith [h _ _ (k 0), h _ _ (k 1)]
    · exact pair (ok := fun b => ok (Fin.snoc p b)) (w := fun b => w (Fin.snoc p b)) hL hx (fun _ => u _) (fun _ => h _)
        (fun _ => h' _) fun _ => l.1 _
theorem fits_mult (h : Bits H → C) (s) : fits (fun s' => h s' = h s) = 1 + (mult h s - 1 : ℕ) := by
  have : Nonempty {s' // h s' = h s} := ⟨⟨s, rfl⟩⟩
  have p : 1 ≤ mult h s := Nat.card_pos
  rw [Nat.cast_sub p, fits, sum_boole, mult, Nat.card_eq_fintype_card, Fintype.card_subtype]; simp
theorem fits_le {h : Bits H → C} {x : ℝ} (l : ∀ s, ((mult h s - 1 : ℕ) : ℝ) < x) (c) : fits (fun s => h s = c) ≤ 1 + x := by
  by_cases e : ∃ s, h s = c
  · obtain ⟨s, rfl⟩ := e
    rw [fits_mult]; linarith [l s]
  · rw [fits_none e]; linarith [l 0, Nat.cast_nonneg (α := ℝ) (mult h 0 - 1)]
theorem ncard_openings (com : Idx n → Bits H → C) (c) :
    ((openings T com c).ncard : ℝ) = count T (fun j s => com j s = c j) fun _ => 1 := by
  rw [count, ← Fintype.sum_prod_type', sum_boole, Set.ncard_eq_toFinset_card']
  congr 2; ext o; simp only [Set.mem_toFinset, mem_filter, mem_univ, true_and]; rfl
theorem openings_le : Openings := by
  intro H C _ T n com c x l amb
  rw [Heavy, not_not] at l
  have top := l.top T
  rw [ncard_openings]
  cases n with
  | zero =>
    simp only [count_zero, one_mul, sum_F2, Nat.zero_add, pow_one]
    linarith [fits_le (top fun _ => 0 + 1) (c fun _ => 0 + 1), fits_le (top fun _ => 1 + 1) (c fun _ => 1 + 1)]
  | succ n =>
    rw [count_succ, pow_succ]
    refine count_le T zero_le_two (fun p s s' k k' => ?_) (fun p s k => ?_) (fun p => ?_) l.2
    · exact by_contra fun e => amb ⟨n, rfl, p, s, s', e, k, k'⟩
    · simp only [one_mul, sum_F2, zero_add, show (1 + 1 : F2) = 0 from rfl, ← k 0, ← k 1, fits_mult, Nat.cast_add]
      linarith
    · simp only [one_mul, sum_F2]
      have k (j) := fits_le (top j) (c j)
      linarith [k (Fin.snoc p (0 + 1)), k (Fin.snoc p (1 + 1))]
end Vrf.Vole.Count
