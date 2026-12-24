import Mathlib
import Shared.Complexity.Boolean.DecisionTree

/-!
# The induction behind the switching lemma

Håstad proves the switching lemma by induction on the number of terms, under a condition that is preserved when more
variables are fixed. Here the condition is absorbed into a weight on restrictions: all that is used of the weight is
that freeing a variable multiplies it by at most `q`. The first term is then read one literal at a time.
-/

noncomputable section

namespace Complexity.Switching

open Function Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Restriction ι → ℝ} {E F G N : Restriction ι → Prop} {q r α : ℝ}

/-- A weight under which a free variable is at most `q` times as likely as either value. -/
structure RarelyFree (q : ℝ) (W : Restriction ι → ℝ) : Prop where
  nonneg : ∀ ρ, 0 ≤ W ρ
  free : ∀ ρ i b, ρ i = none → W ρ ≤ q * W (update ρ i (some b))

open Classical in
/-- The weight, kept on an event only. -/
def keep (W : Restriction ι → ℝ) (E : Restriction ι → Prop) (ρ : Restriction ι) : ℝ := if E ρ then W ρ else 0

/-- The weight of an event. -/
def weight (W : Restriction ι → ℝ) (E : Restriction ι → Prop) : ℝ := ∑ ρ, keep W E ρ

theorem weight_keep : weight (keep W E) F = weight W fun ρ => E ρ ∧ F ρ :=
  sum_congr rfl fun ρ _ => by by_cases E ρ <;> by_cases F ρ <;> simp [keep, *]

theorem weight_le_add (h0 : ∀ ρ, 0 ≤ W ρ) (h : ∀ ρ, E ρ → F ρ ∨ G ρ) : weight W E ≤ weight W F + weight W G := by
  rw [weight, weight, weight, ← sum_add_distrib]
  refine sum_le_sum fun ρ _ => ?_
  have := h0 ρ
  have := h ρ
  unfold keep
  split_ifs <;> first | linarith | tauto

theorem weight_mono (h0 : ∀ ρ, 0 ≤ W ρ) (h : ∀ ρ, E ρ → F ρ) : weight W E ≤ weight W F :=
  (weight_le_add (G := fun _ => False) h0 fun ρ e => .inl (h ρ e)).trans (by simp [weight, keep])

theorem weight_eq_zero (h : ∀ ρ, ¬E ρ) : weight W E = 0 := sum_eq_zero fun ρ _ => ite_eq_right (h ρ)

theorem weight_nonneg (h0 : ∀ ρ, 0 ≤ W ρ) : 0 ≤ weight W E :=
  (weight_eq_zero (W := W) (E := fun _ => False) fun _ => id).ge.trans (weight_mono h0 nofun)

omit [Fintype ι] in
theorem RarelyFree.keep (h : RarelyFree q W) (hq : 0 ≤ q) (closed : ∀ ρ i b, ρ i = none → E ρ → E (update ρ i (some b))) :
    RarelyFree q (keep W E) := by
  have nonneg (ρ) : 0 ≤ Switching.keep W E ρ := by unfold Switching.keep; split_ifs; exacts [h.nonneg ρ, le_rfl]
  refine ⟨nonneg, fun ρ i b free => ?_⟩
  by_cases e : E ρ
  · simpa only [Switching.keep, ite_eq_left e, ite_eq_left (closed ρ i b free e)] using h.free ρ i b free
  · exact (ite_eq_right e).trans_le (mul_nonneg hq (nonneg _))

/-- The weight of the restrictions that leave `i` free, after `i` has been read and found to be `c`. -/
def answer (W : Restriction ι → ℝ) (i : ι) (c : Bool) (ρ : Restriction ι) : ℝ := if ρ i = some c then W (update ρ i none) else 0

omit [Fintype ι] in
theorem RarelyFree.answer (h : RarelyFree q W) (hq : 0 ≤ q) (i : ι) (c : Bool) : RarelyFree q (answer W i c) := by
  have nonneg (ρ) : 0 ≤ Switching.answer W i c ρ := by unfold Switching.answer; split_ifs; exacts [h.nonneg _, le_rfl]
  refine ⟨nonneg, fun ρ j b free => ?_⟩
  by_cases e : ρ i = some c
  · have ne : j ≠ i := by rintro rfl; simp [free] at e
    rw [Switching.answer, Switching.answer, ite_eq_left e, ite_eq_left ((update_of_ne ne.symm _ _).trans e), update_comm ne]
    exact h.free _ j b ((update_of_ne ne _ _).trans free)
  · exact (ite_eq_right e).trans_le (mul_nonneg hq (nonneg _))

theorem weight_answer (i : ι) (c : Bool) :
    weight (answer W i c) E = weight W fun ρ => ρ i = none ∧ E (update ρ i (some c)) := by
  have inv : Involutive fun ρ : Restriction ι => update ρ i (Equiv.swap none (some c) (ρ i)) := fun ρ => by simp
  refine (Fintype.sum_bijective _ inv.bijective _ _ fun ρ => ?_).symm
  by_cases free : ρ i = none
  · have : update ρ i none = ρ := free ▸ update_eq_self i ρ
    rw [show update ρ i (Equiv.swap none (some c) (ρ i)) = update ρ i (some c) by simp [free]]
    by_cases e : E (update ρ i (some c)) <;> simp [keep, answer, free, this, e]
  · have : Equiv.swap none (some c) (ρ i) ≠ some c := fun e => free (by simpa using congrArg (Equiv.swap none (some c)) e)
    simp [keep, answer, free, this]

/-- Given `N`, the restriction of `f` needs depth more than `t` with probability at most `K α ^ (t + 1)`. -/
def Tail (r α : ℝ) (N : Restriction ι → Prop) (f : (ι → Bool) → Bool) (K : ℝ) : Prop :=
  ∀ W, RarelyFree (r * α) W → ∀ t,
    (weight W fun ρ => N ρ ∧ ¬HasDecisionTree (fun x => f (ρ.fill x)) t) ≤ α ^ (t + 1) * K * weight W N

/-- One literal that is known not to be false: either it is true, or its variable is free and is read. -/
theorem Tail.literal (hr : 0 ≤ r) (hα : 0 ≤ α) {i : ι} (b : Bool) {f g g' : (ι → Bool) → Bool} {K K' : ℝ}
    (indep : ∀ ρ v, N (update ρ i v) ↔ N ρ) (hg : Tail r α N g K) (hg' : Tail r α N g' K') (hK : 0 ≤ K)
    (one : 1 ≤ K + K') (yes : ∀ x, x i = b → f x = g x) (no : ∀ x, x i = (!b) → f x = g' x) :
    Tail r α (fun ρ => ρ i ≠ some (!b) ∧ N ρ) f (K + r * (K + K')) := by
  intro W hW t
  have hq := mul_nonneg hr hα
  have fixed := hg _ (hW.keep (E := fun ρ => ρ i = some b) hq fun ρ j _ free e => by
    rwa [update_of_ne (by rintro rfl; simp [free] at e)]) t
  rw [weight_keep, weight_keep] at fixed
  have total (c) : weight (answer W i c) N = weight W fun ρ => ρ i = none ∧ N ρ := by simp only [weight_answer, indep]
  have rare : (weight W fun ρ => ρ i = none ∧ N ρ) ≤ r * α * weight W fun ρ => ρ i = some b ∧ N ρ := by
    rw [← total b, weight, weight, mul_sum]
    refine sum_le_sum fun ρ _ => ?_
    by_cases n : N ρ <;> by_cases e : ρ i = some b <;> simp [keep, answer, n, e]
    simpa [← e] using hW.free (update ρ i none) i b (by simp)
  have free : (weight W fun ρ => ρ i = none ∧ N ρ ∧ ¬HasDecisionTree (fun x => f (ρ.fill x)) t) ≤
      α ^ t * (K + K') * weight W fun ρ => ρ i = none ∧ N ρ := by
    cases t with
    | zero =>
      rw [pow_zero, one_mul]
      exact (weight_mono hW.nonneg fun _ h => ⟨h.1, h.2.1⟩).trans (le_mul_of_one_le_left (weight_nonneg hW.nonneg) one)
    | succ t =>
      have h := hg _ (hW.answer hq i b) t
      have h' := hg' _ (hW.answer hq i (!b)) t
      rw [total, weight_answer] at h h'
      refine (weight_le_add hW.nonneg fun ρ ⟨free, n, deep⟩ => ?_).trans ((add_le_add h h').trans (le_of_eq (by ring)))
      simp only [indep, free, n, true_and, ← not_and_or]
      refine fun ⟨T, T'⟩ => deep ((HasDecisionTree.query i (f := fun c x => f (Restriction.fill (update ρ i (some c)) x))
        fun c => ?_).congr fun x => by rw [Restriction.fill_update free])
      rcases (by cases b <;> cases c <;> simp : c = b ∨ c = !b) with rfl | rfl
      exacts [T.congr fun x => yes _ (Restriction.fill_of_some (by simp) x), T'.congr fun x => no _ (Restriction.fill_of_some (by simp) x)]
  have hKK : 0 ≤ K + K' := by linarith
  calc _ ≤ _ := weight_le_add hW.nonneg fun ρ ⟨⟨ne, n⟩, deep⟩ => by
          rcases (by revert ne; rcases ρ i with _ | _ | _ <;> cases b <;> simp : ρ i = some b ∨ ρ i = none) with e | e
          exacts [.inl ⟨e, n, fun T => deep (T.congr fun x => yes _ (Restriction.fill_of_some e x))⟩, .inr ⟨e, n, deep⟩]
    _ ≤ _ := add_le_add fixed (free.trans (mul_le_mul_of_nonneg_left rare (by positivity)))
    _ = α ^ (t + 1) * (K + r * (K + K')) * weight W fun ρ => ρ i = some b ∧ N ρ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_mono hW.nonneg fun ρ h => ⟨by simp [h.1], h.2⟩) (by positivity)

/-- A term in distinct variables that is known not to be false, in front of a function `g`. -/
theorem Tail.term (hr : 0 ≤ r) (hα : 0 ≤ α) {g : (ι → Bool) → Bool} (hg : Tail r α (fun _ => True) g 1)
    (T : List (ι × Bool)) (distinct : (T.map Prod.fst).Nodup) :
    Tail r α (fun ρ => ∀ l ∈ T, ρ l.1 ≠ some (!l.2)) g ((1 + 2 * r) ^ T.length) ∧
    Tail r α (fun ρ => ∀ l ∈ T, ρ l.1 ≠ some (!l.2)) (fun x => (T.all fun l => x l.1 == l.2) || g x)
      ((1 + 2 * r) ^ T.length - (1 + r) ^ T.length) := by
  induction T with
  | nil =>
    refine ⟨by simpa using hg, fun W _ t => ?_⟩
    rw [weight_eq_zero fun ρ h => h.2 (.const true)]
    simp
  | cons l T ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨A, B⟩ := ih distinct.2
    have indep (ρ : Restriction ι) (v) : (∀ l' ∈ T, update ρ l.1 v l'.1 ≠ some (!l'.2)) ↔ ∀ l' ∈ T, ρ l'.1 ≠ some (!l'.2) :=
      forall₂_congr fun l' mem => by rw [update_of_ne fun e => distinct.1 (List.mem_map.2 ⟨l', mem, e⟩)]
    have one : 1 ≤ (1 + 2 * r) ^ T.length := one_le_pow₀ (by linarith)
    have le : (1 + r) ^ T.length ≤ (1 + 2 * r) ^ T.length := pow_le_pow_left₀ (by linarith) (by linarith) _
    simp only [List.forall_mem_cons, List.length_cons]
    constructor
    · convert Tail.literal hr hα l.2 indep A A (by linarith) (by linarith) (fun _ _ => rfl) fun _ _ => rfl using 1
      ring
    · convert Tail.literal (f := fun x => ((l :: T).all fun l => x l.1 == l.2) || g x) hr hα l.2 indep B A (by linarith)
        (by linarith) (fun x e => by simp [e]) fun x e => by simp [e] using 1
      ring

omit [Fintype ι] [DecidableEq ι] in
/-- A term is contradictory, or is equivalent to one in distinct variables. -/
theorem exists_distinct (T : List (ι × Bool)) : (∀ x : ι → Bool, (T.all fun l => x l.1 == l.2) = false) ∨
    ∃ T' : List (ι × Bool), (T'.map Prod.fst).Nodup ∧ T'.length ≤ T.length ∧
      ∀ x : ι → Bool, (T.all fun l => x l.1 == l.2) = T'.all fun l => x l.1 == l.2 := by
  classical
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨x, hx⟩ := not_forall.1 h
  rw [Bool.not_eq_false, List.all_eq_true] at hx
  refine ⟨T.dedup, (List.nodup_dedup T).map_on fun l hl l' hl' e => Prod.ext e ?_, (List.dedup_sublist T).length_le, fun y => ?_⟩
  · rw [← eq_of_beq (hx l (List.mem_dedup.1 hl)), ← eq_of_beq (hx l' (List.mem_dedup.1 hl')), e]
  · exact Bool.eq_iff_iff.2 (by simp only [List.all_eq_true, List.mem_dedup])

/-- The switching lemma for weights. The number `8 / 5` is just below the golden ratio. -/
theorem tail_dnf (hr : 0 ≤ r) (hα : 0 ≤ α) {w : ℕ} (small : (1 + r) ^ w ≤ 8 / 5) (F : DNF ι) (width : F.WidthAtMost w) :
    Tail r α (fun _ => True) F.eval 1 := by
  induction F with
  | nil =>
    intro W hW t
    rw [weight_eq_zero fun ρ h => h.2 (.const false)]
    exact mul_nonneg (by positivity) (weight_nonneg hW.nonneg)
  | cons T F ih =>
    obtain ⟨short, width⟩ := List.forall_mem_cons.1 width
    replace ih := ih width
    change Tail r α _ (fun x => (T.all fun l => x l.1 == l.2) || DNF.eval F x) 1
    rcases exists_distinct T with eq | ⟨T', distinct, length, eq⟩ <;> simp only [eq]
    · exact ih
    intro W hW t
    let N (ρ : Restriction ι) : Prop := ∀ l ∈ T', ρ l.1 ≠ some (!l.2)
    have golden : (1 + 2 * r) ^ T'.length - (1 + r) ^ T'.length ≤ 1 := by
      have upper := (pow_le_pow_right₀ (by linarith) (length.trans short)).trans small
      have lower : 1 ≤ (1 + r) ^ T'.length := one_le_pow₀ (by linarith)
      have : (1 + 2 * r) ^ T'.length ≤ ((1 + r) * (1 + r)) ^ T'.length := pow_le_pow_left₀ (by linarith) (by nlinarith) _
      rw [mul_pow] at this
      nlinarith
    have alive := ((ih.term hr hα T' distinct).2 W hW t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left golden (by positivity)) (weight_nonneg hW.nonneg))
    have dead := ih _ (hW.keep (E := fun ρ => ¬N ρ) (mul_nonneg hr hα) fun ρ i b free => mt fun h l mem e =>
      h l mem (by rwa [update_of_ne (by rintro rfl; simp [free] at e)])) t
    rw [weight_keep, weight_keep] at dead
    refine (weight_le_add hW.nonneg fun ρ h => ?_).trans ((add_le_add alive dead).trans (le_of_eq ?_))
    · have deep := h.2
      refine (em (N ρ)).imp (⟨·, deep⟩) fun n => ⟨n, trivial, fun h => deep (h.congr fun x => ?_)⟩
      have : (T'.all fun l => ρ.fill x l.1 == l.2) = false := Bool.eq_false_iff.2 fun h => n fun l mem e => by
        simpa [Restriction.fill_of_some e] using List.all_eq_true.1 h l mem
      simp only [this, Bool.false_or]
    · rw [← mul_add, weight, weight, ← sum_add_distrib]
      refine congrArg _ (sum_congr rfl fun ρ _ => ?_)
      change keep W N ρ + _ = _
      by_cases n : N ρ <;> simp [keep, n]

end Complexity.Switching
