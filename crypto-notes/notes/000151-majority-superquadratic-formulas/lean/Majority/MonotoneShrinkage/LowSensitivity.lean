import Majority.Background.MonotoneSize

/-!
# From sensitivity to size, and back

A monotone function of sensitivity at most 2 has a formula of bounded size (Lemma 7.7). In the other direction, a
function of bounded size has each of its sensitivities at a constant fraction of the points.
-/

namespace Majority.Pieces
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : BoolFn ι}

/-- The sensitivity is at most 2 everywhere. -/
def Insensitive (f : BoolFn ι) : Prop := ∀ x, sensitivity f x ≤ 2

/-- Minterms and maxterms have at most two elements, because all of their elements are sensitive at once. -/
private theorem Insensitive.certificate (h : Insensitive f) (hf : Monotone f) {x : ι → Bool} {b : Bool} (hx : f x = b) :
    ∃ T : Finset ι, #T ≤ 2 ∧ (∀ i ∈ T, x i = b) ∧ ∀ y, (∀ i ∈ T, y i = b) → f y = b := by
  let point (T : Finset ι) (i : ι) : Bool := if i ∈ T then b else !b
  obtain ⟨T, hT, least⟩ := exists_min_image {T : Finset ι | (∀ i ∈ T, x i = b) ∧ f (point T) = b} card
    ⟨({i | x i = b} : Finset ι), mem_filter.2 ⟨mem_univ _, by simp,
      (congrArg f (funext fun i => by cases b <;> simp [point])).trans hx⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hT least
  refine ⟨T, (h (point T)).trans' (card_le_card fun i hi => ?_), hT.1, fun y hy => ?_⟩
  · simp only [mem_filter, mem_univ, true_and]
    intro e
    have smaller : point (T.erase i) = flipAt i (point T) := funext fun j => by by_cases e : j = i <;> simp [point, e, hi]
    exact (card_erase_lt_of_mem hi).not_ge (least _ ⟨fun j hj => hT.1 j (mem_of_mem_erase hj), by rw [smaller, e, hT.2]⟩)
  · cases b
    · exact le_antisymm ((hf fun i => by by_cases e : i ∈ T <;> simp [point, e, hy]).trans_eq hT.2) (Bool.false_le _)
    · exact le_antisymm (Bool.le_true _) (hT.2.ge.trans (hf fun i => by by_cases e : i ∈ T <;> simp [point, e, hy]))

private theorem Lmon_pairs_le (P : Finset (ι × ι)) (h : ∀ x, f x = true ↔ ∃ e ∈ P, x e.1 = true ∧ x e.2 = true) :
    Monotone f ∧ Lmon f ≤ 2 * #P := by
  induction P using Finset.induction_on generalizing f with
  | empty =>
    obtain rfl : f = fun _ => false := funext (by simpa using h)
    exact ⟨monotone_const, by simp⟩
  | insert e P he ih =>
    obtain ⟨mono, size⟩ := ih (f := fun x => ∃ e ∈ P, x e.1 = true ∧ x e.2 = true) fun _ => decide_eq_true_iff
    obtain rfl : f = gate true (gate false (· e.1) (· e.2)) fun x => ∃ e ∈ P, x e.1 = true ∧ x e.2 = true :=
      funext fun x => Bool.eq_iff_iff.2 (by rw [h, exists_mem_insert]; simp [gate_true, gate_false])
    have var (i : ι) : Monotone fun x : ι → Bool => x i := Function.monotone_eval i
    have term := monotone_gate false (var e.1) (var e.2)
    refine ⟨monotone_gate _ term mono, (Lmon_gate_le _ term mono).trans ?_⟩
    have := (Lmon_gate_le false (var e.1) (var e.2)).trans (add_le_add (Lmon_variable _) (Lmon_variable _))
    rw [card_insert_of_notMem he]
    omega

/-- **Lemma 7.7.** Every minterm contains one of two variables, and each of these has at most two partners. -/
theorem Insensitive.Lmon_le (h : Insensitive f) (hf : Monotone f) : Lmon f ≤ 8 := by
  let accepts (S : Finset ι) : Prop := f (· ∈ S) = true
  have above {S x} (hS : accepts S) (hx : ∀ i ∈ S, x i = true) : f x = true :=
    Bool.le_iff_imp.1 (hf fun i => Bool.le_iff_imp.2 fun hi => hx i (of_decide_eq_true hi)) hS
  have maxterm {R} (hR : ¬accepts R) : ∃ T : Finset ι, #T ≤ 2 ∧ ∀ S, accepts S → ∃ c ∈ T, c ∈ S ∧ c ∉ R := by
    obtain ⟨T, card, outside, forces⟩ := h.certificate hf (Bool.eq_false_of_ne_true hR)
    refine ⟨T, card, fun S hS => by_contra fun none => Bool.ne_true_of_eq_false (forces _ fun c hc => ?_) hS⟩
    exact decide_eq_false fun cS => none ⟨c, hc, cS, of_decide_eq_false (outside c hc)⟩
  by_cases empty : accepts ∅
  · rw [show f = fun _ => true from funext fun _ => above empty (by simp)]; simp
  obtain ⟨T, cardT, meets⟩ := maxterm empty
  have partners (a : ι) : ∃ C : Finset ι, #C ≤ 2 ∧ ∀ S, accepts S → #S ≤ 2 → a ∈ S → ∃ c ∈ C, c ∈ S ∧ accepts {a, c} := by
    by_cases alone : accepts {a}
    · exact ⟨{a}, by simp, fun S _ _ ha => ⟨a, by simp, ha, by rwa [pair_eq_singleton]⟩⟩
    obtain ⟨C, card, meets⟩ := maxterm alone
    refine ⟨C, card, fun S hS small ha => (meets S hS).imp fun c ⟨hc, cS, ca⟩ => ⟨hc, cS, ?_⟩⟩
    rwa [eq_of_subset_of_card_le (s := {a, c}) (t := S) (by simp [insert_subset_iff, ha, cS])
      (by rwa [card_pair (Ne.symm (by simpa using ca))])]
  choose C cardC partner using partners
  let pairs := T.biUnion fun a => (C a).image (a, ·)
  have few : #pairs ≤ #T * 2 := card_biUnion_le_card_mul _ _ _ fun a _ => card_image_le.trans (cardC a)
  refine (Lmon_pairs_le {e ∈ pairs | accepts {e.1, e.2}} fun x => ⟨fun hx => ?_, ?_⟩).2.trans ?_
  · obtain ⟨S, small, inside, forces⟩ := h.certificate hf hx
    have hS : accepts S := forces _ fun _ => decide_eq_true
    obtain ⟨a, aT, aS, -⟩ := meets S hS
    obtain ⟨c, cC, cS, both⟩ := partner a S hS small aS
    exact ⟨(a, c), mem_filter.2 ⟨mem_biUnion.2 ⟨a, aT, mem_image_of_mem _ cC⟩, both⟩, inside a aS, inside c cS⟩
  · exact fun ⟨e, he, hx⟩ => above (mem_filter.1 he).2 (by simpa using hx)
  · exact (Nat.mul_le_mul_left 2 (card_filter_le _ _)).trans (by omega)

theorem card_relevant_le_Lmon (hf : Monotone f) : #(relevant f) ≤ Lmon f :=
  (Nat.cast_le.1 (card_relevant_le_L f)).trans (L_le_Lmon hf)

/-- The sensitivity at `x` recurs wherever the relevant variables have the same values. -/
theorem le_ex_sensitivity (hf : Monotone f) {k : ℕ} (small : Lmon f ≤ k) (φ : ℕ → ℝ) (nonneg : ∀ s, 0 ≤ φ s) (x : ι → Bool) :
    φ (sensitivity f x) ≤ 2 ^ k * (unif (ι → Bool)).ex fun y => φ (sensitivity f y) := by
  have chance : ((unif (ι → Bool)).pr fun y => ∀ i ∈ relevant f, y i = x i) = (1 / 2) ^ #(relevant f) := by
    rw [unif_fun, Law.pr_pi_forall_mem _ _ fun i b => b = x i]
    simp [pr_unif_eq]
  calc _ = 2 ^ #(relevant f) * (((unif (ι → Bool)).pr fun y => ∀ i ∈ relevant f, y i = x i) * φ (sensitivity f x)) := by
        rw [chance, ← mul_assoc, ← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ one_le_two ((card_relevant_le_Lmon hf).trans small)) ?_
      (mul_nonneg (Law.pr_nonneg _ _) (nonneg _)) (by positivity)
  rw [Law.pr_eq, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun y => ?_
  split_ifs with agree
  · have flipped (j) : f (flipAt j y) = f (flipAt j x) := dependsOn_relevant f fun i hi => by simp [flipAt_apply, agree i hi]
    simp [sensitivity, flipped, dependsOn_relevant f agree]
  · simpa using nonneg _

/-- An insensitive function is constant, or has bounded size and is sensitive at a constant fraction of the points. -/
theorem Insensitive.Lmon_le_totalInfluence (h : Insensitive f) (hf : Monotone f) : (Lmon f : ℝ) ≤ 2048 * totalInfluence f := by
  by_cases constant : IsConstant f
  · obtain ⟨b, rfl⟩ := constant.exists_eq
    simp [totalInfluence]
  obtain ⟨i, hi⟩ := relevant_nonempty constant
  obtain ⟨x, hx⟩ := mem_relevant.1 hi
  have one : (1 : ℝ) ≤ sensitivity f x := Nat.one_le_cast.2 (card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hx⟩⟩)
  have eight : (Lmon f : ℝ) ≤ 8 := by exact_mod_cast h.Lmon_le hf
  have : (sensitivity f x : ℝ) ≤ 2 ^ 8 * totalInfluence f := le_ex_sensitivity hf (h.Lmon_le hf) _ Nat.cast_nonneg x
  linarith

end Majority.Pieces
