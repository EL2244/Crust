import KeysThatCompose.Background.RandomPermutations

/-!
# Linearly many random sets tell apart the letters of the next one

Sets of letters are drawn from a distribution that treats all letters alike. The *pattern* of a letter records which of
the sets contain it. After `t` sets, a fresh set of at most half the `n` letters contains a letter whose pattern is not
unique with probability at most `2 n / t`.

The paper shows this by looking at quantiles of the size of a set. The route here is shorter. A set that contains such a
letter is likely to split two letters with the same pattern, and each split adds a pattern, which can happen only `n`
times.
-/

noncomputable section
namespace KeysThatCompose.Reduction
open Equiv Finset

variable {Ω : Type} [DecidableEq Ω] {t : ℕ} (sets : Fin t → Finset Ω) (K : Finset Ω)

/-- Which of the sets contain `x`. -/
def pattern (x : Ω) : Fin t → Bool := fun i => x ∈ sets i

/-- Some letter of `K` has the same pattern as another letter. -/
def Confuses : Prop := ∃ x ∈ K, ∃ y ≠ x, pattern sets x = pattern sets y

/-- The set `K` separates two letters with the same pattern. -/
def IsSplitBy : Prop := ∃ x y, pattern sets x = pattern sets y ∧ ¬(x ∈ K ↔ y ∈ K)

theorem pattern_cons_eq_iff {x y : Ω} : pattern (Fin.cons K sets) x = pattern (Fin.cons K sets) y ↔
    (x ∈ K ↔ y ∈ K) ∧ pattern sets x = pattern sets y := by
  simp [funext_iff, pattern, Fin.forall_fin_succ]

variable [Fintype Ω]

/-! ## A confused set is likely to split -/

/-- Exchanging each letter of a minority `K` with a partner outside, on the toss of a coin, separates any letter of `K`
from any other letter half of the time. -/
theorem exists_separating (minority : 2 * #K ≤ Fintype.card Ω) :
    ∃ ν : Law (Perm Ω), ∀ x ∈ K, ∀ y ≠ x, 1 / 2 ≤ ν.pr fun σ => ¬(σ⁻¹ x ∈ K ↔ σ⁻¹ y ∈ K) := by
  obtain ⟨outside, hout⟩ := Function.Embedding.exists_of_card_le_finset (α := K) (s := Kᶜ)
    (by rw [Fintype.card_coe, card_compl]; omega)
  obtain ⟨P, covers⟩ : ∃ P : Pairing K K, ∀ x ∈ K, ∃ i, P.inside i = x :=
    ⟨⟨.subtype _, outside, fun i => i.2, fun i => mem_compl.1 (hout ⟨i, rfl⟩)⟩, fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩
  refine ⟨law fun coins => (P.exchange coins)⁻¹, fun x hx y ne => ?_⟩
  obtain ⟨i, rfl⟩ := covers x hx
  let Separates (coins : K → Bool) : Prop := ¬(P.exchange coins (P.inside i) ∈ K ↔ P.exchange coins y ∈ K)
  let turn (coins : K → Bool) : K → Bool := Function.update coins i (!coins i)
  have involutive : Function.Involutive turn := fun coins => by simp [turn]
  have either (coins : K → Bool) : Separates coins ∨ Separates (turn coins) := by
    have inside (coins j) : P.exchange coins (P.inside j) ∈ K ↔ coins j = false := by
      cases h : coins j <;> simp [P.exchange_inside, h, P.inside_mem, P.outside_notMem]
    have outside (coins j) : P.exchange coins (P.outside j) ∈ K ↔ coins j = true := by
      cases h : coins j <;> simp [P.exchange_outside, h, P.inside_mem, P.outside_notMem]
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ | avoids := P.trichotomy y
    · simp only [Separates, turn, inside, Function.update_apply]
      grind
    · simp only [Separates, turn, inside, outside, Function.update_apply]
      grind
    · simp only [Separates, turn, inside, P.exchange_of_avoids _ avoids, Function.update_self]
      grind
  have union := (unif (K → Bool)).pr_le_add (E := fun _ => True) fun coins _ => either coins
  rw [Law.pr_true, pr_unif_comp (law_bijective involutive.bijective) Separates] at union
  show 1 / 2 ≤ (unif (K → Bool)).pr Separates
  linarith

/-- The claim for a uniform set of a fixed size. -/
theorem pr_confuses_image_le (minority : 2 * #K ≤ Fintype.card Ω) :
    ((unif (Perm Ω)).pr fun π => Confuses sets (K.map π.toEmbedding)) ≤
      2 * (unif (Perm Ω)).pr fun π => IsSplitBy sets (K.map π.toEmbedding) := by
  obtain ⟨ν, separates⟩ := exists_separating K minority
  rw [pr_unif_eq_perturbed ν fun π => IsSplitBy sets (K.map π.toEmbedding), ← Law.ex_const_mul]
  refine Law.pr_le_ex _ (fun π => mul_nonneg zero_le_two (Law.pr_nonneg ..)) fun π ⟨x, hx, y, ne, same⟩ => ?_
  have half : 1 / 2 ≤ ν.pr fun σ => IsSplitBy sets (K.map (π * σ).toEmbedding) :=
    (separates _ (mem_map_equiv.1 hx) _ (π.symm.injective.ne ne)).trans
      (ν.pr_mono fun σ apart => ⟨x, y, same, by rwa [mem_map_equiv, mem_map_equiv]⟩)
  linarith

variable {ν : Law (Finset Ω)}

theorem pr_confuses_le (symmetric : ∀ π : Perm Ω, ν.map (·.map π.toEmbedding) = ν) :
    (ν.pr fun K => 2 * #K ≤ Fintype.card Ω ∧ Confuses sets K) ≤ 2 * ν.pr (IsSplitBy sets) := by
  rw [pr_eq_perturbed symmetric (unif _), pr_eq_perturbed symmetric (unif _), ← Law.ex_const_mul]
  refine ν.ex_mono fun K => ?_
  by_cases minority : 2 * #K ≤ Fintype.card Ω
  · exact (Law.pr_mono _ fun _ => And.right).trans (pr_confuses_image_le sets K minority)
  · exact (Law.pr_eq_zero _ fun _ both => minority (by simpa using both.1)).trans_le
      (mul_nonneg zero_le_two (Law.pr_nonneg ..))

/-! ## Each split adds a pattern -/

/-- The number of different patterns. -/
def patterns : ℕ := #(univ.image (pattern sets))

open Classical in
theorem patterns_add_le_cons : patterns sets + (if IsSplitBy sets K then 1 else 0) ≤ patterns (Fin.cons K sets) := by
  have forget : univ.image (pattern sets) = (univ.image (pattern (Fin.cons K sets))).image Fin.tail := by
    rw [image_image]
    rfl
  rw [patterns, forget]
  split_ifs with split
  · obtain ⟨x, y, same, apart⟩ := split
    refine Nat.succ_le_of_lt (card_image_le.lt_of_ne fun eq => apart ((pattern_cons_eq_iff sets K).1 ?_).1)
    exact injOn_of_card_image_eq eq (by simp) (by simp) same
  · exact card_image_le

/-- After `t` sets, a fresh minority is confused with probability at most `2 n / t`. -/
theorem mul_pr_confuses_le (symmetric : ∀ π : Perm Ω, ν.map (·.map π.toEmbedding) = ν) (t : ℕ) :
    (t * (ν.iid (Fin t)).ex fun sets => ν.pr fun K => 2 * #K ≤ Fintype.card Ω ∧ Confuses sets K) ≤
      2 * Fintype.card Ω := by
  classical
  let confusion (t : ℕ) : ℝ := (ν.iid (Fin t)).ex fun sets => ν.pr fun K => 2 * #K ≤ Fintype.card Ω ∧ Confuses sets K
  let progress (t : ℕ) : ℝ := (ν.iid (Fin t)).ex fun sets => patterns sets
  have oneMore {t : ℕ} (φ : (Fin (t + 1) → Finset Ω) → ℝ) :
      (ν.iid (Fin (t + 1))).ex φ = (ν.iid (Fin t)).ex fun sets => ν.ex fun K => φ (Fin.cons K sets) := by
    rw [Law.iid, Law.pi_finCons]
    exact ν.ex_comm (ν.iid (Fin t)) _
  have falls (t : ℕ) : confusion (t + 1) ≤ confusion t :=
    (oneMore _).trans_le <| Law.ex_mono _ fun sets => ν.ex_le_const fun K' => ν.pr_mono
      fun K ⟨minority, x, hx, y, ne, same⟩ => ⟨minority, x, hx, y, ne, ((pattern_cons_eq_iff sets K').1 same).2⟩
  have rises (t : ℕ) : progress t + confusion t / 2 ≤ progress (t + 1) := by
    simp only [progress, confusion, oneMore, ← Law.ex_div_const, ← Law.ex_add]
    refine Law.ex_mono _ fun sets => ?_
    have adds : (ν.ex fun K => patterns sets + if IsSplitBy sets K then 1 else 0) ≤
        ν.ex fun K => patterns (Fin.cons K sets) :=
      ν.ex_mono fun K => by exact_mod_cast patterns_add_le_cons sets K
    rw [Law.ex_add, Law.ex_const, ← Law.pr_eq] at adds
    linarith [pr_confuses_le sets symmetric]
  have paid : t * confusion t ≤ 2 * progress t := by
    induction t with
    | zero => simpa using Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _
    | succ t ih =>
      push_cast
      linarith [falls t, rises t, mul_le_mul_of_nonneg_left (falls t) t.cast_nonneg]
  have bounded : progress t ≤ Fintype.card Ω := Law.ex_le_const _ fun _ => Nat.cast_le.2 card_image_le
  exact paid.trans (by linarith)

end KeysThatCompose.Reduction
