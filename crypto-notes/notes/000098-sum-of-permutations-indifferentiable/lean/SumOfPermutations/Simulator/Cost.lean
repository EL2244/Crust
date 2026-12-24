import SumOfPermutations.Simulator.Equations
import SumOfPermutations.Simulator.Lazy

/-!
# Two trials in three are accepted (Lemma 9.5)

In this file `F` is a random coloring, sampled lazily. Most of it has never been read, so most candidates share nothing
with the table. Hence a search has constant expected cost, and `(1/2) ^ trials` is a reserve that pays for every search
that ever fails.
-/

noncomputable section
namespace SumOfPermutations.Sim
open Poly Finset Function
open scoped Classical
variable {Γ : Graph} {K : Type} {T : List (Entry Γ)} {k : K} {a : Ask Γ} {B : K × Γ.X → Law Γ.Y} {j x y u w : ℝ}

/-- All but `j` values of `F` are still uniform colors. -/
def Touched (B : K × Γ.X → Law Γ.Y) (j : ℝ) : Prop := ∃ S : Finset (K × Γ.X), S.card ≤ j ∧ ∀ i ∉ S, B i = law Γ.value

theorem Touched.mono {j' : ℝ} (h : Touched B j) (le : j ≤ j') : Touched B j' := h.imp fun _ h => ⟨h.1.trans le, h.2⟩

theorem Touched.update (h : Touched B j) (i : K × Γ.X) (ν : Law Γ.Y) : Touched (update B i ν) (j + 1) := by
  obtain ⟨S, small, rest⟩ := h
  have : ((insert i S).card : ℝ) ≤ S.card + 1 := by exact_mod_cast card_insert_le _ _
  refine ⟨insert i S, by linarith, fun i' h => ?_⟩
  rw [mem_insert, not_or] at h
  rw [update_of_ne h.1, rest i' h.2]

namespace Sparse
variable (hT : Sparse T)
include hT

theorem pr_neighbor_used_le (v : Γ.V) : (unif Γ.Z).pr (Γ.mate v · ∈ (table T).used) ≤ 1 / 64 := by
  have few : ((univ.filter fun z => Γ.mate v z ∈ (table T).used).card : ℝ) ≤ 2 * (table T).card := by
    exact_mod_cast ((table T).card_used_neighbors_le v).trans (Nat.mul_le_mul_right _ (by have := Γ.t_cases; omega))
  rw [pr_unif, ← Graph.d, div_le_iff₀ Γ.d_pos]
  linarith [(div_le_iff₀ Γ.L_pos).1 hT.θ_le, Γ.L_le_d]

/-- A candidate is open with probability at least `15/16`. -/
theorem bill_candidate (new : lookup T a = none) (hB : Touched B j) (hj : j ≤ 3 * Γ.L / 128) (hw : 0 ≤ w)
    {φ : Entry Γ → (K × Γ.X → Law Γ.Y) → ℝ}
    (h : ∀ e B', Touched B' (j + 1) → e.Answers a → φ e B' ≤ if isOpen T e then u else u + w) :
    (candidate k a).bill x y φ B ≤ y + u + w / 16 := by
  have new : ¬∃ e ∈ table T, e.Answers a := mt isSome_lookup.2 (by simp [new])
  cases a with
  | forward i =>
    have each (z : Γ.Z) (B') (hB' : Touched B' (j + 1)) (v : Γ.V) : φ ⟨i, v, z⟩ B' ≤
        u + w * ((if v ∈ (table T).used then 1 else 0) + if Γ.mate v z ∈ (table T).used then 1 else 0) := by
      refine (h ⟨i, v, z⟩ _ hB' rfl).trans ?_
      simp only [isOpen_iff, isUsed_iff, mt Table.mem_inputs.1 new]
      split_ifs <;> first | linarith | tauto
    simp only [candidate, Proc.bill_bind, Proc.bill_query, Proc.bill_sample, Proc.bill_pure, add_assoc y, add_le_add_iff_left]
    refine Law.ex_le_const _ fun sum => (Law.ex_mono _ (each _ _ (hB.update _ _))).trans ?_
    rw [ex_unif_eq_expect, expect_add_distrib, Fintype.expect_const, ← mul_expect, expect_add_distrib,
      Γ.expect_mate _ fun v => if v ∈ (table T).used then 1 else 0, ← pr_unif_eq_expect, hT.valid.pr_used]
    linarith [mul_le_mul_of_nonneg_left hT.θ_le hw]
  | inverse v =>
    have each (i : Γ.X) (z : Γ.Z) (B') (hB' : Touched B' (j + 1)) (flip : Bool) :
        φ ⟨i, if flip then Γ.mate v z else v, z⟩ B' ≤
          u + w * if i ∈ (table T).inputs ∨ Γ.mate v z ∈ (table T).used then 1 else 0 := by
      refine (h _ _ hB' (by cases flip <;> simp)).trans ?_
      by_cases h₁ : i ∈ (table T).inputs <;> by_cases h₂ : Γ.mate v z ∈ (table T).used <;> cases flip <;>
        simp [isOpen_iff, isUsed_iff, mt Table.mem_used.1 new, h₁, h₂]
    -- Few inputs are in the table or have been read, and the others have uniform colors.
    obtain ⟨S, small, rest⟩ := id hB
    let spoiled := (table T).inputs ∪ S.image Prod.snd
    have few : (unif Γ.X).pr (· ∈ spoiled) ≤ 1 / 32 := by
      have : (spoiled.card : ℝ) ≤ (table T).card + S.card := by
        exact_mod_cast (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
      rw [pr_unif_mem, ← Graph.L, div_le_iff₀ Γ.L_pos]
      linarith [(div_le_iff₀ Γ.L_pos).1 hT.θ_le]
    have blocked (i : Γ.X) : ((B (k, i)).pr fun sum => i ∈ (table T).inputs ∨ Γ.mate v (Γ.color sum) ∈ (table T).used) ≤
        (if i ∈ spoiled then 1 else 0) + 1 / 64 := by
      split_ifs with hi
      · exact (Law.pr_le_one _ _).trans (by norm_num)
      · rw [mem_union, not_or] at hi
        rw [rest _ fun h => hi.2 (mem_image_of_mem Prod.snd h)]
        simpa [hi.1] using hT.pr_neighbor_used_le v
    simp only [candidate, Proc.bill_bind, Proc.bill_query, Proc.bill_sample, Proc.bill_pure]
    refine (Law.ex_mono _ (ψ := fun i => y + (u + w * ((if i ∈ spoiled then 1 else 0) + 1 / 64))) fun i => ?_).trans ?_
    · refine add_le_add le_rfl ((Law.ex_mono _ fun sum => Law.ex_le_const _ (each i _ _ (hB.update _ _))).trans ?_)
      rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
      linarith [mul_le_mul_of_nonneg_left (blocked i) hw]
    · simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
      linarith [mul_le_mul_of_nonneg_left few hw]

/-- The expected number of calls in an estimate is at most six times the load of its monomial. -/
theorem bill_estimate (hx : 0 ≤ x) {φ : ℕ × Monomial (Unknown Γ) → (K × Γ.X → Law Γ.Y) → ℝ} (h : ∀ r, φ r B ≤ u) (calls : ℕ)
    (m : Monomial (Unknown Γ)) : (estimate T calls m).bill x y φ B ≤ 6 * x * m.load + u := by
  have stop (r) (m : Monomial (Unknown Γ)) : φ r B ≤ 6 * x * m.load + u := by
    linarith [h r, mul_le_mul_of_nonneg_left m.one_le_load hx]
  induction calls generalizing m with
  | zero => exact stop _ _
  | succ calls ih =>
    rw [estimate, Proc.loop_succ]
    split_ifs with more
    · rw [Proc.bill_tick, Proc.bill_bind, Proc.bill_sample]
      refine (add_le_add le_rfl (Law.ex_mono _ ih)).trans ?_
      rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
      linarith [mul_le_mul_of_nonneg_left (load_expand hT.load_rule m (by simpa using more)) hx,
        mul_le_mul_of_nonneg_left m.one_le_load hx]
    · exact stop _ _

/-- A trial makes one query and at most 12 calls on average, and it rejects with probability at most `1/3`. -/
theorem bill_trial (new : lookup T a = none) (hB : Touched B j) (hj : j ≤ 3 * Γ.L / 128) (hx : 0 ≤ x) (hw : 0 ≤ w)
    {φ : ℕ × Option (Entry Γ) → (K × Γ.X → Law Γ.Y) → ℝ}
    (accept : ∀ c e B', Touched B' (j + 1) → e.Answers a → isOpen T e → φ (c, some e) B' ≤ u)
    (reject : ∀ c B', Touched B' (j + 1) → φ (c, none) B' ≤ u + w) (calls : ℕ) :
    (trial T k a calls).bill x y φ B ≤ 12 * x + y + u + w / 3 := by
  simp only [trial, Proc.bill_bind, Proc.bill_sample, Proc.bill_pure]
  refine (hT.bill_candidate new hB hj hw (u := 12 * x + u + 2 / 9 * w) fun e B' hB' answers => ?_).trans (by linarith)
  -- With probability 7/9 the verdict is `+` at once.
  have atOnce : 7 / 9 ≤ (verdict T e.vertex e.color).pr (· = (true, [])) := by
    rw [Law.pr_eq, verdict, ex_blend (by norm_num) (by norm_num), one, Law.ex_pure, ite_eq_left rfl, ← Law.pr_eq]
    push_cast
    exact (le_div_iff₀ (by norm_num)).2 (le_add_of_le_of_nonneg (by norm_num) (mul_nonneg zero_le_two (Law.pr_nonneg _ _)))
  refine (Law.ex_mono _ (ψ := fun m => 6 * x * Monomial.load m + (u + w) -
    (if isOpen T e then w else 0) * if m = (true, []) then 1 else 0) fun m => ?_).trans ?_
  · by_cases quick : isOpen T e ∧ m = (true, [])
    · obtain ⟨isOpen, rfl⟩ := quick
      have := accept (calls + 8) e B' hB' answers isOpen
      simp [estimate, Proc.loop_succ, isOpen, Monomial.load]
      linarith
    · rw [ite_zero_mul_ite_zero, ite_eq_right quick, sub_zero]
      refine hT.bill_estimate hx (fun r => ?_) _ _
      split_ifs with h
      · linarith [accept r.1 e B' hB' answers (by simp_all)]
      · exact reject _ _ hB'
  · rw [Law.ex_sub, Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_const_mul, ← Law.pr_eq]
    split_ifs <;>
      linarith [mul_le_mul_of_nonneg_left (hT.load_verdict e.vertex e.color).le hx, mul_le_mul_of_nonneg_left atOnce hw]

/-- A search makes at most `3/2` trials on average, and the reserve covers the chance that it fails. -/
theorem bill_search (new : lookup T a = none) (hj : j ≤ 3 * Γ.L / 128) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    {φ : ℕ × ℕ × Option (Entry Γ) → (K × Γ.X → Law Γ.Y) → ℝ}
    (found : ∀ (t c : ℕ) e B', Touched B' (j - t) → e.Answers a → isOpen T e → φ (t, c, some e) B' ≤ u + w * (1 / 2) ^ t / 3)
    (failed : ∀ c B', Touched B' j → φ (0, c, none) B' ≤ u + w * 4 / 3) (trials calls : ℕ) (hB : Touched B (j - trials)) :
    (search T k a trials calls).bill x y φ B ≤ u + w * (1 / 2) ^ trials * 4 / 3 + 3 / 2 * (13 * x + y) := by
  induction trials generalizing calls B with
  | zero => exact (failed _ _ (by simpa using hB)).trans (by linarith)
  | succ t ih =>
    rw [search, Proc.loop_succ, ite_eq_left (by rfl), Proc.bill_tick, Proc.bill_bind]
    have step : j - (t + 1 : ℕ) + 1 = j - t := by push_cast; ring
    refine (add_le_add le_rfl (hT.bill_trial new hB (by linarith [(t + 1).cast_nonneg (α := ℝ)]) hx
      (u := u + w * (1 / 2) ^ t / 3) (w := w * (1 / 2) ^ t + 3 / 2 * (13 * x + y)) (by positivity)
      (fun c e B' hB' answers isOpen => ?_) (fun c B' hB' => (ih c (step ▸ hB')).trans_eq (by ring)) calls)).trans_eq (by ring)
    cases t <;> exact found _ c e B' (step ▸ hB') answers isOpen

end Sparse
end SumOfPermutations.Sim
