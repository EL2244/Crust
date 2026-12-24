import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Finset Classical
noncomputable section
namespace ChallengeRewinding

/-- mass of an event under finite weights -/
def Pr {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (A : Ω → Prop) : ℝ := ∑ ω, if A ω then w ω else 0

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}

lemma Pr_nonneg (hw : ∀ ω, 0 ≤ w ω) (A) : 0 ≤ Pr w A :=
  sum_nonneg fun ω _ => by split_ifs <;> simp [hw]

lemma Pr_mono (hw : ∀ ω, 0 ≤ w ω) {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : Pr w A ≤ Pr w B :=
  sum_le_sum fun ω _ => by
    by_cases hA : A ω
    · simp [hA, h ω hA]
    · simp only [hA, if_false]; split_ifs <;> simp [hw]

lemma Pr_or (hw : ∀ ω, 0 ≤ w ω) (A B : Ω → Prop) : Pr w (fun ω => A ω ∨ B ω) ≤ Pr w A + Pr w B := by
  unfold Pr; rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have := hw ω
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB, this]

lemma Pr_exists {ι : Type*} (hw : ∀ ω, 0 ≤ w ω) (I : Finset ι) (A : ι → Ω → Prop) :
    Pr w (fun ω => ∃ i ∈ I, A i ω) ≤ ∑ i ∈ I, Pr w (A i) := by
  unfold Pr; rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  have hn : ∀ i ∈ I, 0 ≤ (if A i ω then w ω else 0) := fun i _ => by split_ifs <;> simp [hw]
  split_ifs with h
  · obtain ⟨i, hi, hA⟩ := h
    have := single_le_sum hn hi
    simpa [hA] using this
  · exact sum_nonneg hn

lemma Pr_split (A B : Ω → Prop) :
    Pr w A = Pr w (fun ω => A ω ∧ B ω) + Pr w (fun ω => A ω ∧ ¬ B ω) := by
  unfold Pr; rw [← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB]

/-- product weight -/
def iid {ι : Type*} [Fintype ι] (w : Ω → ℝ) (x : ι → Ω) : ℝ := ∏ i, w (x i)

lemma iid_nonneg {ι : Type*} [Fintype ι] (hw : ∀ ω, 0 ≤ w ω) (x : ι → Ω) : 0 ≤ iid w x :=
  prod_nonneg fun i _ => hw _

lemma iid_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (h1 : ∑ ω, w ω = 1) :
    ∑ x : ι → Ω, iid w x = 1 := by
  unfold iid
  rw [← Fintype.prod_sum (fun (_ : ι) ω => w ω)]; simp [h1]

/-- sample i holds an element that no other sample holds -/
def Uniq {ι α : Type*} (F : Ω → Finset α) (x : ι → Ω) (i : ι) : Prop :=
  ∃ a ∈ F (x i), ∀ j, j ≠ i → a ∉ F (x j)

lemma uniq_card {ι α : Type*} [Fintype ι] (F : Ω → Finset α) (x : ι → Ω) :
    (univ.filter (Uniq F x)).card ≤ (univ.biUnion fun i => F (x i)).card := by
  have : ∀ i : (univ.filter (Uniq F x)), ∃ a ∈ F (x i), ∀ j, j ≠ i.1 → a ∉ F (x j) :=
    fun i => (mem_filter.1 i.2).2
  choose f hf hf' using this
  rw [← card_attach]
  refine card_le_card_of_injOn f (fun i _ => by simpa using ⟨i.1, hf i⟩) ?_
  intro i _ j _ h
  by_contra hne
  exact hf' i j.1 (fun e => hne (Subtype.ext e.symm)) (h ▸ hf j)

/-- Missing mass under a permutation-invariant event. -/
theorem missing_mass {ι α : Type*} [Fintype ι] [DecidableEq ι] (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1)
    (F : Ω → Finset α) (Good : (ι → Ω) → Prop) (B : ℕ)
    (hsym : ∀ (σ : Equiv.Perm ι) x, Good x → Good (x ∘ σ))
    (hB : ∀ x, Good x → (univ.biUnion fun i => F (x i)).card ≤ B) (i : ι) :
    Pr (iid w) (fun x : ι → Ω => Uniq F x i ∧ Good x) ≤ B / Fintype.card ι := by
  have hpos : (0:ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  have hsw : ∀ j, Pr (iid w) (fun x : ι → Ω => Uniq F x i ∧ Good x) ≤
      Pr (iid w) (fun x : ι → Ω => Uniq F x j ∧ Good x) := by
    intro j
    let σ := Equiv.swap i j
    have e : Pr (iid w) (fun x : ι → Ω => Uniq F x j ∧ Good x) =
        Pr (iid w) (fun x : ι → Ω => Uniq F (x ∘ σ) j ∧ Good (x ∘ σ)) := by
      unfold Pr
      symm
      refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Ω)) _ _ fun x => ?_
      have h2 : (Equiv.arrowCongr σ.symm (Equiv.refl Ω)) x = x ∘ σ := by ext; simp
      have h3 : iid w (x ∘ σ) = iid w x := by
        unfold iid; exact Equiv.prod_comp σ (fun k => w (x k))
      rw [h2, h3]
    rw [e]
    refine Pr_mono (iid_nonneg hw) fun x ⟨⟨a, ha, hu⟩, hg⟩ => ⟨⟨a, by simpa [σ] using ha, fun k hk => ?_⟩, hsym σ x hg⟩
    refine hu (σ k) fun h => hk ?_
    have : σ (σ k) = σ i := by rw [h]
    simpa [σ] using this
  rw [le_div_iff₀ hpos]
  calc _ = ∑ _j : ι, Pr (iid w) (fun x : ι → Ω => Uniq F x i ∧ Good x) := by simp [mul_comm]
    _ ≤ ∑ j : ι, Pr (iid w) (fun x : ι → Ω => Uniq F x j ∧ Good x) := sum_le_sum fun j _ => hsw j
    _ ≤ ∑ x : ι → Ω, iid w x * B := by
      unfold Pr; rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      have hx := iid_nonneg hw x
      by_cases hg : Good x
      · simp only [hg, and_true]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        have := (uniq_card F x).trans (hB x hg)
        refine mul_le_mul_of_nonneg_left ?_ hx
        exact_mod_cast this
      · simp only [hg, and_false, if_false, sum_const_zero]; positivity
    _ = B := by rw [← sum_mul, iid_sum h1, one_mul]

/-- marginal of a dependent product -/
lemma marginal {S : Type*} [Fintype S] [DecidableEq S] {T : S → Type*} [∀ s, Fintype (T s)]
    (κ : ∀ s, T s → ℝ) (h1 : ∀ s, ∑ y, κ s y = 1) (s : S) (f : T s → ℝ) :
    ∑ t : ∀ s, T s, (∏ u, κ u (t u)) * f (t s) = ∑ y, κ s y * f y := by
  let g : ∀ u, T u → ℝ := Function.update κ s (fun y => κ s y * f y)
  have e : ∀ t : ∀ s, T s, (∏ u, κ u (t u)) * f (t s) = ∏ u, g u (t u) := by
    intro t
    rw [← mul_prod_erase univ _ (mem_univ s), ← mul_prod_erase univ (fun u => g u (t u)) (mem_univ s)]
    have : ∏ u ∈ univ.erase s, g u (t u) = ∏ u ∈ univ.erase s, κ u (t u) :=
      prod_congr rfl fun u hu => by simp [g, Function.update_of_ne (ne_of_mem_erase hu)]
    rw [this]; simp [g]; ring
  simp_rw [e]
  rw [← Fintype.prod_sum, ← mul_prod_erase univ _ (mem_univ s)]
  have : ∏ u ∈ univ.erase s, ∑ y, g u y = 1 :=
    prod_eq_one fun u hu => by simp [g, Function.update_of_ne (ne_of_mem_erase hu), h1]
  rw [this]; simp [g]

/-- a doomed-to-alive flip exists -/
theorem flip_exists (alive : ℕ → Prop) (r : ℕ) (h0 : ¬ alive 0) (hr : alive r) :
    ∃ i < r, ¬ alive i ∧ alive (i+1) := by
  induction r with
  | zero => exact absurd hr h0
  | succ n ih =>
    by_cases h : alive n
    · obtain ⟨i, hi, h'⟩ := ih h; exact ⟨i, by omega, h'⟩
    · exact ⟨n, by omega, h, hr⟩

/-- Weak fork points. U s = "s is visited and used"; g s is a nonnegative weight attached to s. -/
theorem weak_points {S : Type*} [Fintype S] (hw : ∀ ω, 0 ≤ w ω) (U : S → Ω → Prop) (g : S → ℝ)
    (hg : ∀ s, 0 ≤ g s) (c : ℝ) (hc : 0 ≤ c) :
    Pr w (fun ω => ∃ s, U s ω ∧ Pr w (U s) < c * g s) ≤ c * ∑ s, g s := by
  calc _ ≤ Pr w (fun ω => ∃ s ∈ univ, U s ω ∧ Pr w (U s) < c * g s) :=
        Pr_mono hw fun ω ⟨s, h⟩ => ⟨s, mem_univ _, h⟩
    _ ≤ _ := Pr_exists hw _ _
    _ ≤ ∑ s, c * g s := by
        refine sum_le_sum fun s _ => ?_
        by_cases h : Pr w (U s) < c * g s
        · simp only [h, and_true]; exact h.le
        · simp only [h, and_false]; unfold Pr; simp; exact mul_nonneg hc (hg s)
    _ = _ := by rw [mul_sum]

#print axioms missing_mass
#print axioms marginal
#print axioms weak_points
end ChallengeRewinding
