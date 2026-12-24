import Shared.Probability.Birthday

/-!
# General facts about finite probability

Independent families indexed by a finite part of an infinite set, and two facts about adaptive sampling. An adaptive procedure that
looks at a part of the outcome `a` is described by the relation `Alike a b`: the outcome `b` agrees with `a` on that part.
-/

noncomputable section
namespace TweakableRounds
open Finset Function

variable {α κ : Type}

/-! ## Independent families -/

section
variable [DecidableEq κ] [Nonempty α] {s : Finset κ} {μ : κ → Law α} {i : κ}

/-- Independent samples from `μ i` for `i ∈ s`. The other coordinates are constant. -/
def independent (s : Finset κ) (μ : κ → Law α) : Law (κ → α) :=
  (Law.pi fun i : s => μ i).map (updateFinset (fun _ => Classical.arbitrary α) s)

/-- One coordinate may be sampled again. -/
theorem ex_independent_update (hi : i ∈ s) (φ : (κ → α) → ℝ) :
    (independent s μ).ex φ = (μ i).ex fun a => (independent s μ).ex fun x => φ (update x i a) := by
  rw [Law.ex_comm]
  simp only [independent, Law.ex_map]
  rw [Law.ex_pi_update _ (⟨i, hi⟩ : s)]
  refine Law.ex_congr _ fun x => Law.ex_congr _ fun a => congrArg φ (funext fun k => ?_)
  by_cases e : k = i
  · subst e; simp [updateFinset, hi]
  · simp [updateFinset, e]

theorem pr_independent_update (hi : i ∈ s) (E : (κ → α) → Prop) :
    (independent s μ).pr E = (μ i).ex fun a => (independent s μ).pr fun x => E (update x i a) :=
  ex_independent_update hi _

theorem pr_independent_forall (E : κ → α → Prop) :
    ((independent s μ).pr fun x => ∀ i ∈ s, E i (x i)) = ∏ i ∈ s, (μ i).pr (E i) := by
  rw [← prod_coe_sort, ← Law.pr_pi_forall (fun i : s => μ i) fun i => E i, independent, Law.pr_map]
  exact Law.pr_congr _ fun x => by simp +contextual [updateFinset]

theorem independent_cond {E : κ → α → Prop} (h : ∀ i ∈ s, 0 < (μ i).pr (E i)) :
    ((independent s μ).cond fun x => ∀ i ∈ s, E i (x i)) = independent s fun i => (μ i).cond (E i) := by
  rw [independent, Law.cond_map, independent, ← Law.pi_cond (μ := fun i : s => μ i) fun i => h i i.2]
  congr 2
  exact funext fun x => by simp +contextual [updateFinset]

theorem mem_support_of_mem_independent {x : κ → α} (hx : x ∈ (independent s μ).support) (hi : i ∈ s) :
    x i ∈ (μ i).support := by
  obtain ⟨y, hy, rfl⟩ := Law.mem_support_map.1 hx
  simpa [updateFinset, hi] using Law.mem_support_pi.1 hy ⟨i, hi⟩

/-- Prescribing some coordinates costs the probability that they have these values. -/
theorem prod_mass_mul_ex_le {A : Finset κ} (hA : A ⊆ s) (y : κ → α) {φ : (κ → α) → ℝ} (nonneg : ∀ x, 0 ≤ φ x) :
    (∏ i ∈ A, (μ i).mass (y i)) * ((independent s μ).ex fun x => φ (A.piecewise y x)) ≤ (independent s μ).ex φ := by
  induction A using Finset.induction_on generalizing φ with
  | empty => simp
  | insert i A hi ih =>
    rw [prod_insert hi, mul_assoc, ex_independent_update (hA (mem_insert_self i A)) φ]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Law.mass_nonneg _ _))
      (Law.mass_mul_le_ex _ (fun a => Law.ex_nonneg _ _ fun x => nonneg _) (y i))
    simpa only [piecewise_insert] using ih ((subset_insert i A).trans hA) fun x => nonneg (update x i (y i))

end

/-! ## Adaptive sampling -/

section
variable {Alike : α → α → Prop}

private theorem class_eq_iff (h : Equivalence Alike) {a b : α} : Alike b = Alike a ↔ Alike a b :=
  ⟨fun e => e ▸ h.refl b, fun e => funext fun _ => propext ⟨h.trans e, h.trans (h.symm e)⟩⟩

/-- The part of the outcome that was not looked at may be sampled again. -/
theorem ex_resample (h : Equivalence Alike) {μ : Law α} {E : α → Prop} (pos : 0 < μ.pr E)
    (decided : ∀ a b, Alike a b → E a → E b) (φ : α → ℝ) :
    ((μ.cond E).ex fun a => (μ.cond (Alike a)).ex φ) = (μ.cond E).ex φ := by
  rw [← (μ.cond E).ex_ex_cond Alike fun _ => φ, Law.ex_map]
  refine Law.ex_congr_support _ fun a ha => ?_
  obtain ⟨ha, hE⟩ := (Law.mem_support_cond pos).1 ha
  rw [Law.cond_cond (F := (Alike · = Alike a)) (Law.pr_pos_iff.2 ⟨a, ha, hE, rfl⟩)]
  congr 2
  exact funext fun b => by rw [class_eq_iff h, and_iff_right_of_imp fun e => decided a b e hE]

/-- Two laws can be compared by the probabilities that they give to each possible view. -/
theorem pr_le_ex_of_views (h : Equivalence Alike) {μ ν : Law α} {E : α → Prop} {g : α → ℝ} (nonneg : ∀ a, 0 ≤ g a)
    (decided : ∀ a b, Alike a b → g b = g a) (le : ∀ a ∈ ν.support, E a → ν.pr (Alike a) ≤ μ.pr (Alike a) * g a) :
    ν.pr E ≤ μ.ex g := by
  classical
  let views := (ν.support.filter E).image Alike
  calc ν.pr E ≤ ∑ V ∈ views, ν.pr V :=
        (ν.pr_mono_support fun a ha hE => ⟨Alike a, mem_image_of_mem _ (mem_filter.2 ⟨ha, hE⟩), h.refl a⟩).trans
          (ν.pr_exists_mem_le views fun V => V)
    _ ≤ ∑ V ∈ views, μ.ex fun b => if Alike b = V then g b else 0 := sum_le_sum fun V hV => by
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hV
        refine (le a (mem_filter.1 ha).1 (mem_filter.1 ha).2).trans_eq ?_
        rw [μ.pr_eq, ← Law.ex_mul_const]
        exact μ.ex_congr fun b => by by_cases e : Alike a b <;> simp [class_eq_iff h, e, decided a b]
    _ ≤ μ.ex g := by
        rw [← Law.ex_sum]
        exact μ.ex_mono fun b => by rw [sum_ite_eq]; split_ifs; exacts [le_rfl, nonneg b]

end
end TweakableRounds
