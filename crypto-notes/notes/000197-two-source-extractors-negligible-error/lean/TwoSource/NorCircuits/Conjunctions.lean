import TwoSource.NorCircuits.Circuit

/-!
# Short conjunctions, and how approximations combine

Approximations can be added, and can be multiplied by one event. Two approximations are never multiplied.
-/

noncomputable section

namespace TwoSource

variable {Ω ι : Type} {𝓛 𝓛' : Set (Ω → Prop)} {w w' : ℕ}

/-! ## Conjunctions -/

theorem conjunctions_mono (sub : 𝓛 ⊆ 𝓛') (le : w ≤ w') : conjunctions 𝓛 w ⊆ conjunctions 𝓛' w' :=
  fun _ ⟨l, length, mem, iff⟩ => ⟨l, length.trans le, fun F hF => sub (mem F hF), iff⟩

theorem forall_mem_conjunctions {s : Finset ι} {E : ι → Ω → Prop} (few : s.card ≤ w) (mem : ∀ i ∈ s, E i ∈ 𝓛) :
    (fun ω => ∀ i ∈ s, E i ω) ∈ conjunctions 𝓛 w :=
  ⟨s.toList.map E, by simpa using few, by simpa using mem, by simp⟩

theorem and_mem_conjunctions {E F : Ω → Prop} (hE : E ∈ conjunctions 𝓛 w) (hF : F ∈ conjunctions 𝓛 w') :
    (fun ω => E ω ∧ F ω) ∈ conjunctions 𝓛 (w + w') := by
  obtain ⟨l, length, mem, iff⟩ := hE
  obtain ⟨l', length', mem', iff'⟩ := hF
  exact ⟨l ++ l', by rw [List.length_append]; omega, List.forall_mem_append.2 ⟨mem, mem'⟩,
    fun ω => by rw [List.forall_mem_append, ← iff, ← iff']⟩

/-- Short conjunctions of few events are few. -/
theorem few_conjunctions (𝓛 : Finset (Ω → Prop)) (w : ℕ) :
    ∃ 𝓕 : Finset (Ω → Prop), 𝓕.card ≤ (𝓛.card + 1) ^ w ∧ conjunctions (𝓛 : Set (Ω → Prop)) w ⊆ 𝓕 := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin w => insert (fun _ => True) 𝓛).image fun F ω => ∀ i, F i ω,
    Finset.card_image_le.trans ?_, ?_⟩
  · simpa using Nat.pow_le_pow_left (Finset.card_insert_le (fun _ => True) 𝓛) w
  · rintro E ⟨l, length, mem, iff⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨fun i => if h : i.1 < l.length then l[i.1] else fun _ => True,
      Fintype.mem_piFinset.2 fun i => ?_, funext fun ω => propext ?_⟩)
    · split_ifs with h
      exacts [Finset.mem_insert_of_mem (mem _ (List.getElem_mem h)), Finset.mem_insert_self _ _]
    · rw [iff]
      refine ⟨fun h F hF => ?_, fun h i => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF
        simpa [hi] using h ⟨i, by omega⟩
      · by_cases hi : i.1 < l.length
        · simpa [hi] using h _ (List.getElem_mem hi)
        · simp [hi]

/-! ## Indicators -/

namespace NorCircuit

theorem indicator_mem (E : Ω → Prop) (ω : Ω) : 0 ≤ indicator E ω ∧ indicator E ω ≤ 1 := by
  by_cases h : E ω <;> simp [indicator, h]

theorem indicator_not (E : Ω → Prop) (ω : Ω) : indicator (fun ω => ¬E ω) ω = 1 - indicator E ω :=
  congrFun (Set.indicator_compl {ω | E ω} 1) ω

theorem indicator_and (E F : Ω → Prop) : (indicator fun ω => E ω ∧ F ω) = fun ω => indicator E ω * indicator F ω :=
  Set.inter_indicator_one

theorem indicator_forall (s : Finset ι) (E : ι → Ω → Prop) :
    (indicator fun ω => ∀ i ∈ s, E i ω) = fun ω => ∏ i ∈ s, indicator (E i) ω := funext fun ω => by
  classical
  simp [indicator, Set.indicator_apply, Finset.prod_boole]

theorem pr_forall (μ : Law Ω) (s : Finset ι) (E : ι → Ω → Prop) :
    (μ.pr fun ω => ∀ i ∈ s, E i ω) = μ.ex fun ω => ∏ i ∈ s, indicator (E i) ω := by
  rw [← ex_indicator, indicator_forall]

end NorCircuit

/-! ## Approximations -/

namespace Approximated

open NorCircuit

variable {μ : Law Ω} {𝓕 : Set (Ω → Prop)} {f f' : Ω → ℝ} {N N' : ℕ} {δ δ' : ℝ}

theorem of_mem {F : Ω → Prop} (h : F ∈ 𝓕) : Approximated μ 𝓕 (indicator F) 1 0 :=
  ⟨_, .member h, by simp⟩

theorem of_near (h : Approximated μ 𝓕 f' N δ) (near : (μ.ex fun ω => |f ω - f' ω|) ≤ δ') :
    Approximated μ 𝓕 f N (δ' + δ) :=
  let ⟨Γ, sum, close⟩ := h
  ⟨Γ, sum, (μ.ex_mono fun ω => abs_sub_le _ (f' ω) _).trans ((μ.ex_add _ _).trans_le (add_le_add near close))⟩

theorem add (h : Approximated μ 𝓕 f N δ) (h' : Approximated μ 𝓕 f' N' δ') :
    Approximated μ 𝓕 (fun ω => f ω + f' ω) (N + N') (δ + δ') := by
  obtain ⟨Γ, sum, close⟩ := h
  obtain ⟨Γ', sum', close'⟩ := h'
  refine ⟨_, sum.add sum', le_trans (μ.ex_mono fun ω => ?_) ((μ.ex_add _ _).trans_le (add_le_add close close'))⟩
  rw [add_sub_add_comm]
  exact abs_add_le _ _

theorem sign (h : Approximated μ 𝓕 f N δ) (k : ℕ) : Approximated μ 𝓕 (fun ω => (-1) ^ k * f ω) N δ := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨Γ, sum, close⟩ := ih
    refine ⟨_, sum.neg, (μ.ex_congr fun ω => ?_).trans_le close⟩
    rw [← abs_neg]
    exact congrArg _ (by ring)

theorem sum (s : Finset ι) {f : ι → Ω → ℝ} {N : ι → ℕ} {δ : ι → ℝ} (h : ∀ i ∈ s, Approximated μ 𝓕 (f i) (N i) (δ i)) :
    Approximated μ 𝓕 (fun ω => ∑ i ∈ s, f i ω) (∑ i ∈ s, N i) (∑ i ∈ s, δ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, .zero _, by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A conjunction can be kept as a factor in every term. -/
theorem mul_indicator {A : Ω → Prop} (h : Approximated μ (conjunctions 𝓛 w) f N δ) (hA : A ∈ conjunctions 𝓛 w') :
    Approximated μ (conjunctions 𝓛 (w + w')) (fun ω => f ω * indicator A ω) N δ := by
  obtain ⟨Γ, sum, close⟩ := h
  refine ⟨fun ω => Γ ω * indicator A ω, ?_, le_trans (μ.ex_mono fun ω => ?_) close⟩
  · clear close
    induction sum with
    | zero N => simpa using SignedSum.zero N
    | member hF => exact indicator_and _ A ▸ .member (and_mem_conjunctions hF hA)
    | neg _ ih => simpa only [neg_mul] using ih.neg
    | add _ _ ih ih' => simpa only [add_mul] using ih.add ih'
  · rw [← sub_mul, abs_mul, abs_of_nonneg (indicator_mem A ω).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (indicator_mem A ω).2

end Approximated

end TwoSource
