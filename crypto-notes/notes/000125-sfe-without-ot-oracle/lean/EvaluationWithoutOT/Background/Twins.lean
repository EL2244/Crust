import EvaluationWithoutOT.Background.Few

/-!
# Two samples with the same record

A sample consists of a public record and a private part. Its *twin* has the same record, and a private part that is
drawn again. Whatever a sample knows, it knows no more about its twin than the record does.
-/

noncomputable section
namespace EvaluationWithoutOT
variable {α β ι Z U : Type}

/-- A bound that holds given each value of `X` holds outright. -/
theorem pr_le_of_fibers (μ : Law α) (X : α → β) {B : α → Prop} {η : ℝ} (nonneg : 0 ≤ η)
    (h : ∀ a, B a → (μ.pr fun b => X b = X a ∧ B b) ≤ η * μ.pr (X · = X a)) : μ.pr B ≤ η := by
  rw [← μ.map_bind_cond X, Law.pr_bind]
  refine Law.ex_le_const_support _ fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := Law.mem_support_map.1 hx
  have pos := Law.pr_fiber_pos X ha
  rw [Law.pr_cond pos, div_le_iff₀ pos]
  by_cases some : ∃ b, X b = X a ∧ B b
  · obtain ⟨b, e, hb⟩ := some
    exact e ▸ h b hb
  · exact (Law.pr_eq_zero _ (not_exists.1 some)).trans_le (mul_nonneg nonneg pos.le)

/-- Two events may be compared by an injection from one to the other that does not lower any mass. -/
theorem pr_le_of_injective (μ : Law α) {E E' : α → Prop} {f : α → α} (inj : Function.Injective f)
    (h : ∀ a ∈ μ.support, E a → μ.mass a ≤ μ.mass (f a) ∧ E' (f a)) : μ.pr E ≤ μ.pr E' := by
  classical
  calc μ.pr E ≤ ∑ a ∈ μ.support.filter E, μ.mass (f a) := by
        rw [μ.pr_eq_sum_support]
        exact Finset.sum_le_sum fun a ha => (h a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2).1
    _ = μ.pr (· ∈ (μ.support.filter E).image f) := by rw [μ.pr_mem, Finset.sum_image fun _ _ _ _ e => inj e]
    _ ≤ _ := μ.pr_mono fun b hb => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
        exact (h a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2).2

/-- In any family of events, one is the likeliest. -/
theorem exists_likeliest [Nonempty ι] (μ : Law α) (E : ι → α → Prop) : ∃ i, ∀ j, μ.pr (E j) ≤ μ.pr (E i) := by
  classical
  have mem (i : ι) : μ.support.filter (E i) ∈ μ.support.powerset.filter fun s => ∃ i, s = μ.support.filter (E i) :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset ..), i, rfl⟩
  obtain ⟨s, hs, most⟩ := Finset.exists_max_image _ (fun s => ∑ a ∈ s, μ.mass a) ⟨_, mem Classical.ofNonempty⟩
  obtain ⟨i, rfl⟩ := (Finset.mem_filter.1 hs).2
  exact ⟨i, fun j => by simpa only [μ.pr_eq_sum_support] using most _ (mem j)⟩

/-- Two samples with the same first component, which are independent given it. -/
def twins (ρ : Law (Z × U)) : Law ((Z × U) × (Z × U)) :=
  (ρ.map Prod.fst).bind fun z => (ρ.cond (·.1 = z)).prod (ρ.cond (·.1 = z))

variable (ρ : Law (Z × U))

theorem ex_pr_cond (E : Z × U → Prop) : ((ρ.map Prod.fst).ex fun z => (ρ.cond (·.1 = z)).pr E) = ρ.pr E := by
  rw [← Law.pr_bind, Law.map_bind_cond]

theorem mem_fiber {ρ : Law (Z × U)} {z : Z} {x : Z × U} (hz : z ∈ (ρ.map Prod.fst).support)
    (hx : x ∈ (ρ.cond (·.1 = z)).support) : x ∈ ρ.support ∧ x.1 = z := by
  obtain ⟨y, hy, rfl⟩ := Law.mem_support_map.1 hz
  exact (Law.mem_support_cond (Law.pr_fiber_pos Prod.fst hy)).1 hx

theorem twins_mem {ρ : Law (Z × U)} {u} (h : u ∈ (twins ρ).support) : u.1 ∈ ρ.support ∧ u.2 ∈ ρ.support := by
  obtain ⟨z, hz, h⟩ := Law.mem_support_bind.1 h
  exact (Law.mem_support_prod.1 h).imp (mem_fiber hz · |>.1) (mem_fiber hz · |>.1)

theorem twins_same_record {ρ : Law (Z × U)} {u} (h : u ∈ (twins ρ).support) : u.1.1 = u.2.1 := by
  obtain ⟨z, hz, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨left, right⟩ := Law.mem_support_prod.1 h
  exact (mem_fiber hz left).2.trans (mem_fiber hz right).2.symm

theorem twins_pr_swap (E : Z × U → Z × U → Prop) :
    ((twins ρ).pr fun u => E u.2 u.1) = (twins ρ).pr fun u => E u.1 u.2 := by
  rw [twins, Law.pr_bind, Law.pr_bind]
  exact Law.ex_congr _ fun z => by rw [Law.pr_prod, Law.pr_prod']

theorem twins_pr_fst (E : Z × U → Prop) : ((twins ρ).pr fun u => E u.1) = ρ.pr E := by
  rw [twins, Law.pr_bind, ← ex_pr_cond ρ E]
  exact Law.ex_congr _ fun z => by rw [← Law.pr_map _ Prod.fst E, Law.prod_map_fst]

theorem twins_mass (z : Z) : ∃ c, ∀ u v, (twins ρ).mass ((z, u), (z, v)) = ρ.mass (z, u) * ρ.mass (z, v) * c := by
  classical
  refine ⟨(ρ.map Prod.fst).ex fun z' => if z = z' then (ρ.pr (·.1 = z'))⁻¹ ^ 2 else 0, fun u v => ?_⟩
  rw [twins, Law.mass_bind, ← Law.ex_const_mul]
  refine Law.ex_congr_support _ fun z' hz => ?_
  obtain ⟨y, hy, rfl⟩ := Law.mem_support_map.1 hz
  rw [Law.mass_prod, Law.mass_cond (Law.pr_fiber_pos Prod.fst hy), Law.mass_cond (Law.pr_fiber_pos Prod.fst hy)]
  dsimp only
  split_ifs <;> ring

/-- If the public cannot name an item that hits a sample, then neither can its twin, in `k` tries. -/
theorem twins_pr_hit_le [Nonempty ι] {k : ℕ} {ε : ℝ} {f : Z × U → Set ι} (few : ∀ x ∈ ρ.support, Few (f x) k)
    {Hit : Z × U → ι → Prop} (light : ∀ rule : Z → ι, (ρ.pr fun y => Hit y (rule y.1)) ≤ ε) :
    ((twins ρ).pr fun u => ∃ e ∈ f u.1, Hit u.2 e) ≤ k * ε := by
  choose rule best using fun z => exists_likeliest (ρ.cond (·.1 = z)) fun e y => Hit y e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (light rule) k.cast_nonneg)
  rw [twins, Law.pr_bind, ← ex_pr_cond ρ fun y => Hit y (rule y.1), ← Law.ex_const_mul]
  refine Law.ex_mono_support _ fun z hz => ?_
  rw [Law.pr_prod]
  refine Law.ex_le_const_support _ fun x hx => ?_
  exact (few x (mem_fiber hz hx).1).pr_le _ (Law.pr_nonneg ..) fun e _ => (best z e).trans
    (Law.pr_mono_support _ fun y hy h => by rwa [(mem_fiber hz hy).2])

end EvaluationWithoutOT
