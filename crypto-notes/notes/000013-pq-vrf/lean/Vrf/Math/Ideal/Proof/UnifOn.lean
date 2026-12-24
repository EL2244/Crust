import Common.Tools.Mean
/-! # The uniform law on a finite set, and its fibres -/
noncomputable section
namespace Vrf.Ideal
open Common Classical Finset
open scoped ENNReal
variable {β Ω : Type} [Fintype β] [Nonempty β] [Fintype Ω] [Nonempty Ω]

/-- Uniform on `S`, or on the whole type where `S` is empty. -/
def unifOn (S : Finset β) : PMF β := if h : S.Nonempty then PMF.uniformOfFinset S h else unif β

theorem mean_unifOn {S : Finset β} (h : S.Nonempty) (g : β → ℝ≥0∞) : mean (unifOn S) g = (∑ a ∈ S, g a) / S.card := by
  rw [unifOn, dif_pos h, mean, tsum_eq_sum (s := S) fun a ha => by simp [PMF.uniformOfFinset_apply, ha],
    div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun a ha => by rw [PMF.uniformOfFinset_apply, if_pos ha, mul_comm]
theorem mem_unifOn {S : Finset β} (h : S.Nonempty) {a : β} : a ∈ (unifOn S).support ↔ a ∈ S := by
  rw [unifOn, dif_pos h, PMF.mem_support_uniformOfFinset_iff]
theorem unifOn_univ : unifOn (univ : Finset β) = unif β := by rw [unifOn, dif_pos univ_nonempty]; rfl
theorem unifOn_singleton (a : β) : unifOn {a} = .pure a :=
  ext_mean fun g => by rw [mean_unifOn (singleton_nonempty a)]; simp
theorem unifOn_apply {S : Finset β} (h : S.Nonempty) (a : β) :
    unifOn S a = if a ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := by
  rw [unifOn, dif_pos h, PMF.uniformOfFinset_apply]
/-- An event with at most `m` points in a set of at least `d` points. -/
theorem mean_unifOn_ind_le {S : Finset β} (h : S.Nonempty) (E : β → Prop) {m d : ℕ} {X : Finset β} (hX : ∀ a ∈ S, E a → a ∈ X)
    (hm : X.card ≤ m) (hd : d ≤ S.card) : mean (unifOn S) (fun a => ind (E a)) ≤ (m : ℝ≥0∞) / d := by
  rw [mean_unifOn h]
  refine ENNReal.div_le_div ?_ (Nat.cast_le.2 hd)
  unfold ind
  rw [sum_boole]; exact Nat.cast_le.2 ((card_le_card fun a ha => hX a (mem_filter.1 ha).1 (mem_filter.1 ha).2).trans hm)

/-- If the fibres of `f` above `S` have one size, draw the value first and the point in its fibre. -/
theorem mean_unifOn_fibres {C : Finset Ω} (hC : C.Nonempty) (f : Ω → β) {S : Finset β} (hS : ∀ ω ∈ C, f ω ∈ S)
    (he : ∀ b ∈ S, ∀ b' ∈ S, (C.filter (f · = b)).card = (C.filter (f · = b')).card) (φ : β → Ω → ℝ≥0∞) :
    mean (unifOn C) (fun ω => φ (f ω) ω) = mean (unifOn S) fun b => mean (unifOn (C.filter (f · = b))) (φ b) := by
  obtain ⟨ω₀, h₀⟩ := hC
  have hm : ∀ b ∈ S, (C.filter (f · = b)).card = (C.filter (f · = f ω₀)).card := fun b hb => he b hb _ (hS _ h₀)
  have pos : 0 < (C.filter (f · = f ω₀)).card := card_pos.2 ⟨ω₀, by simp [h₀]⟩
  generalize (C.filter (f · = f ω₀)).card = m at hm pos
  have hc : C.card = S.card * m := by
    rw [card_eq_sum_card_fiberwise (t := S) (f := f) fun ω h => hS ω h, sum_congr rfl hm]; simp
  have e : ∀ b ∈ S, mean (unifOn (C.filter (f · = b))) (φ b) = (∑ ω ∈ C.filter (f · = b), φ (f ω) ω) * (m : ℝ≥0∞)⁻¹ :=
    fun b hb => by
      rw [mean_unifOn (card_pos.1 ((hm b hb).symm ▸ pos)), hm b hb, div_eq_mul_inv]
      congr 1
      exact sum_congr rfl fun ω h => by rw [(mem_filter.1 h).2]
  rw [mean_unifOn ⟨ω₀, h₀⟩, mean_unifOn ⟨_, hS _ h₀⟩, hc, sum_congr rfl e, ← sum_mul, sum_fiberwise_of_maps_to hS,
    Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)), mul_assoc, mul_comm (m : ℝ≥0∞)⁻¹]
omit [Fintype β] [Nonempty β] [Fintype Ω] [Nonempty Ω] in
theorem fibre_nonempty {C : Finset Ω} (hC : C.Nonempty) (f : Ω → β) {S : Finset β} (hS : ∀ ω ∈ C, f ω ∈ S)
    (he : ∀ b ∈ S, ∀ b' ∈ S, (C.filter (f · = b)).card = (C.filter (f · = b')).card) {b : β} (hb : b ∈ S) :
    (C.filter (f · = b)).Nonempty := by
  obtain ⟨ω₀, h₀⟩ := hC
  rw [← card_pos, he b hb _ (hS _ h₀)]
  exact card_pos.2 ⟨ω₀, by simp [h₀]⟩
end Vrf.Ideal
