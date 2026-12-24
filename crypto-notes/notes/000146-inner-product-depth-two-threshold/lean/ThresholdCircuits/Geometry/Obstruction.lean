import ThresholdCircuits.Geometry.Duality
import ThresholdCircuits.Geometry.EightPoint
import ThresholdCircuits.Reductions.Loads

/-!
# Obstructions

An obstruction is a way to measure distance in which no reduction makes every outcome shorter. The paper also calls it a
`*`-metric. The rules of a system make it a pseudometric that satisfies the eight-point inequality.
-/

noncomputable section

namespace ThresholdCircuits

open Filter Topology Geometry

variable {V V' ι : Type} {S : System} {ρ : V → V → ℝ}

/-- Length, as an additive function of the load. -/
def lenHom (ρ : V → V → ℝ) : Load V →+ ℝ := ⟨⟨len ρ, rfl⟩, len_add ρ⟩

@[simp] theorem lenHom_apply (σ : Load V) : lenHom ρ σ = len ρ σ := rfl

theorem exists_eq_lenHom (φ : Load V →+ ℝ) : ∃ ρ, φ = lenHom ρ :=
  ⟨fun u v => φ {(u, v)}, Multiset.addHom_ext fun e => by simp⟩

namespace System

/-- The reductions on a fixed set of points, as a game. -/
def game (S : System) (V : Type) : Game (Load V) where
  Reduces := S.Reduces
  finite := S.finite
  pad _ := S.pad (Multiset.le_add_right ..)
  add := S.add
  trans := S.trans

/-- Every reduction has an outcome that is at least as long as its start, in the distance `ρ`. -/
def IsObstruction (S : System) (ρ : V → V → ℝ) : Prop := ∀ σ B, S.Reduces σ B → ∃ β ∈ B, len ρ σ ≤ len ρ β

/-- **A reduction exists unless an obstruction forbids it.** -/
theorem duality {A : ℝ → Set (Load V)} (cost : (S.game V).IsCost A) {σ : Load V} {t : ℝ}
    (h : ∀ ρ, S.IsObstruction ρ → (∀ s, 0 ≤ s → ∀ β ∈ A s, len ρ β ≤ s) → len ρ σ < t) :
    ∃ r ≥ 1, S.Reduces (r • σ) (A ((r : ℕ) * t)) :=
  cost.duality fun φ => by
    obtain ⟨ρ, rfl⟩ := exists_eq_lenHom φ
    exact h ρ

namespace IsObstruction

theorem comp (h : S.IsObstruction ρ) (π : V' → V) : S.IsObstruction fun u v => ρ (π u) (π v) := by
  intro σ B red
  obtain ⟨_, ⟨β, hβ, rfl⟩, le⟩ :=
    h _ (ThresholdCircuits.push π '' B) (S.push π red fun β hβ => ⟨π, fun _ _ => ⟨rfl, rfl⟩, β, hβ, rfl⟩)
  exact ⟨β, hβ, by simpa only [len_push] using le⟩

theorem const_mul (h : S.IsObstruction ρ) {t : ℝ} (ht : 0 ≤ t) : S.IsObstruction fun u v => t * ρ u v := by
  intro σ B red
  obtain ⟨β, hβ, le⟩ := h σ B red
  exact ⟨β, hβ, by simpa only [len_const_mul] using mul_le_mul_of_nonneg_left le ht⟩

theorem of_tendsto {l : Filter ι} [l.NeBot] {f : ι → V → V → ℝ} (h : ∀ᶠ i in l, S.IsObstruction (f i))
    (lim : ∀ u v, Tendsto (f · u v) l (𝓝 (ρ u v))) : S.IsObstruction ρ :=
  Game.resists_of_tendsto (G := S.game V) (f := fun i => len (f i)) h fun σ =>
    tendsto_multiset_sum σ fun e _ => lim e.1 e.2

theorem len_le (h : S.IsObstruction ρ) {σ β : Load V} (red : S.Reduces σ {β}) : len ρ σ ≤ len ρ β := by
  obtain ⟨_, rfl, le⟩ := h σ _ red
  exact le

/-- Wires can be subdivided, so an obstruction obeys the triangle inequality. -/
theorem metric (h : S.IsObstruction ρ) : IsPseudometric ρ where
  self u := le_antisymm (by simpa using h.len_le (S.loop u))
    (by simpa using h.len_le (S.pad (Multiset.zero_le {(u, u)}) (Set.mem_singleton _)))
  le_add u v w := by simpa using h.len_le (S.subdivide u v w)

/-- For some summand of the crossing identity, neither drawing is shorter than the two wires. -/
theorem savings_le (h : S.IsObstruction ρ) (a b c d o o' w w' : V) : ∃ C, ∀ n₁ n₂ : ℕ,
    n₁ * saving ρ a c o o' w w' + n₂ * saving ρ b d o o' w' w ≤
      √(2 * (n₁ ^ 2 + n₂ ^ 2)) * √(ρ o o' ^ 2 + ρ w w' ^ 2) + C := by
  refine ⟨4 * √(ρ o o' ^ 2 + ρ w w' ^ 2) + (ρ a o + ρ c o' + ρ a w + ρ c w') + (ρ b o + ρ d o' + ρ b w' + ρ d w),
    fun n₁ n₂ => le_of_not_gt fun gt => ?_⟩
  obtain ⟨β, lt, le⟩ := h _ {β | len ρ β < len ρ (n₁ • {(a, c)} + n₂ • {(b, d)})}
    (S.crossing n₁ n₂ a b c d o o' w w' fun r r' small => by
      have cauchy := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ ![r, r'] ![ρ o o', ρ w w']
      simp only [Fin.sum_univ_two, Matrix.cons_val] at cauchy
      have := mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg (ρ o o' ^ 2 + ρ w w' ^ 2))
      refine or_iff_not_imp_left.2 fun (long : ¬len ρ _ < _) => (?_ : len ρ _ < _)
      simp only [merged, len_add, len_nsmul, Multiset.insert_eq_cons, len_cons, len_singleton, Nat.cast_succ,
        not_lt] at long ⊢
      simp only [saving] at gt
      linarith)
  exact not_lt.2 le lt

/-- The crossing identity for very wide wires. -/
theorem eightPoint (h : S.IsObstruction ρ) : IsEightPoint ρ := by
  refine ⟨h.metric, fun a b c d o o' w w' p q hp hq => ?_⟩
  obtain ⟨C, hC⟩ := h.savings_le a b c d o o' w w'
  have square := Real.sq_sqrt (show 0 ≤ ρ o o' ^ 2 + ρ w w' ^ 2 by positivity)
  have nonneg := Real.sqrt_nonneg (ρ o o' ^ 2 + ρ w w' ^ 2)
  generalize saving ρ a c o o' w w' = α, saving ρ b d o o' w' w = β, √(ρ o o' ^ 2 + ρ w w' ^ 2) = s at *
  have square' := Real.sq_sqrt (show 0 ≤ 2 * (p ^ 2 + q ^ 2) by positivity)
  suffices p * α + q * β ≤ √(2 * (p ^ 2 + q ^ 2)) * s by linarith [sq_nonneg (√(2 * (p ^ 2 + q ^ 2)) - s)]
  refine le_of_not_gt fun gt => ?_
  -- Scale `p` and `q` until rounding and the constant are negligible.
  obtain ⟨N, hN⟩ := exists_nat_gt ((C + |α| + |β|) / (p * α + q * β - √(2 * (p ^ 2 + q ^ 2)) * s))
  rw [div_lt_iff₀ (sub_pos.2 gt)] at hN
  have rounded {p : ℝ} (hp : 0 ≤ p) (α : ℝ) : ∃ n : ℕ, (n : ℝ) ^ 2 ≤ (N * p) ^ 2 ∧ (N * p - n) * α ≤ |α| := by
    have le := Nat.floor_le (mul_nonneg N.cast_nonneg hp)
    refine ⟨⌊N * p⌋₊, pow_le_pow_left₀ (Nat.cast_nonneg _) le 2, ?_⟩
    exact (mul_le_mul_of_nonneg_left (le_abs_self α) (sub_nonneg.2 le)).trans
      (mul_le_of_le_one_left (abs_nonneg α) (by linarith [Nat.lt_floor_add_one (N * p)]))
  obtain ⟨n₁, le₁, near₁⟩ := rounded hp α
  obtain ⟨n₂, le₂, near₂⟩ := rounded hq β
  have : √(2 * ((n₁ : ℝ) ^ 2 + n₂ ^ 2)) ≤ N * √(2 * (p ^ 2 + q ^ 2)) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, square']; linarith⟩
  linarith [hC n₁ n₂, mul_le_mul_of_nonneg_right this nonneg]

end IsObstruction

end System

end ThresholdCircuits
