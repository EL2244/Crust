import ThresholdCircuits.Geometry.Stable

/-!
# Games, and the functions that they cannot decrease

A game has positions that can be added, and moves whose outcome an adversary chooses. A function *resists* the game if
in every move the adversary can keep it from decreasing. This property passes to limits, and from a subadditive function
to its cost per copy.
-/

namespace ThresholdCircuits.Geometry

open Filter Topology Finset Pointwise

/-- `Reduces σ B`: from the position `σ` the player can force a position in `B`. -/
structure Game (M : Type) [AddCommMonoid M] where
  Reduces : M → Set M → Prop
  finite {σ B} : Reduces σ B → ∃ B' ⊆ B, B'.Finite ∧ Reduces σ B'
  pad {σ B} (τ : M) : σ + τ ∈ B → Reduces σ B
  add {σ B} (τ : M) : Reduces σ B → Reduces (σ + τ) ((· + τ) '' B)
  trans {σ B B'} : Reduces σ B → (∀ β ∈ B, Reduces β B') → Reduces σ B'

namespace Game

variable {M ι : Type} [AddCommMonoid M] (G : Game M) {σ τ : M} {B B' C : Set M} {p q : M → ℝ}

theorem of_mem (h : σ ∈ B) : G.Reduces σ B := G.pad 0 (by rwa [add_zero])

theorem mono (h : G.Reduces σ B) (sub : B ⊆ B') : G.Reduces σ B' := G.trans h fun _ hβ => G.of_mem (sub hβ)

theorem both (h : G.Reduces σ B) (h' : G.Reduces τ B') (sum : ∀ β ∈ B, ∀ β' ∈ B', β + β' ∈ C) :
    G.Reduces (σ + τ) C := by
  refine G.trans (G.add τ h) ?_
  rintro _ ⟨β, hβ, rfl⟩
  show G.Reduces (β + τ) C
  rw [add_comm]
  refine G.mono (G.add β h') ?_
  rintro _ ⟨β', hβ', rfl⟩
  exact (add_comm β β' ▸ sum β hβ β' hβ' :)

/-- Every move has an outcome in which `p` does not decrease. -/
def Resists (p : M → ℝ) : Prop := ∀ σ B, G.Reduces σ B → ∃ β ∈ B, p σ ≤ p β

variable {G}

theorem Resists.le_add (h : G.Resists p) (σ τ : M) : p σ ≤ p (σ + τ) := by
  obtain ⟨_, rfl, le⟩ := h σ {σ + τ} (G.pad τ rfl)
  exact le

theorem resists_of_finite (h : ∀ σ B, G.Reduces σ B → B.Finite → ¬∀ β ∈ B, p β < p σ) : G.Resists p := by
  intro σ B red
  obtain ⟨B', sub, fin, red'⟩ := G.finite red
  by_contra no
  exact h σ B' red' fin fun β hβ => not_le.1 fun le => no ⟨β, sub hβ, le⟩

theorem resists_of_tendsto {l : Filter ι} [l.NeBot] {f : ι → M → ℝ} (h : ∀ᶠ i in l, G.Resists (f i))
    (lim : ∀ σ, Tendsto (f · σ) l (𝓝 (p σ))) : G.Resists p := by
  refine resists_of_finite fun σ B red fin lt => ?_
  obtain ⟨i, hi, lt'⟩ :=
    (h.and ((eventually_all_finite fin).2 fun β hβ => (lim β).eventually_lt (lim σ) (lt β hβ))).exists
  obtain ⟨β, hβ, le⟩ := hi σ B red
  exact not_lt.2 le (lt' β hβ)

theorem resists_iInf [Nonempty ι] {f : ι → M → ℝ} (h : ∀ i, G.Resists (f i)) (nonneg : ∀ i σ, 0 ≤ f i σ)
    (directed : Directed (· ≥ ·) f) : G.Resists fun σ => ⨅ i, f i σ := by
  refine resists_of_finite fun σ B red fin lt => ?_
  choose! i hi using fun β hβ => exists_lt_of_ciInf_lt (lt β hβ)
  obtain ⟨k, below⟩ := directed.finite_set_le (fin.image i)
  obtain ⟨β, hβ, le⟩ := h k σ B red
  linarith [ciInf_le ⟨0, Set.forall_mem_range.2 (nonneg · σ)⟩ k, below _ ⟨β, hβ, rfl⟩ β, hi β hβ]

/-- A move made on each of `n` copies. -/
theorem nsmul (h : G.Reduces σ B) (n : ℕ) : G.Reduces (n • σ) (n • B) := by
  induction n with
  | zero => exact G.of_mem (by simp)
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact G.both ih h fun _ hβ _ => Set.add_mem_add hβ

/-- The cost per copy resists too: sort the outcomes of many copies of a move by their kind. -/
theorem Resists.stableLimit (h : G.Resists p) (gauge : IsGauge p) (lim : IsStableLimit p q) : G.Resists q := by
  classical
  refine resists_of_finite fun σ B red fin lt => ?_
  lift B to Finset M using fin
  obtain ⟨c, hc, above⟩ := (B.eventually_all.2 fun β hβ => eventually_gt_nhds (lt β hβ)).exists_lt
  choose! C line using fun β hβ => lim.exists_line gauge (above β hβ)
  obtain ⟨n, large⟩ := exists_lt_nsmul (sub_pos.2 hc) (∑ β ∈ B, C β)
  obtain ⟨_, outcome, le⟩ := h _ _ (nsmul red n)
  obtain ⟨f, mem, rfl⟩ := Set.mem_nsmul_iff_sum.1 outcome
  have : p (∑ i, f i) ≤ n * c + ∑ β ∈ B, C β :=
    calc p (∑ i, f i) = p (∑ β ∈ B, #{i | f i = β} • β) := by
          simp only [← sum_const, sum_fiberwise_of_maps_to' (fun i _ => mem i) fun β => β]
      _ ≤ ∑ β ∈ B, (#{i | f i = β} * c + C β) :=
          (le_sum_of_subadditive p gauge.zero.le gauge.add_le ..).trans (sum_le_sum fun β hβ => line β hβ _)
      _ = _ := by
          rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun i _ => mem i, card_fin]
  linarith [lim.nsmul n σ, lim.le gauge (n • σ), nsmul_eq_mul n (q σ - c)]

end Game

end ThresholdCircuits.Geometry
