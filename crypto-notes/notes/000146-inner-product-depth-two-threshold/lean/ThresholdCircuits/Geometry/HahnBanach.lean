import ThresholdCircuits.Geometry.Game

/-!
# A Hahn–Banach theorem for games

A minimal subadditive function that resists a game is additive. This is the paper's lemma on minimal upper functionals,
written additively. The usual theorem does not give it, because the functions that resist are not a convex set.
-/

noncomputable section

namespace ThresholdCircuits.Geometry.Game

open Filter Topology

variable {M ι : Type} [AddCommMonoid M] {G : Game M} {p : M → ℝ}

/-- An upper functional: a subadditive function that resists the game. -/
structure IsUpper (G : Game M) (p : M → ℝ) : Prop extends IsGauge p where
  resists : G.Resists p

private theorem iInf_le_of_nonneg {f : ι → ℝ} (nonneg : ∀ i, 0 ≤ f i) (i : ι) : ⨅ i, f i ≤ f i :=
  ciInf_le ⟨0, Set.forall_mem_range.2 nonneg⟩ i

theorem isUpper_iInf [Nonempty ι] {f : ι → M → ℝ} (resists : ∀ i, G.Resists (f i)) (nonneg : ∀ i σ, 0 ≤ f i σ)
    (zero : ∀ i, f i 0 = 0) (add : ∀ i j, ∃ k, ∀ σ τ, f k (σ + τ) ≤ f i σ + f j τ) :
    G.IsUpper fun σ => ⨅ i, f i σ where
  zero := by simp [zero]
  nonneg σ := le_ciInf (nonneg · σ)
  add_le σ τ := le_ciInf_add_ciInf fun i j => by
    obtain ⟨k, hk⟩ := add i j
    linarith [hk σ τ, iInf_le_of_nonneg (nonneg · (σ + τ)) k]
  resists := resists_iInf resists nonneg fun i j =>
    let ⟨k, hk⟩ := add i j
    ⟨k, fun σ => by simpa [zero] using hk σ 0, fun τ => by simpa [zero] using hk 0 τ⟩

/-- `p` is additive on the submonoid `A`. -/
def AdditiveOn (p : M → ℝ) (A : AddSubmonoid M) : Prop := ∀ σ ∈ A, ∀ τ ∈ A, p (σ + τ) = p σ + p τ

theorem additiveOn_multiples {σ : M} (h : ∀ n : ℕ, p (n • σ) = n * p σ) : AdditiveOn p (.multiples σ) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  simp only [← add_nsmul, h, Nat.cast_add, add_mul]

/-- Measure a position by how much it adds to a large position in `A`. -/
theorem IsUpper.localize (h : G.IsUpper p) {A : AddSubmonoid M} (hA : AdditiveOn p A) :
    ∃ q ≤ p, G.IsUpper q ∧ ∀ τ, ∀ σ ∈ A, q τ + p σ ≤ q (τ + σ) := by
  have nonneg (σ : A) (τ : M) : 0 ≤ p (τ + σ) - p σ := sub_nonneg.2 (add_comm σ.1 τ ▸ h.resists.le_add σ τ)
  refine ⟨fun τ => ⨅ σ : A, p (τ + σ) - p σ, fun τ => ?_, isUpper_iInf (fun σ τ B red => ?_) nonneg (by simp) ?_, ?_⟩
  · simpa [h.zero] using iInf_le_of_nonneg (nonneg · τ) 0
  · obtain ⟨_, ⟨β, hβ, rfl⟩, le⟩ := h.resists _ _ (G.add σ red)
    exact ⟨β, hβ, sub_le_sub_right le _⟩
  · refine fun σ σ' => ⟨σ + σ', fun τ τ' => ?_⟩
    rw [A.coe_add, add_add_add_comm, hA σ σ.2 σ' σ'.2]
    linarith [h.add_le (τ + σ) (τ' + σ')]
  · refine fun τ σ hσ => le_ciInf fun σ' => ?_
    have := iInf_le_of_nonneg (nonneg · τ) ⟨σ + σ', add_mem hσ σ'.2⟩
    dsimp only at this ⊢
    rw [hA σ hσ σ' σ'.2, ← add_assoc] at this
    linarith

/-- **Hahn–Banach for games.** Below an upper functional there is an additive one, with the same values on `A`. -/
theorem IsUpper.exists_additive (h : G.IsUpper p) {A : AddSubmonoid M} (hA : AdditiveOn p A) :
    ∃ φ : M →+ ℝ, G.Resists φ ∧ (∀ σ, φ σ ≤ p σ) ∧ ∀ σ ∈ A, φ σ = p σ := by
  let family : Set (M → ℝ) := {q | G.IsUpper q ∧ ∀ τ, ∀ σ ∈ A, q τ + p σ ≤ q (τ + σ)}
  have chains (c : Set (M → ℝ)) (sub : c ⊆ family) (chain : IsChain (· ≥ ·) c) (f) (hf : f ∈ c) :
      ∃ q ∈ family, ∀ g ∈ c, q ≤ g := by
    have : Nonempty c := ⟨⟨f, hf⟩⟩
    have up (g : c) := (sub g.2).1
    have le (g : c) (σ : M) := iInf_le_of_nonneg (fun g => (up g).nonneg σ) g
    refine ⟨fun σ => ⨅ g : c, g.1 σ, ⟨isUpper_iInf (up · |>.resists) (up · |>.nonneg) (up · |>.zero) fun f g => ?_,
      fun τ σ hσ => le_ciInf fun g => ?_⟩, fun g hg => le ⟨g, hg⟩⟩
    · rcases chain.total f.2 g.2 with gf | fg
      · exact ⟨g, fun σ τ => by linarith [(up g).add_le σ τ, gf σ]⟩
      · exact ⟨f, fun σ τ => by linarith [(up f).add_le σ τ, fg τ]⟩
    · linarith [(sub g.2).2 τ σ hσ, le g τ]
  obtain ⟨q₀, below, mem⟩ := h.localize hA
  obtain ⟨q, le, ⟨upper, keeps⟩, minimal⟩ : ∃ q ≤ q₀, q ∈ family ∧ ∀ q' ∈ family, q' ≤ q → q ≤ q' :=
    zorn_le_nonempty₀ (α := (M → ℝ)ᵒᵈ) family chains q₀ mem
  replace le := le.trans below
  have exact (τ σ : M) (hσ : σ ∈ A) : q (τ + σ) = q τ + p σ :=
    le_antisymm (by linarith [upper.add_le τ σ, le σ]) (keeps τ σ hσ)
  have same (σ : M) (hσ : σ ∈ A) : q σ = p σ := by simpa [upper.zero] using exact 0 σ hσ
  -- By minimality, `q` is its own cost per copy.
  obtain ⟨q', lim⟩ := upper.exists_stableLimit
  obtain rfl : q = q' := by
    refine le_antisymm (minimal q' ⟨⟨lim.isGauge upper.1, upper.resists.stableLimit upper.1 lim⟩, fun τ σ hσ => ?_⟩
      (lim.le upper.1)) (lim.le upper.1)
    have many (n : ℕ) (τ : M) : q (τ + n • σ) = q τ + n * p σ := by
      induction n with
      | zero => simp
      | succ n ih => rw [succ_nsmul, ← add_assoc, exact _ σ hσ, ih, Nat.cast_succ]; ring
    exact lim.ge fun n => by linarith [nsmul_add τ σ n ▸ many n (n • τ), lim.nsmul n τ, lim.le upper.1 (n • τ)]
  -- By minimality again, it does not change when it is localized at `A` and the multiples of `τ'`.
  have additive (τ τ' : M) : q (τ + τ') = q τ + q τ' := by
    obtain ⟨q', le', upper', keeps'⟩ := upper.localize (A := .multiples τ' ⊔ A) <| by
      simp only [AdditiveOn, AddSubmonoid.mem_sup]
      rintro _ ⟨_, ⟨m, rfl⟩, σ, hσ, rfl⟩ _ ⟨_, ⟨n, rfl⟩, σ', hσ', rfl⟩
      rw [add_add_add_comm, exact _ _ (add_mem hσ hσ'), exact _ σ hσ, exact _ σ' hσ', hA σ hσ σ' hσ']
      simp only [← add_nsmul, lim.nsmul, Nat.cast_add]
      ring
    have ge := minimal q' ⟨upper', fun x σ hσ => same σ hσ ▸ keeps' x σ (AddSubmonoid.mem_sup_right hσ)⟩ le'
    linarith [upper.add_le τ τ', keeps' τ τ' (AddSubmonoid.mem_sup_left ⟨1, one_nsmul τ'⟩), ge τ, le' (τ + τ')]
  exact ⟨⟨⟨q, upper.zero⟩, additive⟩, upper.resists, le, same⟩

end ThresholdCircuits.Geometry.Game
