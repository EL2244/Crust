import ThresholdCircuits.Explicit.Composition

/-!
# Finitely many reductions can share their rounds

Different parts of a large network need different reductions, and their expansions can be multiplied only if they have
the same rounds. So each reduction gets rounds of its own, and does nothing in those of the others.
-/

noncomputable section

namespace ThresholdCircuits

open Filter Finset Shared Counters

variable {V : Type} {S : Finset V} {σ : Load V} {B : Finset (Load V × ℕ)} {γ : ℝ} {R : Rounds} {b b' : Budget} {K N : ℕ}

/-- One budget for all widths up to the square. -/
theorem Budget.exists_square (b : Budget) :
    ∃ b' : Budget, ∀ N, ∀ x ≤ N * N, b.size x ≤ b'.size N ∧ b.degree x ≤ b'.degree N := by
  obtain ⟨c, hc⟩ := b.size_le
  obtain ⟨d, hd⟩ := b.degree_le
  refine ⟨⟨0, fun N => 2 ^ (Nat.log 2 (N * N) ^ c + c), fun N => (N * N) ^ d + d, by fun_prop, by fun_prop⟩,
    fun N x hx => ⟨(hc x).trans (Nat.pow_le_pow_right two_pos ?_), (hd x).trans ?_⟩⟩
  · exact Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.log_mono_right hx) c) c
  · exact Nat.add_le_add_right (Nat.pow_le_pow_left hx d) d

/-- Finitely many budgets have a common bound. -/
theorem exists_common_budget {α : Type} (I : Finset α) (b : α → Budget) :
    ∃ b' : Budget, ∀ a ∈ I, ∀ K N, (b a).cost K N ≤ b'.cost K N := by
  induction I using Finset.cons_induction with
  | empty => exact ⟨⟨0, _, _, .const 0, .const 0⟩, by simp⟩
  | cons a I _ ih =>
    obtain ⟨b', ih⟩ := ih
    exact ⟨(b a).add b', (forall_mem_cons ..).2
      ⟨fun _ _ => Budget.le_add_right, fun a ha K N => (ih a ha K N).trans Budget.le_add_left⟩⟩

theorem IsScheme.mono_budget (h : IsScheme S σ B γ R b K N) (hb : b.cost K N ≤ b'.cost K N) :
    IsScheme S σ B γ R b' K N :=
  fun W _ ends e => (h W ends e).mono le_rfl hb.2.1 fun _ _ ⟨hκ, o, ho, net, ex⟩ =>
    ⟨hκ.mono hb.2.1, o, ho, net.mono subset_rfl le_rfl hb, ex⟩

/-- A scheme can wait for the rounds `R₀` before it starts. -/
theorem IsScheme.after (h : IsScheme S σ B γ R b K N) (R₀ : Rounds) : IsScheme S σ B γ (R₀.append R) b K N := by
  intro W _ ends e
  have wait : ExpandsInto R₀.count (wireTensor W) 1 1 fun κ G => κ = 0 ∧ G = wireTensor W :=
    .refl (fun x => by unfold wireTensor; split_ifs <;> simp) ⟨rfl, rfl⟩
  refine (wait.bind (ℓ := 0) le_rfl ?_).mono le_rfl (one_mul _).le fun _ _ => id
  rintro _ _ ⟨rfl, rfl⟩
  exact (h W ends e).mono le_rfl le_rfl fun κ G ⟨hκ, o, ho, net, ex⟩ =>
    ⟨bounded_zero.append (hκ.add (bounded_only (B := 0) (by simp))), o, ho, net, by simpa using ex⟩

/-- A scheme can wait for further rounds after it has finished, if their prices are low enough. -/
theorem exists_before (h : ∀ᶠ p in wide, IsScheme S σ B γ R b p.1 p.2) (hγ : 0 < γ) :
    ∃ b', ∀ᶠ a : ℕ in atTop, ∀ R₁ : Rounds, R₁.total ≤ γ / (a + 1) →
      ∀ᶠ p in wide, IsScheme S σ B (2 * γ) (R.append R₁) b' p.1 p.2 := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ o ∈ B, o.1.card ≤ M := ⟨_, fun o ho => le_sup (f := fun o => o.1.card) ho⟩
  obtain ⟨C, hC⟩ : ∃ C, C = M + #S * b.height := ⟨_, rfl⟩
  have := b.size_le
  refine ⟨b.addSize fun N => b.size N + 1 + C * (N * N) + N, ?_⟩
  filter_upwards [eventually_ge_atTop C] with a ha R₁ low
  filter_upwards [h, wide_one_le, wide_le .id, b.wide_size_le] with p h hK hKN few
  refine h.andThen (s := 1) (C := C) (δ := γ) hK hKN few (low.trans (by gcongr)) (by simp [Budget.addSize])
    fun o ho ι loc G net => net.expandsInto_self ?_ le_rfl
      ⟨bounded_zero, o, ho, net.mono subset_rfl le_rfl Budget.le_addSize, by rw [Rounds.excess_zero]; linarith⟩
  simp only [Multiset.card_nsmul, Budget.cost, hC]
  linarith only [Nat.mul_le_mul (Nat.le_mul_of_pos_left p.2 hK) (hM o ho)]

/-- **Finitely many reductions have common rounds,** whose total price is as low as we like. -/
theorem exists_common_rounds {α : Type} {V : α → Type} {S : ∀ a, Finset (V a)} {σ : ∀ a, Load (V a)}
    {B : ∀ a, Finset (Load (V a) × ℕ)}
    (h : ∀ a, ∀ γ > (0 : ℝ), ∃ R b, ∀ᶠ p in wide, IsScheme (S a) (σ a) (B a) γ R b p.1 p.2) (I : Finset α)
    (hγ : 0 < γ) :
    ∃ R : Rounds, R.total ≤ γ ∧ ∀ a ∈ I, ∃ b, ∀ᶠ p in wide, IsScheme (S a) (σ a) (B a) γ R b p.1 p.2 := by
  induction I using Finset.cons_induction generalizing γ with
  | empty => exact ⟨.free 0, by simpa using hγ.le, by simp⟩
  | cons a I _ ih =>
    obtain ⟨R, total, ih⟩ := ih (half_pos hγ)
    choose b' old using fun a : I => exists_before (ih a a.2).choose_spec (half_pos hγ)
    obtain ⟨k, old⟩ := (eventually_all.2 old).exists
    obtain ⟨_, _, new⟩ := h a γ hγ
    obtain ⟨R₁, b, low, new⟩ := exists_low_price new (δ := γ / 2 / (k + 1)) (by positivity)
    refine ⟨R.append R₁, ?_,
      (forall_mem_cons ..).2 ⟨⟨b, new.mono fun _ h => h.after R⟩, fun a ha => ⟨b' ⟨a, ha⟩, ?_⟩⟩⟩
    · rw [Rounds.append_total]
      linarith [low.trans (div_le_self (half_pos hγ).le (by simp))]
    · simpa only [mul_div_cancel₀ γ two_ne_zero] using old ⟨a, ha⟩ R₁ low

end ThresholdCircuits
