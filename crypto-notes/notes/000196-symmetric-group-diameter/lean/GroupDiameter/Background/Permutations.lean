import Shared.Algebra.Groups.Actions
import Shared.Algebra.Groups.Cycles
import Shared.Probability.Basic

/-! # Permutations and their cycles

Extending a permutation to a larger set; covering many points with few cycles; and the number of cycles of a random
permutation. -/

open Equiv Finset
open Equiv.Perm (viaEmbeddingHom)

namespace GroupDiameter

variable {α β : Type*}

/-! ## Permuting some of the coordinates

The permutation `viaEmbeddingHom e π` acts as `π` on the copy `e` of `α` in `β`, and fixes the rest. -/

section
variable {e e' : α ↪ β}

@[simp] theorem viaEmbeddingHom_apply_image (e : α ↪ β) (π : Perm α) (a : α) : viaEmbeddingHom e π (e a) = e (π a) :=
  π.viaEmbedding_apply e a

theorem viaEmbeddingHom_of_ne (π : Perm α) {b : β} (h : ∀ a, e a ≠ b) : viaEmbeddingHom e π b = b :=
  π.viaEmbedding_apply_of_notMem e b (not_exists.2 h)

/-- Permutations of disjoint sets of coordinates commute. -/
theorem commute_viaEmbeddingHom (h : ∀ a a', e a ≠ e' a') (π π' : Perm α) :
    Commute (viaEmbeddingHom e π) (viaEmbeddingHom e' π') := by
  refine Perm.Disjoint.commute fun b => ?_
  by_cases! hb : ∃ a, e a = b
  · obtain ⟨a, rfl⟩ := hb
    exact .inr (viaEmbeddingHom_of_ne π' fun a' => (h a a').symm)
  · exact .inl (viaEmbeddingHom_of_ne π hb)

/-- A permutation that carries one set of coordinates to another conjugates their symmetric groups. -/
theorem viaEmbeddingHom_conj {τ : Perm β} (h : ∀ a, τ (e a) = e' a) (π : Perm α) :
    viaEmbeddingHom e' π * τ = τ * viaEmbeddingHom e π := by
  ext b
  by_cases! hb : ∃ a, e a = b
  · obtain ⟨a, rfl⟩ := hb; simp [h]
  rw [Perm.mul_apply, Perm.mul_apply, viaEmbeddingHom_of_ne π hb,
    viaEmbeddingHom_of_ne π fun a ha => hb a (τ.injective ((h a).trans ha))]

theorem sameCycle_viaEmbeddingHom {π : Perm α} {a b : α} (h : π.SameCycle a b) :
    (viaEmbeddingHom e π).SameCycle (e a) (e b) := by
  classical
  exact h.extendDomain (f := ofInjective e e.injective)

end

/-! ## Long cycles -/

/-- The `m` heaviest elements of a set have at least the average weight. -/
theorem exists_heavy_subset (w : α → ℕ) {s : Finset α} {m : ℕ} (hm : m ≤ #s) :
    ∃ t ⊆ s, #t = m ∧ m * ∑ a ∈ s, w a ≤ #s * ∑ a ∈ t, w a := by
  classical
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k generalizing s with
  | zero => exact ⟨s, subset_rfl, hk, by rw [hk]; rfl⟩
  | succ k ih =>
    obtain ⟨a, ha, lightest⟩ := s.exists_min_image w (card_pos.1 (by omega))
    have card : #(s.erase a) = m + k := by rw [card_erase_of_mem ha, hk]; rfl
    obtain ⟨t, ht, rfl, heavy⟩ := ih card
    have hts := ht.trans (erase_subset a s)
    have : #t * w a ≤ ∑ b ∈ t, w b := card_nsmul_le_sum t w _ fun b hb => lightest b (hts hb)
    refine ⟨t, hts, rfl, ?_⟩
    rw [card] at heavy
    rw [← add_sum_erase s w ha, hk]
    linarith

open Classical in
/-- The `m` longest cycles of `π` cover at least a fraction `m / cyc π` of the points. The set `R` has a point
on each. -/
theorem exists_long_cycles [Fintype α] (π : Perm α) {m : ℕ} (hm : m ≤ π.numCycles) :
    ∃ R : Finset α, #R ≤ m ∧ m * Fintype.card α ≤ π.numCycles * #{a | ∃ r ∈ R, π.SameCycle r a} := by
  let cycleOf : α → Quotient (Perm.SameCycle.setoid π) := Quotient.mk _
  have count : #(univ : Finset (Quotient (Perm.SameCycle.setoid π))) = π.numCycles := by
    rw [π.numCycles_eq_card_quotient, Nat.card_eq_fintype_card, card_univ]
  obtain ⟨t, -, rfl, heavy⟩ := exists_heavy_subset (fun c => #{a | cycleOf a = c}) (hm.trans count.ge)
  rw [count, sum_card_fiberwise_eq_card_filter, sum_card_fiberwise_eq_card_filter] at heavy
  refine ⟨t.image Quotient.out, card_image_le, le_trans (by simp) (heavy.trans ?_)⟩
  refine Nat.mul_le_mul_left _ (card_le_card fun a ha => mem_filter.2 ⟨mem_univ a, ?_⟩)
  exact ⟨_, mem_image_of_mem _ (mem_filter.1 ha).2, Quotient.exact (cycleOf a).out_eq⟩

/-! ## The number of cycles of a random permutation

The paper uses the generating function of the number of cycles. Here the same bound comes from Burnside's lemma:
`q ^ cyc π` is the number of colourings with `q` colours that `π` fixes, so its mean is the number of colourings up to
symmetry. -/

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Up to symmetry, a colouring is determined by the sizes of all its colour classes but one. -/
theorem exists_perm_of_card_colour_eq {k : ℕ} {f f' : α → Fin (k + 1)}
    (h : ∀ c : Fin k, #{a | f a = c.succ} = #{a | f' a = c.succ}) : ∃ π : Perm α, ∀ a, f' (π a) = f a := by
  have total (f : α → Fin (k + 1)) : #{a | f a = 0} + ∑ c : Fin k, #{a | f a = c.succ} = Fintype.card α := by
    rw [← Fin.sum_univ_succ fun c => #{a | f a = c}, sum_card_fiberwise_eq_card_filter]; simp
  have all (c) : #{a | f a = c} = #{a | f' a = c} :=
    Fin.cases (by have := total f; have := total f'; simp only [h] at *; omega) h c
  exact ⟨_, ofFiberEquiv_map fun c => Fintype.equivOfCardEq (by simp only [Fintype.card_subtype, all])⟩

theorem sum_pow_numCycles_le (k : ℕ) :
    ∑ π : Perm α, (k + 1) ^ π.numCycles ≤ (Fintype.card α + 1) ^ k * Fintype.card (Perm α) := by
  let _ : MulAction (Perm α) (α → Fin (k + 1)) := arrowAction
  have fixed (π : Perm α) : (k + 1) ^ π.numCycles = (MulAction.fixedBy (α → Fin (k + 1)) π).ncard := by
    have := π⁻¹.card_invariant_fun (Fin (k + 1))
    rw [Nat.card_fin, Perm.numCycles_inv] at this
    rw [← this, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (subtypeEquivRight fun f => funext_iff.symm)
  let sizes (ω : MulAction.orbitRel.Quotient (Perm α) (α → Fin (k + 1))) (c : Fin k) : Fin (Fintype.card α + 1) :=
    ⟨#{a | ω.out a = c.succ}, Nat.lt_succ_of_le (card_le_univ _)⟩
  have : sizes.Injective := fun ω ω' h => by
    obtain ⟨π, hπ⟩ := exists_perm_of_card_colour_eq (f := ω.out) (f' := ω'.out) fun c => congrArg Fin.val (congrFun h c)
    rw [← ω.out_eq, ← ω'.out_eq]
    exact Quotient.sound ⟨π⁻¹, funext hπ⟩
  simp only [fixed, MulAction.sum_ncard_fixedBy]
  exact Nat.mul_le_mul_right _ ((Nat.card_le_card_of_injective _ this).trans (by simp))

/-- For a random permutation of `h` points, the mean of `θ ^ cyc π` is at most `(h + 1) ^ θ`. -/
theorem ex_pow_numCycles_le {θ : ℝ} (hθ : 0 ≤ θ) :
    ((unif (Perm α)).ex fun π => θ ^ π.numCycles) ≤ (Fintype.card α + 1 : ℝ) ^ θ :=
  calc ((unif (Perm α)).ex fun π => θ ^ π.numCycles) ≤ (unif (Perm α)).ex fun π => (⌊θ⌋₊ + 1 : ℝ) ^ π.numCycles :=
        Law.ex_mono _ fun _ => pow_le_pow_left₀ hθ (Nat.lt_floor_add_one θ).le _
    _ ≤ (Fintype.card α + 1 : ℝ) ^ ⌊θ⌋₊ := by
        rw [ex_unif, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
        exact_mod_cast sum_pow_numCycles_le (α := α) ⌊θ⌋₊
    _ ≤ (Fintype.card α + 1 : ℝ) ^ θ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by simp) (Nat.floor_le hθ)

end GroupDiameter
