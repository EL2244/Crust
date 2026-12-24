import SumsOfProducts.Statements
import SumsOfProducts.Layers
import SumsOfProducts.NormalForm.Protocols

/-!
# The normal form (Theorem 6.3)

The conversation of `SumsOfProducts.Layers` is written as a protocol, and the normal form is the sum over its
transcripts.
-/

noncomputable section

namespace SumsOfProducts

open Filter Module Submodule

/-- A view of dimension at most `σ` is given by a list of `σ` parities. -/
theorem exists_parities {X : Type} [Fintype X] {σ : ℕ} (U : View X) (small : finrank 𝔽₂ U ≤ σ) :
    ∃ V : (X → 𝔽₂) →ₗ[𝔽₂] (Fin σ → 𝔽₂),
      ∀ Y, seen Y U ≤ affine (Set.range fun i z => Sum.elim (V (z ∘ .inl)) (z ∘ .inr) i) := by
  let basis := finBasis 𝔽₂ U
  obtain ⟨row, -, listed⟩ := (IsList.range (m := σ) (g := fun i => (basis i).1) (by simpa using small)
    fun _ => Set.mem_univ _).exists_tuple (Set.mem_univ _)
  have spans : U ≤ span 𝔽₂ (Set.range row) := fun g hg => by
    rw [show g = U.subtype ⟨g, hg⟩ from rfl, ← basis.sum_repr ⟨g, hg⟩, map_sum]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span (listed ⟨i, rfl⟩))
  refine ⟨(Matrix.of row).mulVecLin, fun Y =>
    sup_le ((Submodule.map_mono spans).trans ((map_span_le _ _ _).2 ?_)) (affine_mono ?_)⟩
  · rintro _ ⟨i, rfl⟩
    exact subset_affine ⟨.inl i, funext fun z => (parity_apply Y (row i) z).symm⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨.inr i, rfl⟩

/-- The size of a factor's branching program is a constant power of `2 ^ K ^ 2`. -/
theorem eventually_program_size (A c : ℕ) : ∀ᶠ K : ℕ in atTop, ∀ N ≤ 2 * K ^ A,
    K ^ 2 * ((K ^ c * 2 ^ K ^ 2) ^ (c + 1) * ((N + 1) ^ c * c)) < 2 ^ K ^ 3 := by
  filter_upwards [eventually_gt_atTop (2 + ((c + 1) * (c + 1) + ((A + 1) * c + 1))), eventually_ge_atTop c]
    with K large hc N hN
  have le : K ≤ 2 ^ K ^ 2 := (Nat.le_self_pow (by omega) K).trans Nat.lt_two_pow_self.le
  have base : 1 < 2 ^ K ^ 2 := by omega
  have inputs : N + 1 ≤ K ^ (A + 1) := by
    have : K ^ A * 3 ≤ K ^ (A + 1) := Nat.mul_le_mul_left _ (by omega)
    have : 0 < K ^ A := Nat.pow_pos (by omega)
    omega
  rw [pow_succ K 2, pow_mul]
  generalize 2 ^ K ^ 2 = M at *
  calc K ^ 2 * ((K ^ c * M) ^ (c + 1) * ((N + 1) ^ c * c))
      ≤ M ^ 2 * ((M ^ c * M) ^ (c + 1) * ((M ^ (A + 1)) ^ c * M)) := by
        have := inputs.trans (Nat.pow_le_pow_left le _)
        have := hc.trans le
        gcongr
    _ = M ^ (2 + ((c + 1) * (c + 1) + ((A + 1) * c + 1))) := by
        rw [← pow_succ, ← pow_mul, ← pow_mul, ← pow_succ, ← pow_add, ← pow_add]
    _ < M ^ K := Nat.pow_lt_pow_right base large

/-- The first step as a protocol: `K` players with fixed small views compute any layered function with `K ^ 2` bits. -/
theorem exists_protocol (r A : ℕ) : ∃ e ≥ 1, ∀ᶠ K : ℕ in atTop, ∀ n, K ≤ n → n ≤ K ^ A →
    ∃ (σ : ℕ) (V : Fin K → (Fin n → 𝔽₂) →ₗ[𝔽₂] (Fin σ → 𝔽₂)), σ ^ e * K ≤ n ^ e ∧
      ∀ p ≤ K ^ A, ∀ f : BoolFun (Fin n ⊕ Fin p), IsLayered r (K ^ A) K f →
        ∃ π : Protocol fun _ : Fin K => Fin σ ⊕ Fin p → 𝔽₂, π.cost ≤ K ^ 2 ∧
          (∀ k x, π.run (fun a => Sum.elim (V a k) x) = f (Sum.elim k x)) ∧
          ∃ S, π.Uses {g | IsNodeSum S g} ∧ K ^ 2 * S < 2 ^ K ^ 3 := by
  obtain ⟨e, c, e_pos, conversation⟩ := exists_conversation r A
  refine ⟨e, e_pos, ?_⟩
  filter_upwards [conversation, eventually_program_size A c, eventually_gt_atTop 0]
    with K conversation size K_pos n lower upper
  obtain ⟨U, small, conversation⟩ := conversation (Fin n) (by simpa using lower) (by simpa using upper)
  obtain ⟨largest, -, isLargest⟩ :=
    Finset.univ.exists_max_image (fun a => finrank 𝔽₂ (U a)) ⟨⟨0, K_pos⟩, Finset.mem_univ _⟩
  choose V spans using fun a => exists_parities (U a) (isLargest a (Finset.mem_univ a))
  have σ_le : finrank 𝔽₂ (U largest) ≤ n := (U largest).finrank_le.trans (by simp)
  refine ⟨_, V, by simpa [smallViews] using small largest, fun p hp f layered => ?_⟩
  obtain ⟨𝒦, talk, determines⟩ := conversation (Fin p) f (by simpa using hp) layered
  obtain ⟨π, uses, cost, correct⟩ := talk.exists_protocol determines (fun a z => Sum.elim (V a (z ∘ .inl)) (z ∘ .inr))
    {g | IsNodeSum _ g} fun a _ ω₀ _ known => exists_program_of_mem_sums (spans a _) ω₀ known
  exact ⟨π, cost, fun k x => correct (Sum.elim k x), _, uses, size _ (by simp; omega)⟩

/-- **Theorem 6.3.** -/
theorem normal_form : NormalForm := by
  intro r A
  obtain ⟨e, e_pos, protocol⟩ := exists_protocol r A
  refine ⟨e, e_pos, ?_⟩
  filter_upwards [protocol, eventually_gt_atTop 0] with K protocol K_pos n lower upper
  obtain ⟨σ, V, small, protocol⟩ := protocol n lower upper
  refine ⟨σ, V, small, fun p hp f layered => ?_⟩
  obtain ⟨π, cost, correct, S, uses, size⟩ := protocol p hp f layered
  refine ⟨π.factor (K ^ 2), fun μ a => (π.isNodeSum_factor uses _ μ a).hasBranchingProgram size, fun k x => ?_⟩
  have : Nonempty (Fin K) := ⟨⟨0, K_pos⟩⟩
  obtain ⟨transcript, product⟩ := π.exists_transcript cost fun a => Sum.elim (V a k) x
  simp only [product, correct]
  have only {μ} (h : (if μ = transcript then f (Sum.elim k x) else 0) = 1) : μ = transcript :=
    by_contra fun other => zero_ne_one ((ite_eq_right other).symm.trans h)
  exact ⟨by simp, fun μ μ' h h' => (only h).trans (only h').symm⟩

end SumsOfProducts
