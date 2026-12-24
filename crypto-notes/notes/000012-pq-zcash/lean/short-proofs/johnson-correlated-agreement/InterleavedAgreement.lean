import Mathlib
open Finset
namespace LeafProofGame

variable {F : Type*} [Field F] [Fintype F]

open Classical in
theorem proper_card {U : Type*} [AddCommGroup U] [Module F U] [Fintype U]
    (V : Submodule F U) (hV : V ≠ ⊤) :
    #{u : U | u ∈ V} * Fintype.card F ≤ Fintype.card U := by
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 ∉ V := by
    by_contra h; push Not at h; exact hV (Submodule.eq_top_iff'.mpr h)
  rw [← card_univ (α := F), ← card_product, ← card_univ]
  apply card_le_card_of_injOn (fun p => p.1 + p.2 • u0) (by intro _ _; simp)
  rintro ⟨v, c⟩ hv ⟨v', c'⟩ hv' e
  simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true] at hv hv'
  simp only at e
  have hc : c = c' := by
    by_contra hne
    have h1 : (c - c') • u0 = v' - v := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm]; exact e
    have h2 : (c - c') • u0 ∈ V := h1 ▸ V.sub_mem hv' hv
    exact hu0 ((V.smul_mem_iff (sub_ne_zero.mpr hne)).mp h2)
  subst hc
  simp only [add_left_inj] at e
  rw [e]

open Classical in
/-- Some u avoids at least a (1 - 1/q) fraction of a finite family of proper subspaces. -/
theorem exists_avoid {U β : Type*} [AddCommGroup U] [Module F U] [Fintype U]
    (B : Finset β) (V : β → Submodule F U) (hV : ∀ b ∈ B, V b ≠ ⊤) :
    ∃ u : U, #B * (Fintype.card F - 1) ≤ #{b ∈ B | u ∉ V b} * Fintype.card F := by
  have h1 : ∑ u : U, #{b ∈ B | u ∈ V b} * Fintype.card F ≤ ∑ _u : U, #B := by
    rw [← sum_mul]
    have : ∑ u : U, #{b ∈ B | u ∈ V b} = ∑ b ∈ B, #{u : U | u ∈ V b} := by
      simp_rw [card_filter]; exact sum_comm
    rw [this, sum_mul]
    calc _ ≤ ∑ _b ∈ B, Fintype.card U := sum_le_sum (fun b hb => proper_card _ (hV b hb))
      _ = _ := by simp [mul_comm]
  obtain ⟨u, -, hu⟩ := exists_le_of_sum_le univ_nonempty h1
  refine ⟨u, ?_⟩
  have h2 : #{b ∈ B | u ∈ V b} + #{b ∈ B | u ∉ V b} = #B := card_filter_add_card_filter_not _
  rw [Nat.mul_sub_one]
  have h3 : #B * Fintype.card F
      = #{b ∈ B | u ∈ V b} * Fintype.card F + #{b ∈ B | u ∉ V b} * Fintype.card F := by
    rw [← add_mul, h2]
  omega

variable {ι σ : Type*}

/-- Words that agree with some codeword of C on all of S. -/
def agree (C : Submodule F (ι → F)) (S : Finset ι) : Submodule F (ι → F) where
  carrier := {w | ∃ c ∈ C, ∀ i ∈ S, c i = w i}
  add_mem' := by
    rintro a b ⟨c, hc, h⟩ ⟨d, hd, h'⟩
    exact ⟨c + d, C.add_mem hc hd, fun i hi => by simp [h i hi, h' i hi]⟩
  zero_mem' := ⟨0, C.zero_mem, fun _ _ => rfl⟩
  smul_mem' := by
    rintro r a ⟨c, hc, h⟩
    exact ⟨r • c, C.smul_mem r hc, fun i hi => by simp [h i hi]⟩

/-- γ is MCA-bad for the line f + γ g at agreement A. -/
def Bad (C : Submodule F (ι → F)) (A : ℕ) (f g : ι → F) (γ : F) : Prop :=
  ∃ S : Finset ι, A ≤ #S ∧ f + γ • g ∈ agree C S ∧ ¬ (f ∈ agree C S ∧ g ∈ agree C S)

/-- The same event for the interleaved code with rows indexed by σ. -/
def BadI (C : Submodule F (ι → F)) (A : ℕ) (f g : σ → ι → F) (γ : F) : Prop :=
  ∃ S : Finset ι, A ≤ #S ∧ (∀ r, f r + γ • g r ∈ agree C S) ∧
    ¬ (∀ r, f r ∈ agree C S ∧ g r ∈ agree C S)

open Classical in
/-- Interleaving costs only a factor q/(q-1) in the MCA exceptional count. -/
theorem mca_interleave [Fintype σ] (C : Submodule F (ι → F)) (A N : ℕ)
    (h : ∀ f g, #{γ | Bad C A f g γ} ≤ N) (f g : σ → ι → F) :
    #{γ | BadI C A f g γ} * (Fintype.card F - 1) ≤ N * Fintype.card F := by
  have hch : ∀ γ, ∃ S : Finset ι, BadI C A f g γ → (A ≤ #S ∧ (∀ r, f r + γ • g r ∈ agree C S) ∧
      ¬ (∀ r, f r ∈ agree C S ∧ g r ∈ agree C S)) := by
    intro γ
    by_cases hb : BadI C A f g γ
    · obtain ⟨S, hS⟩ := hb; exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h => absurd h hb⟩
  choose S hS using hch
  let V : F → Submodule F (σ → F) := fun γ =>
    (agree C (S γ)).comap (Fintype.linearCombination F f) ⊓
      (agree C (S γ)).comap (Fintype.linearCombination F g)
  have hV : ∀ γ ∈ ({γ | BadI C A f g γ} : Finset F), V γ ≠ ⊤ := by
    intro γ hγ htop
    have hb : BadI C A f g γ := by simpa using hγ
    apply (hS γ hb).2.2
    intro r
    have : Pi.single r (1 : F) ∈ V γ := htop ▸ Submodule.mem_top
    simpa [V] using this
  obtain ⟨u, hu⟩ := exists_avoid _ V hV
  refine hu.trans (Nat.mul_le_mul_right _ (le_trans (card_le_card ?_)
    (h (Fintype.linearCombination F f u) (Fintype.linearCombination F g u))))
  intro γ hγ
  simp only [mem_filter, mem_univ, true_and] at hγ ⊢
  obtain ⟨hb, hn⟩ := hγ
  refine ⟨S γ, (hS γ hb).1, ?_, fun hh => hn ⟨hh.1, hh.2⟩⟩
  have e : Fintype.linearCombination F f u + γ • Fintype.linearCombination F g u
      = ∑ r, u r • (f r + γ • g r) := by
    simp only [Fintype.linearCombination_apply, smul_sum, smul_add, sum_add_distrib]
    congr 1
    exact sum_congr rfl (fun r _ => smul_comm _ _ _)
  rw [e]
  exact Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ ((hS γ hb).2.1 r))

#print axioms exists_avoid
#print axioms mca_interleave
end LeafProofGame
