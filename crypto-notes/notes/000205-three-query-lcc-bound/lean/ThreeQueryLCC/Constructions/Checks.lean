import Shared.Cryptography.Ideal.Simulation
import Shared.Probability.Uniform
import ThreeQueryLCC.Definitions

/-!
# Correctors whose queries are spread out (Section 12)

All the codes that we construct are corrected in the same way. The corrector reads a random tuple of positions that
determines the position it wants. Each query by itself is uniform on many positions, so it is unlikely to meet an error.
-/

noncomputable section

namespace ThreeQueryLCC.Constructions

open Cryptography (QueryAlg HasQueries)
open Finset Function
open Fintype (card)

variable {ι A B : Type} {q M : ℕ} {C : Set (ι → A)}

/-- Every position of `C` is determined by each of at least `M` tuples of `q` positions, and no position occurs in the
same place of two of these tuples. -/
def HasChecks (q M : ℕ) (C : Set (ι → A)) : Prop :=
  ∀ i, ∃ (Ω : Type) (_ : Fintype Ω) (query : Fin q → Ω → ι), M ≤ card Ω ∧ (∀ h, Injective (query h)) ∧
    ∀ ω, ∀ x ∈ C, ∀ x' ∈ C, (∀ h, x (query h ω) = x' (query h ω)) → x i = x' i

/-- A code may be written in a larger alphabet. -/
theorem HasChecks.embed (h : HasChecks q M C) (f : A ↪ B) : HasChecks q M ((f ∘ ·) '' C) := fun i => by
  obtain ⟨Ω, _, query, many, spread, determines⟩ := h i
  refine ⟨Ω, _, query, many, spread, ?_⟩
  rintro ω _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ agree
  exact congrArg f (determines ω x hx x' hx' fun h => f.injective (agree h))

/-- If `q` positions determine the position `i`, then a tree can read them and decode it. -/
theorem exists_decoding_tree [Nonempty A] {p : Fin q → ι} {i : ι}
    (determines : ∀ x ∈ C, ∀ x' ∈ C, (∀ h, x (p h) = x' (p h)) → x i = x' i) :
    ∃ T : QueryAlg ι A A, T.AtMost q ∧ ∀ x ∈ C, ∀ y, (∀ h, x (p h) = y (p h)) → T.run y = x i := by
  obtain ⟨decode, decodes⟩ := (factorsThrough_iff (f := fun (x : C) h => x.1 (p h)) fun x => x.1 i).1
    fun x x' agree => determines x x.2 x' x'.2 (congrFun agree)
  obtain ⟨T, queries, output⟩ := (HasQueries.pi fun h => .query (p h)).map decode
  exact ⟨T, by simpa using queries, fun x hx y clean => by simpa [output, clean] using congrFun decodes.symm ⟨x, hx⟩⟩

/-- Each query meets an error with probability at most `ρ n / M`. -/
theorem HasChecks.isLCC [Fintype ι] [DecidableEq A] [Nonempty A] {ρ ε : ℝ} (h : HasChecks q M C) (hM : 0 < M)
    (hε : 0 ≤ ρ → q * (ρ * card ι) ≤ ε * M) : IsLCC q ρ ε C := fun i => by
  obtain ⟨Ω, _, query, many, spread, determines⟩ := h i
  have : Nonempty Ω := Fintype.card_pos_iff.1 (hM.trans_le many)
  have : Nonempty ι := ⟨i⟩
  choose T queries correct using fun ω => exists_decoding_tree (determines ω)
  refine ⟨law T, fun _ mem => ?_, fun x hx y close => ?_⟩
  · obtain ⟨ω, rfl⟩ := mem_support_law.1 mem
    exact queries ω
  have one (h : Fin q) : ((unif Ω).pr fun ω => x (query h ω) ≠ y (query h ω)) ≤ ρ * card ι / M := by
    have : #{ω | x (query h ω) ≠ y (query h ω)} ≤ hammingDist x y :=
      card_le_card_of_injOn (query h) (fun ω => by simp) (spread h).injOn
    rw [pr_unif]
    exact div_le_div₀ ((Nat.cast_nonneg _).trans close) ((Nat.cast_le.2 this).trans close) (mod_cast hM) (mod_cast many)
  have some : ((unif Ω).pr fun ω => ∃ h, x (query h ω) ≠ y (query h ω)) ≤ ε := by
    refine ((unif Ω).pr_exists_le_card_mul_const one).trans ?_
    rw [Fintype.card_fin, ← mul_div_assoc, div_le_iff₀ (mod_cast hM)]
    exact hε (nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans close) (mod_cast Fintype.card_pos))
  refine (sub_le_sub_left some 1).trans ?_
  rw [← Law.pr_not, pr_law]
  exact Law.pr_mono _ fun ω clean => correct ω x hx y (not_exists_not.1 clean)

end ThreeQueryLCC.Constructions
