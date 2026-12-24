import BeyondAlekhnovich.Conventions.Tuples
import BeyondAlekhnovich.Conventions.Families

/-!
# Double families with a uniform short factor

This file is about random double families `(A(Hᵢ) + L ⋆ Wᵢ + Fᵢ)ᵢ`, where `A` is a list of thin families, `F` is thin,
and `H` and `W` are fresh and uniform. A sum of independent ones is another, and all the sizes add.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

variable {ι I J X R C : Type} {ρ t t' r r' ε ε' : ℝ}

/-- `ℒ` is the space of all `L ⋆ W`, for one array `L` with at most `r` columns. -/
def ShortSpace (r : ℝ) (ℒ : Submodule F2 (Fam J (X × R) C)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (L : J × X → K → F2), (Fintype.card K : ℝ) ≤ r ∧ ℒ = LinearMap.range (strips L)

namespace ShortSpace
variable {ℒ ℒ' : Submodule F2 (Fam J (X × R) C)}

theorem bot : ShortSpace 0 (⊥ : Submodule F2 (Fam J (X × R) C)) :=
  ⟨Fin 0, inferInstance, 0, by simp, le_antisymm bot_le (by
    rintro _ ⟨W, rfl⟩
    exact (Submodule.mem_bot F2).2 (funext₃ fun _ _ _ => by simp))⟩

theorem sup (h : ShortSpace r ℒ) (h' : ShortSpace r' ℒ') : ShortSpace (r + r') (ℒ ⊔ ℒ') := by
  obtain ⟨K, _, L, hr, rfl⟩ := h
  obtain ⟨K', _, L', hr', rfl⟩ := h'
  have joined (W : Fam (K ⊕ K') R C) : strips (fun p => Sum.elim (L p) (L' p)) W =
      strips L (fun k => W (.inl k)) + strips L' fun k => W (.inr k) := funext₃ fun _ _ _ => by simp [Fintype.sum_sum_type]
  refine ⟨K ⊕ K', inferInstance, fun p => Sum.elim (L p) (L' p), by simpa using add_le_add hr hr',
    Submodule.ext fun T => Submodule.mem_sup.trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨W, rfl⟩, _, ⟨W', rfl⟩, rfl⟩
    exact ⟨Sum.elim W W', joined _⟩
  · rintro ⟨W, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, (joined W).symm⟩

/-- The array can be padded with zero columns. -/
theorem exists_eq (h : ShortSpace r ℒ) (K : Type) [Fintype K] (le : r ≤ Fintype.card K) :
    ∃ L : J × X → K → F2, ℒ = LinearMap.range (strips L) := by
  classical
  obtain ⟨K₀, _, L, hr, rfl⟩ := h
  obtain ⟨e⟩ : Nonempty (K₀ ↪ K) := Function.Embedding.nonempty_of_card_le (by exact_mod_cast hr.trans le)
  have padded : strips (fun p k => ∑ i, if e i = k then L p i else 0) =
      strips L ∘ₗ restrict e (id : R → R) (id : C → C) := LinearMap.ext fun W => funext₃ fun j x c => by
    simp only [LinearMap.comp_apply, strips_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp
  refine ⟨fun p k => ∑ i, if e i = k then L p i else 0, ?_⟩
  rw [padded, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (restrict_surjective e.injective Function.injective_id Function.injective_id))]

end ShortSpace

variable [Fintype I] [Fintype J] [Fintype X] [Fintype R] [Fintype C]

/-- A uniform element of `F + S` is `(A(Hᵢ) + L ⋆ Wᵢ + Fᵢ)ᵢ`. The widths in the list `A` are at most `ρ` and add up to
at most `t`, the array `L` has at most `r` columns, and `F` has width `ε`. -/
def ShortCoset (ρ t r ε : ℝ) (S : Submodule F2 (I → Fam J (X × R) C)) (F : I → Fam J (X × R) C) : Prop :=
  Thin ε (Function.uncurry F) ∧ ∃ 𝒜 ℒ, ThinlySpanned ρ t 𝒜 ∧ ShortSpace r ℒ ∧ S = tuplesIn I (𝒜 ⊔ ℒ)

/-- The law of such an element, for a secret random coset. -/
def ShortNoise (ρ t r ε : ℝ) (ν : Law (I → Fam J (X × R) C)) : Prop := RandomCoset ν (ShortCoset ρ t r ε)

namespace ShortNoise
variable {μ ν : Law (I → Fam J (X × R) C)}

theorem of_thin (h : ∀ F ∈ ν.support, Thin ε (Function.uncurry F)) : ShortNoise ρ 0 0 ε ν :=
  RandomCoset.of_support fun F hF => ⟨h F hF, ⊥, ⊥, .bot, .bot, by rw [sup_bot_eq, tuplesIn_bot]⟩

theorem of_list {𝒜 : Submodule F2 (Fam J (X × R) C)} (h : ThinlySpanned ρ t 𝒜) :
    ShortNoise ρ t 0 0 (uniformCoset (tuplesIn I 𝒜) 0) :=
  RandomCoset.single ⟨Thin.zero le_rfl, 𝒜, ⊥, h, .bot, by rw [sup_bot_eq]⟩

theorem zero : ShortNoise ρ 0 0 0 (0 : Law (I → Fam J (X × R) C)) := by
  have := of_list (I := I) (ThinlySpanned.bot (ρ := ρ) (J := J) (R := X × R) (C := C))
  rwa [tuplesIn_bot, uniformCoset_bot] at this

theorem add (h : ShortNoise ρ t r ε μ) (h' : ShortNoise ρ t' r' ε' ν) : ShortNoise ρ (t + t') (r + r') (ε + ε') (μ + ν) := by
  refine RandomCoset.add h h' ?_
  rintro _ F _ F' ⟨thin, 𝒜, ℒ, list, short, rfl⟩ ⟨thin', 𝒜', ℒ', list', short', rfl⟩
  exact ⟨thin.add thin', _, _, list.sup list', short.sup short', by rw [← tuplesIn_sup, sup_sup_sup_comm]⟩

theorem sum (s : Finset ι) {ν : ι → Law (I → Fam J (X × R) C)} (h : ∀ i, ShortNoise ρ t r ε (ν i)) :
    ShortNoise ρ (s.card * t) (s.card * r) (s.card * ε) (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_comm (ν a)]
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using ih.add (h a)

theorem copies (h : ShortNoise ρ t r ε ν) (k : ℕ) : ShortNoise ρ (k * t) (k * r) (k * ε) (k • ν) := by
  simpa only [Finset.sum_const, Finset.card_range] using sum (Finset.range k) fun _ => h

end ShortNoise

end BeyondAlekhnovich
