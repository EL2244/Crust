import OneHardCode.Objects.Masks

/-!
# Short sums

Everything that Step 2 calls sparse, cheap or short is a sum of few elements of some set: unit vectors, entries of a list, or
matrices of low rank.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Pointwise

variable {V W ι κ : Type} [AddCommGroup V] [AddCommGroup W] {A A' : Set V} {B : Set W} {m n u : ℕ} {x y : V}

/-- `x` is a sum of at most `n` elements of `A`. -/
def SumOf (A : Set V) (n : ℕ) (x : V) : Prop := x ∈ n • insert 0 A

namespace SumOf

theorem exists_terms (h : SumOf A n x) : ∃ f : Fin n → V, (∀ i, f i ∈ insert 0 A) ∧ ∑ i, f i = x := Set.mem_nsmul_iff_sum.1 h

theorem congr (h : SumOf A n x) (e : x = y) : SumOf A n y := e ▸ h

theorem zero (n : ℕ) : SumOf A n 0 := Set.zero_mem_nsmul (A.mem_insert 0)

theorem of_mem (h : x ∈ A) : SumOf A 1 x := Set.subset_nsmul (A.mem_insert 0) one_ne_zero (.inr h)

theorem mono (h : SumOf A n x) (le : n ≤ m) : SumOf A m x := Set.nsmul_subset_nsmul_right (A.mem_insert 0) le h

theorem add (hx : SumOf A n x) (hy : SumOf A m y) : SumOf A (n + m) (x + y) := by
  rw [SumOf, add_nsmul]
  exact Set.add_mem_add hx hy

theorem sum (s : Finset ι) {n : ι → ℕ} {f : ι → V} (h : ∀ i, SumOf A (n i) (f i)) : SumOf A (∑ i ∈ s, n i) (∑ i ∈ s, f i) := by
  rw [SumOf, ← Finset.sum_nsmul_assoc]
  exact Set.finsetSum_mem_finsetSum _ _ _ fun i _ => h i

theorem sum_univ [Fintype ι] {f : ι → V} (h : ∀ i, SumOf A n (f i)) : SumOf A (Fintype.card ι * n) (∑ i, f i) :=
  (sum _ h).mono (by simp)

/-- Short sums can be substituted into a short sum. -/
theorem bind (h : SumOf A n x) (φ : V → W) (additive : ∀ x y, φ (x + y) = φ x + φ y) (each : ∀ a ∈ A, SumOf B m (φ a)) :
    SumOf B (n * m) (φ x) := by
  obtain ⟨f, mem, rfl⟩ := h.exists_terms
  let ψ := AddMonoidHom.mk' φ additive
  have each : ∀ a ∈ insert 0 A, SumOf B m (ψ a) := Set.forall_mem_insert.2 ⟨(zero m).congr ψ.map_zero.symm, each⟩
  exact ((sum_univ fun i => each _ (mem i)).congr (map_sum ψ f _).symm).mono (by simp)

theorem map (h : SumOf A n x) (φ : V → W) (additive : ∀ x y, φ (x + y) = φ x + φ y) (each : ∀ a ∈ A, φ a ∈ B) :
    SumOf B n (φ x) := (h.bind φ additive fun a ha => of_mem (each a ha)).mono (by omega)

theorem smul [Module F2 V] (h : SumOf A n x) (c : F2) : SumOf A n (c • x) := by
  rcases F2.eq_zero_or_one c with rfl | rfl
  exacts [(zero n).congr (zero_smul _ _).symm, h.congr (one_smul _ _).symm]

/-- A subadditive measure of a short sum is small. -/
theorem size_le (h : SumOf A n x) (size : V → ℕ) (size_zero : size 0 = 0) (size_add : ∀ x y, size (x + y) ≤ size x + size y)
    (each : ∀ a ∈ A, size a ≤ m) : size x ≤ n * m := by
  obtain ⟨f, mem, rfl⟩ := h.exists_terms
  have each : ∀ a ∈ insert 0 A, size a ≤ m := by simpa [size_zero]
  exact (Finset.le_sum_of_subadditive size size_zero.le size_add _ f).trans
    (by simpa using Finset.univ.sum_le_card_nsmul _ m fun i _ => each _ (mem i))

end SumOf

/-! ## Sparse vectors -/

open Classical in
/-- A unit vector. -/
def unit (i : ι) : ι → F2 := Pi.single i 1

open Classical in
theorem unit_apply (i j : ι) : unit i j = if j = i then 1 else 0 := Pi.single_apply i 1 j

/-- The vector has at most `u` ones. -/
abbrev Sparse (u : ℕ) (e : ι → F2) : Prop := SumOf (Set.range unit) u e

theorem sparse_unit (i : ι) : Sparse 1 (unit i) := .of_mem ⟨i, rfl⟩

theorem sparse_option (o : Option ι) : Sparse 1 (o.elim 0 unit) := by
  cases o
  exacts [.zero _, sparse_unit _]

variable [Module F2 V] [Fintype ι] [Fintype κ] {e : ι → F2}

@[simp] theorem codeword_unit (G : ι → V) (i : ι) : codeword G (unit i) = G i := open Classical in codeword_single G i

theorem codeword_at {α : Type} (G : ι → α → V) (e : ι → F2) (a : α) : codeword G e a = codeword (fun i => G i a) e :=
  Finset.sum_apply _ _ _

@[simp] theorem codeword_units (e : ι → F2) : codeword unit e = e := open Classical in (pi_eq_sum_univ' e).symm

theorem codeword_codeword (G : ι → V) (M : κ → ι → F2) (e : κ → F2) :
    codeword G (codeword M e) = codeword (fun k => codeword G (M k)) e := map_codeword (.mk' _ (codeword_add G)) M e

theorem codeword_plus (G H : ι → V) (e : ι → F2) : codeword (fun i => G i + H i) e = codeword G e + codeword H e :=
  codeword_add_left G H e

theorem codeword_comm (M : ι → κ → V) (e : ι → F2) (f : κ → F2) :
    codeword (fun i => codeword (M i) f) e = codeword (fun k => codeword (fun i => M i k) e) f := by
  simp only [codeword_def, Finset.smul_sum, smul_comm (e _)]
  exact Finset.sum_comm

theorem codeword_transpose (v : κ → V) (M : κ → ι → F2) (e : ι → F2) :
    codeword (fun i => codeword v fun k => M k i) e = codeword v fun k => codeword e (M k) := by
  refine (codeword_codeword _ _ _).symm.trans (congrArg _ (funext fun k => ?_))
  simp only [codeword_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem SumOf.combination {G : ι → V} (h : Sparse u e) (each : ∀ i, SumOf A m (G i)) : SumOf A (u * m) (codeword G e) :=
  h.bind _ (codeword_add G) (by rintro _ ⟨i, rfl⟩; simpa using each i)

theorem codeword_eq_sum_support (G : ι → V) (e : ι → F2) : codeword G e = ∑ i with e i ≠ 0, G i :=
  (F2.sum_smul_eq _ _ _).trans <|
    Finset.sum_congr (Finset.filter_congr fun i _ => by generalize e i = c; decide +revert) fun _ _ => rfl

theorem sparse_iff : Sparse u e ↔ hammingNorm e ≤ u := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (h.size_le (m := 1) (fun e : ι → F2 => hammingNorm e) hammingNorm_zero hammingNorm_add_le ?_).trans_eq (mul_one u)
    rintro _ ⟨i, rfl⟩
    exact (Finset.card_le_card (t := {i}) fun j => by simp [unit_apply]).trans (by simp)
  · rw [← codeword_units e, codeword_eq_sum_support]
    exact (SumOf.sum _ sparse_unit).mono (by simpa [hammingNorm] using h)

/-- A short sum of entries of a list and of noise is a sparse codeword, up to a short sum of noise. -/
theorem SumOf.exists_sparse {G : ι → V} (h : SumOf (Set.range G ∪ A) u x) :
    ∃ e y, Sparse u e ∧ SumOf A u y ∧ x = codeword G e + y := by
  obtain ⟨f, mem, rfl⟩ := h.exists_terms
  have each (j) : ∃ e y, Sparse 1 e ∧ SumOf A 1 y ∧ f j = codeword G e + y := by
    obtain absent | ⟨i, entry⟩ | noise := mem j
    · exact ⟨0, 0, .zero _, .zero _, by simp [absent]⟩
    · exact ⟨unit i, 0, sparse_unit i, .zero _, by simp [entry]⟩
    · exact ⟨0, f j, .zero _, .of_mem noise, by simp⟩
  choose e y he hy eq using each
  exact ⟨∑ j, e j, ∑ j, y j, by simpa using sum_univ he, by simpa using sum_univ hy,
    by simp only [eq, codeword_sum, Finset.sum_add_distrib]⟩

/-! ## Representations -/

/-- A *representation* forms a value from a list. It is short if it adds up at most `u` entries and fixed noise terms. -/
abbrev Short (noise : Set V) (u : ℕ) (F : (ι → V) → V) : Prop :=
  SumOf ((Set.range fun i Λ => Λ i) ∪ (fun J _ => J) '' noise) u F

section
omit [Module F2 V] [Fintype ι] [Fintype κ]

theorem short_entry (i : ι) : Short A 1 fun Λ => Λ i := .of_mem (.inl ⟨i, rfl⟩)

theorem short_noise (h : x ∈ A) : Short A 1 fun _ : ι → V => x := .of_mem (.inr ⟨x, h, rfl⟩)

/-- A representation on a part of the list. -/
theorem Short.within {F : (ι → V) → V} (h : Short A u F) (place : ι → κ) : Short A u fun Λ => F fun i => Λ (place i) :=
  h.map (fun F (Λ : κ → V) => F fun i => Λ (place i)) (fun _ _ => rfl) <| by
    rintro _ (⟨i, rfl⟩ | ⟨J, hJ, rfl⟩)
    exacts [.inl ⟨place i, rfl⟩, .inr ⟨J, hJ, rfl⟩]

end

theorem Short.exists_sparse {F : (ι → V) → V} (h : Short A u F) :
    ∃ e J, Sparse u e ∧ SumOf A u J ∧ F = fun Λ => codeword Λ e + J := by
  obtain ⟨e, N, he, hN, rfl⟩ := SumOf.exists_sparse h
  have constants := Set.image_nsmul (Pi.constAddMonoidHom (ι → V) V) (insert 0 A) u
  rw [Set.image_insert_eq] at constants
  obtain ⟨J, hJ, rfl⟩ := constants.ge hN
  exact ⟨e, J, he, hJ, funext fun Λ => congrArg (· + J) (codeword_at _ e Λ)⟩

end OneHardCode.Planting
