import ThresholdCircuits.Polynomial.Transference
import ThresholdCircuits.Networks.Heights

/-!
# Symmetric tensors

A homogeneous polynomial of degree `N` in the entries of `A` is a linear function of `N` copies of `A` side by side.
That tensor is symmetric in the copies. An entry of a symmetric tensor depends only on how often each index occurs, so
the symmetric tensors have dimension polynomial in `N`, and transference loses only a polynomial factor on them.
-/

noncomputable section

namespace ThresholdCircuits.Auxiliary

open Finset Transference

variable {O R : Type} {N : ℕ}

/-- A tensor with `N` indices in `O`, and entries in `R`. -/
abbrev Tensor (N : ℕ) (O R : Type) : Type := (Fin N → O) → R

/-- The order of the indices does not matter. -/
def IsSymmetric (T : Tensor N O R) : Prop := ∀ (π : Equiv.Perm (Fin N)) (o : Fin N → O), T (fun i => o (π i)) = T o

/-- `N` copies of `A` side by side. -/
def power [CommRing R] (N : ℕ) (A : O → R) : Tensor N O R := fun o => ∏ i, A (o i)

theorem isSymmetric_power [CommRing R] (A : O → R) : IsSymmetric (power N A) :=
  fun π o => Equiv.prod_comp π fun i => A (o i)

variable [Fintype O]

/-- The value of the integer functional `F` at the tensor `T`. -/
def pairing [CommRing R] (F : Tensor N O ℤ) (T : Tensor N O R) : R := ∑ o, F o * T o

/-- A symmetric tensor is determined by `(N + 1) ^ |O|` of its entries. -/
theorem exists_coordinates [Nonempty O] (N : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (type : (Fin N → O) → ι) (pick : ι → Fin N → O),
      Fintype.card ι = (N + 1) ^ Fintype.card O ∧
      ∀ {R : Type} {T : Tensor N O R}, IsSymmetric T → (T ∘ pick) ∘ type = T := by
  classical
  let type (o : Fin N → O) (s : O) : Fin (N + 1) :=
    ⟨histogram o s, Nat.lt_succ_of_le ((card_le_univ _).trans (Fintype.card_fin N).le)⟩
  refine ⟨O → Fin (N + 1), inferInstance, type, Function.invFun type, by simp, fun symm => funext fun o => ?_⟩
  have same : type (Function.invFun type (type o)) = type o := Function.invFun_eq ⟨o, rfl⟩
  obtain ⟨π, hπ⟩ := exists_perm_of_histogram (o := o) (o' := Function.invFun type (type o))
    (funext fun s => (congrArg Fin.val (congrFun same s)).symm)
  rw [← symm π o, funext hπ]
  rfl

/-- **Transference for symmetric tensors.** Suppose that no integer functional of norm at most `s` separates `w` from
`𝒢`. Then `w` has a binary expansion whose digits are close to small combinations of polynomially many members of
`𝒢`. -/
theorem exists_binary_expansion [Nonempty O] (ν : Seminorm ℝ (Tensor N O ℝ)) {𝒢 : Set (Tensor N O ℤ)}
    {w : Tensor N O ℤ} {dim j₀ : ℕ} {s δ B : ℝ} (hdim : dim = (N + 1) ^ Fintype.card O) (hs : 0 < s) (hB : 0 ≤ B)
    (hj₀ : 0 < j₀) (hδ : 4 * (dim : ℝ) ^ 4 < s * δ) (h𝒢 : ∀ g ∈ 𝒢, IsSymmetric g ∧ ν (toReal g) ≤ B)
    (hw : IsSymmetric w ∧ ν (toReal w) ≤ 2 ^ j₀ * δ)
    (inseparable : ∀ F, (∀ T, IsSymmetric T → |pairing F T| ≤ s * ν T) → (∀ g ∈ 𝒢, pairing F g = 0) →
      pairing F w = 0) :
    ∃ D ≤ dim, ∃ (G : Fin D → Tensor N O ℤ) (Z : Fin j₀ → Tensor N O ℤ) (Y : Fin j₀ → Tensor N O ℝ),
      (∀ i, G i ∈ 𝒢) ∧ (∀ o, ∑ j : Fin j₀, 2 ^ (j : ℕ) * Z j o = w o) ∧
      ∀ j, (∃ c : Fin D → ℝ, ∀ o, Y j o = ∑ i, c i * G i o) ∧
        ν (Y j) ≤ 3 * (dim * B) ∧ ν (toReal (Z j) - Y j) ≤ 3 * δ := by
  classical
  obtain ⟨ι, _, type, pick, card, restore⟩ := exists_coordinates (O := O) N
  obtain rfl := hdim.trans card.symm
  have norm_eq {g : Tensor N O ℤ} (h : IsSymmetric g) : ν (toReal (g ∘ pick) ∘ type) = ν (toReal g) :=
    congrArg (fun g => ν (toReal g)) (restore h)
  -- A functional on the coordinates is also a functional on all tensors.
  let extend (F : ι → ℤ) : Tensor N O ℤ := fun o => ∑ h, if pick h = o then F h else 0
  have pairing_extend {R : Type} [CommRing R] (F : ι → ℤ) (T : Tensor N O R) :
      pairing (extend F) T = ∑ h, F h * T (pick h) := by
    simp only [pairing, extend, Int.cast_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun h _ => by simp [apply_ite (Int.cast : ℤ → R)]
  obtain ⟨D, hD, G, Z, Y, mem, sum, digits⟩ := Transference.exists_binary_expansion (ν.comp (.funLeft ℝ ℝ type))
    (𝒢 := (· ∘ pick) '' 𝒢) (w := w ∘ pick) hs hδ hB
    (by rintro _ ⟨g, hg, rfl⟩; exact (norm_eq (h𝒢 g hg).1).trans_le (h𝒢 g hg).2) hj₀ ((norm_eq hw.1).trans_le hw.2)
    fun F short zero => (pairing_extend F w).symm.trans <| inseparable _
      (fun T symm => pairing_extend F T ▸ (short (T ∘ pick)).trans_eq congr(s * ν $(restore symm)))
      fun g hg => (pairing_extend F g).trans (zero _ ⟨g, hg, rfl⟩)
  choose g hg eq using mem
  refine ⟨D, hD, g, fun j => Z j ∘ type, fun j => Y j ∘ type, hg, fun o => ?_, fun j => ⟨?_, (digits j).2⟩⟩
  · rw [← restore hw.1, ← sum]
    simp [Finset.sum_apply]
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (digits j).1
    have entry (i o) : G i (type o) = g i o := eq i ▸ congrFun (restore (h𝒢 _ (hg i)).1) o
    exact ⟨c, fun o => by simp [← hc, Finset.sum_apply, entry]⟩

end ThresholdCircuits.Auxiliary
