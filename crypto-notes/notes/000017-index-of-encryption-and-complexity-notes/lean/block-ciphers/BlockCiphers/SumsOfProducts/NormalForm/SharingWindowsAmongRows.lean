import BlockCiphers.SumsOfProducts.NormalForm.ColumnsSharedAmongRows
import BlockCiphers.SumsOfProducts.NormalForm.SectionsFromCaching
import BlockCiphers.SumsOfProducts.NormalForm.WindowsOfProductShape
import Foundations.Math.Linear

/-! A section for the symbols of a family of product shape gives two new families: `lists`, from the spaces that its
rows store, and `fibres`, from the spans of its shares. Given a list code, the tensor product of the sections over
all positions shares the windows among the rows (`SpannedBy.isSharing`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open Finset Module

/-- Suppose the marked digits form a fraction at most `1 / (a b)` of all digits. Then the places at which more
than a fraction `1 / a` of the digits is marked form a fraction at most `1 / b` of all places. -/
theorem card_heavy_le {l β a b : ℕ} (hb : 0 < b) (A : Fin l × Fin β → Prop) [DecidablePred A]
    (h : a * b * #{x | A x} ≤ l * β) : #{i | β < a * #{d | A (i, d)}} ≤ l / b := by
  set B : Finset (Fin l) := {i | β < a * #{d | A (i, d)}}
  have hsum : ∑ i, #{d | A (i, d)} = #{x | A x} := by
    simp only [card_filter, Fintype.sum_prod_type]
  have hB : #B * (β + 1) ≤ a * #{x | A x} := by
    rw [← hsum, mul_sum]
    exact (card_nsmul_le_sum B _ (β + 1) fun i hi => (mem_filter.1 hi).2).trans (sum_le_sum_of_subset (subset_univ B))
  refine (Nat.le_div_iff_mul_le hb).2 (Nat.le_of_mul_le_mul_right (c := β + 1) ?_ β.succ_pos)
  nlinarith [Nat.mul_le_mul_right b hB]

namespace Family

variable {X : Type} {l W D : ℕ} (𝓕 : Family X l W) (u : 𝓕.Fr → Fin l → 𝓕.Sy → Fin D → Fin W → F2)

/-- The spaces of the family are spanned by the vectors `u φ i a k`. -/
def SpannedBy : Prop := ∀ φ i a, ∀ f ∈ 𝓕.U φ i a, ∃ c : Fin D → F2, f = ∑ k, c k • u φ i a k

/-- The family that keeps the frames and assigns to the symbol `t` the sum of the images of `V t` under the
maps `e_a ↦ u φ i a k`. -/
def images {T : Type} [Fintype T] [Nonempty T] (V : T → Submodule F2 (𝓕.Sy → F2)) (z : ℕ) : Family X l W where
  Fr := 𝓕.Fr
  Sy := T
  π := 𝓕.π
  R := 𝓕.R
  U φ i t := Submodule.map₂ (bilinOf (flip (u φ i))) ⊤ (V t)
  z := z

theorem tensor_sum {ι : Type} [Fintype ι] (φ : 𝓕.Fr) (f : Fin l → ι → Fin W → F2) (r : X → F2) :
    𝓕.tensor φ (fun i => ∑ k, f i k) r = ∑ k : Fin l → ι, 𝓕.tensor φ (fun i => f i (k i)) r := by
  funext x
  simp only [tensor, Finset.sum_apply, Fintype.prod_sum, sum_mul]

variable {𝓕 u}

theorem Bounded.images {S n n' E M z : ℕ} (h : 𝓕.Bounded S n D M) {T : Type} [Fintype T] [Nonempty T]
    {V : T → Submodule F2 (𝓕.Sy → F2)} (hT : Fintype.card T ≤ n') (hV : ∀ t, finrank F2 (V t) ≤ E) :
    (𝓕.images u V z).Bounded S n' (D * E) M where
  card_fr := h.card_fr
  card_sy := hT
  finrank_U _ _ t := (finrank_map₂_le _ _ _).trans (Nat.mul_le_mul (by simp) (hV t))
  finite_R := h.finite_R
  finrank_R := h.finrank_R

/-- Each factor of a spanning tensor of the window of `j` is obtained by applying a linear map to the unit
vector of `j i`; at a place that is not exceptional this map is a column map. -/
theorem SpannedBy.exists_map [DecidableEq 𝓕.Sy] (hu : 𝓕.SpannedBy u) {φ : 𝓕.Fr} {Z : Finset (Fin l)}
    {j : Fin l → 𝓕.Sy} {f : Fin l → Fin W → F2} (hf : ∀ i ∉ Z, f i ∈ 𝓕.U φ i (j i)) (i : Fin l) :
    ∃ g : (𝓕.Sy → F2) →ₗ[F2] (Fin W → F2), f i = g (Pi.single (j i) 1) ∧
      (i ∉ Z → ∃ c, g = bilinOf (flip (u φ i)) c) := by
  by_cases hi : i ∈ Z
  · exact ⟨(LinearMap.proj (j i)).smulRight (f i), by simp, fun h => absurd hi h⟩
  · obtain ⟨c, hc⟩ := hu φ i _ _ (hf i hi)
    exact ⟨_, hc.trans (bilinOf_single (flip (u φ i)) c _).symm, fun _ => ⟨c, rfl⟩⟩

theorem tensor_mem_window_images {T : Type} [Fintype T] [Nonempty T] {V : T → Submodule F2 (𝓕.Sy → F2)} {z : ℕ}
    {φ : 𝓕.Fr} {Z : Finset (Fin l)} (hZ : #Z ≤ z) {g : Fin l → (𝓕.Sy → F2) →ₗ[F2] (Fin W → F2)}
    (hg : ∀ i ∉ Z, ∃ c, g i = bilinOf (flip (u φ i)) c) {t : Fin l → T} {v : Fin l → 𝓕.Sy → F2}
    (hv : ∀ i ∉ Z, v i ∈ V (t i)) {r : X → F2} (hr : r ∈ 𝓕.R φ) :
    𝓕.tensor φ (fun i => g i (v i)) r ∈ (𝓕.images u V z).window t := by
  refine Submodule.subset_span ⟨φ, Z, _, r, hZ, fun i hi => ?_, hr, rfl⟩
  obtain ⟨c, hc⟩ := hg i hi
  rw [hc]
  exact Submodule.apply_mem_map₂ _ Submodule.mem_top (hv i hi)

variable {P S Cl : Type} [DecidableEq 𝓕.Sy] [Fintype P] [DecidableEq P] [Fintype Cl] [Nonempty Cl]
  {q β a : ℕ} [NeZero q]

variable (u) in
/-- The family of lists, in which a symbol consists of the code symbols of a row at a single place. -/
def lists (σ : Section 𝓕.Sy P q β a Cl) (z : ℕ) : Family X l W := 𝓕.images u σ.D z

variable (u) in
/-- The family of fibre windows, in which a symbol is a pair of a column and a class value at a single place. -/
def fibres (σ : Section 𝓕.Sy P q β a Cl) : Family X l W :=
  𝓕.images u (fun t : 𝓕.Sy × Cl =>
    Submodule.span F2 (Set.range fun x : P × (Fin β → Option (Fin q)) => σ.z t.1 t.2 x.1 x.2)) 𝓕.z

/-- The code symbols that the row `w` has at place `i`. -/
def rowWord (code : S → Fin l × Fin β → Fin q) (w : P → S) (i : Fin l) : P → Fin β → Fin q :=
  fun p d => code (w p) (i, d)

/-- The windows of the family are shared among the rows by the tensor product, over the places, of the sections. -/
theorem SpannedBy.isSharing [Fintype S] (hu : 𝓕.SpannedBy u) (σ : Section 𝓕.Sy P q β a Cl) {b L : ℕ} (hb : 0 < b)
    (code : S → Fin l × Fin β → Fin q)
    (hcode : ∀ ω : Fin l × Fin β → Option (Fin q), #{s | l * β < a * b * #{x | ω x = some (code s x)}} ≤ L) :
    IsSharing L 𝓕.window (fun j w i => σ.cl (j i) (rowWord code w i))
      (fun w => (lists u σ (𝓕.z + l / b)).window (rowWord code w))
      fun j c => (fibres u σ).window fun i => (j i, c i) := by
  intro j c p
  refine Submodule.span_le.2 ?_
  rintro _ ⟨φ, Z, f, r, hZ, hf, hr, rfl⟩
  choose g hfg hg using hu.exists_map hf
  have hsum : f = fun i => ∑ ω, g i (σ.z (j i) (c i) p ω) := funext fun i => by rw [← map_sum, σ.sum_z, hfg]
  rw [hsum, tensor_sum]
  refine Submodule.sum_mem _ fun ω _ => mem_shared (le_trans ?_ (hcode fun x => ω x.1 x.2))
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun s hs => ?_) (Set.toFinite _)
  by_contra hagree
  refine hs ⟨tensor_mem_window_images hZ hg
    (fun i _ => Submodule.subset_span (Set.mem_range_self (p, ω i))) hr, ?_⟩
  simp only [SetLike.mem_coe, Submodule.mem_iInf]
  rintro w rfl rfl
  have hB := card_heavy_le hb (fun x => ω x.1 x.2 = some (code (w p) x)) (by simpa using hagree)
  refine tensor_mem_window_images ((card_union_le Z _).trans (Nat.add_le_add hZ hB))
    (fun i hi => hg i (notMem_union.1 hi).1) (fun i hi => σ.z_mem _ _ _ _ ?_) hr
  exact not_lt.1 fun h => (notMem_union.1 hi).2 (mem_filter.2 ⟨mem_univ i, h⟩)

end Family

end Pke.NormalForm
