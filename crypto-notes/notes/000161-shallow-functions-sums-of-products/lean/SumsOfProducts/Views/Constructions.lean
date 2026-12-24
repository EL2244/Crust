import SumsOfProducts.Views.TensorFamilies
import SumsOfProducts.Views.Codes
import SumsOfProducts.SharedSpaces
import Shared.LinearAlgebra.Subspaces

/-!
# Small views, the first family, pooling and helpers (Lemma 11.2)

A view is small because on most axes it allows only a small space of functions. Players are pooled by putting their
charts side by side. A helper keeps a few of a player's axes and sees everything along the others, so it misses a tensor
only if too many of the axes that it keeps are exceptional.
-/

noncomputable section

namespace SumsOfProducts.TensorFamily

open Module Finset Submodule

variable {X : Type} {W l Q N E z : ℕ} {F : TensorFamily X W l}

theorem mem_view {a : F.Word} (φ : F.Chart) (Z : Finset (Fin l)) {r : X → 𝔽₂} {f : Fin l → Fin W → 𝔽₂}
    (few : #Z ≤ F.tolerance) (hr : r ∈ F.rest φ) (allowed : ∀ i ∉ Z, f i ∈ F.allowed φ i (a i)) :
    r * ∏ i, f i ∘ F.position φ i ∈ F.view a :=
  subset_span ⟨φ, Z, few, r, hr, f, allowed, rfl⟩

/-- The functions in `U`, read along the axis `i` of the chart `φ`. -/
def along (F : TensorFamily X W l) (φ : F.Chart) (i : Fin l) (U : View (Fin W)) : View X :=
  U.map (LinearMap.funLeft 𝔽₂ 𝔽₂ (F.position φ i))

theorem comp_mem_along {φ : F.Chart} {i : Fin l} {U : View (Fin W)} {f : Fin W → 𝔽₂} (h : f ∈ U) :
    f ∘ F.position φ i ∈ F.along φ i U := ⟨f, h, rfl⟩

theorem finrank_along_le_side (φ : F.Chart) (i : Fin l) (U : View (Fin W)) : finrank 𝔽₂ (F.along φ i U) ≤ W :=
  (finrank_map_le _ U).trans (U.finrank_le.trans_eq (finrank_fin_fun 𝔽₂))

variable [Fintype X]

theorem finrank_mul_le (U V : View X) : finrank 𝔽₂ (U * V : View X) ≤ finrank 𝔽₂ U * finrank 𝔽₂ V := by
  rw [← mulMap_range, ← finrank_tensorProduct]
  exact LinearMap.finrank_range_le _

theorem finrank_prod_le {ι : Type} (T : Finset ι) (U : ι → View X) :
    finrank 𝔽₂ (∏ i ∈ T, U i : View X) ≤ ∏ i ∈ T, finrank 𝔽₂ (U i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty, one_eq_span]
    exact (finrank_span_le_card _).trans (by simp)
  | insert i T hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (finrank_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

/-- The tensors with one chart and one exceptional set lie in a product of small spaces. -/
theorem Bounded.finrank_tensors (h : F.Bounded Q N E z) (hW : 0 < W) (hE : 0 < E) (a : F.Word) (φ : F.Chart)
    {Z : Finset (Fin l)} (few : #Z ≤ z) :
    finrank 𝔽₂ (span 𝔽₂ (F.tensors a φ Z)) ≤ finrank 𝔽₂ (F.rest φ) * (W ^ z * E ^ l) := by
  let U (i : Fin l) : View (Fin W) := if i ∈ Z then ⊤ else F.allowed φ i (a i)
  have inside : span 𝔽₂ (F.tensors a φ Z) ≤ F.rest φ * ∏ i, F.along φ i (U i) := span_le.2 <| by
    rintro _ ⟨r, hr, f, allowed, rfl⟩
    refine mul_mem_mul hr (prod_mem_prod fun i _ => comp_mem_along ?_)
    by_cases hi : i ∈ Z <;> simp [U, hi, allowed]
  have small : ∀ i ∈ Zᶜ, finrank 𝔽₂ (F.along φ i (U i)) ≤ E := fun i hi => by
    rw [show U i = F.allowed φ i (a i) from ite_eq_right (mem_compl.1 hi)]
    exact (finrank_map_le _ _).trans (h.allowed φ i (a i))
  refine (finrank_mono inside).trans <|
    (finrank_mul_le _ _).trans (Nat.mul_le_mul_left _ ((finrank_prod_le _ _).trans ?_))
  rw [← prod_mul_prod_compl Z]
  exact Nat.mul_le_mul
    ((prod_le_pow_card _ _ _ fun i _ => finrank_along_le_side φ i _).trans (Nat.pow_le_pow_right hW few))
    ((prod_le_pow_card _ _ _ small).trans (Nat.pow_le_pow_right hE ((card_le_univ _).trans_eq (Fintype.card_fin l))))

/-- Lemma 11.2(a). The views are small. -/
theorem Bounded.finrank_view (h : F.Bounded Q N E z) (hW : 0 < W) (hE : 0 < E) (a : F.Word) :
    W ^ l * finrank 𝔽₂ (F.view a) ≤ 2 * Fintype.card X * Q * 2 ^ l * W ^ z * E ^ l := by
  let Shape := F.Chart × {Z : Finset (Fin l) // #Z ≤ F.tolerance}
  have inside : F.view a ≤ ⨆ k : Shape, span 𝔽₂ (F.tensors a k.1 k.2) :=
    span_le.2 fun g ⟨φ, Z, few, hg⟩ => mem_iSup_of_mem (φ, ⟨Z, few⟩) (subset_span hg)
  have shapes : Fintype.card Shape ≤ Q * 2 ^ l :=
    (Fintype.card_prod _ _).trans_le (Nat.mul_le_mul h.charts ((Fintype.card_subtype_le _).trans (by simp)))
  calc W ^ l * finrank 𝔽₂ (F.view a) ≤ ∑ k : Shape, W ^ l * finrank 𝔽₂ (span 𝔽₂ (F.tensors a k.1 k.2)) := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ ((finrank_mono inside).trans (finrank_iSup_le _))
    _ ≤ Fintype.card Shape * (2 * Fintype.card X * (W ^ z * E ^ l)) := sum_le_card_nsmul _ _ _ fun k _ => by
        refine (Nat.mul_le_mul_left _ (h.finrank_tensors hW hE a k.1 (k.2.2.trans h.tolerance))).trans ?_
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (h.rest k.1)
    _ ≤ _ := (Nat.mul_le_mul_right _ shapes).trans_eq (by ring)

/-- A unit vector of a grid is the product of unit vectors on the axes. -/
theorem prod_single_apply {ι Y : Type} [Fintype ι] [DecidableEq Y] (a x : ι → Y) :
    ∏ i, (Pi.single (a i) 1 : Y → 𝔽₂) (x i) = if x = a then 1 else 0 := by
  simp [Pi.single_apply, prod_boole, funext_iff]

/-- Lemma 11.2(b). In the plain grid, every input bit is in somebody's view. -/
theorem exists_grid [DecidableEq X] (hW : 0 < W) (h : W ^ l ≤ Fintype.card X) :
    ∃ F : TensorFamily X W l, F.Bounded 1 W 1 0 ∧ ∀ x, ∃ a, Pi.single x 1 ∈ F.view a := by
  obtain ⟨place⟩ : Nonempty (X ↪ (Fin l → Fin W) × Fin (Fintype.card X / W ^ l + 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (Nat.lt_mul_div_succ _ (Nat.pow_pos hW)).le)
  let F : TensorFamily X W l :=
    { Chart := Unit, Symbol := Fin W, tolerance := 0
      position := fun _ i x => (place x).1 i
      rest := fun _ => LinearMap.range (LinearMap.funLeft 𝔽₂ 𝔽₂ fun x => (place x).2)
      allowed := fun _ _ a => span 𝔽₂ {Pi.single a 1} }
  have line (f : Fin W → 𝔽₂) : finrank 𝔽₂ (span 𝔽₂ {f}) ≤ 1 := (finrank_span_le_card _).trans (by simp)
  refine ⟨F, ⟨Fintype.card_unit.le, (Fintype.card_fin W).le, fun _ _ _ => line _, fun φ => ?_, le_rfl⟩, fun x => ?_⟩
  · refine (Nat.mul_le_mul_left _ ((LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun 𝔽₂))).trans ?_
    have := Nat.mul_div_le (Fintype.card X) (W ^ l)
    rw [mul_add]
    omega
  · have factors : (Pi.single x 1 : X → 𝔽₂) = (fun y => (Pi.single (place x).2 1 : _ → 𝔽₂) (place y).2) *
        ∏ i, (Pi.single ((place x).1 i) 1 : _ → 𝔽₂) ∘ fun y => (place y).1 i := funext fun y => by
      simp only [Pi.mul_apply, Finset.prod_apply, Function.comp_apply, prod_single_apply]
      have same : y = x ↔ (place y).1 = (place x).1 ∧ (place y).2 = (place x).2 :=
        place.injective.eq_iff.symm.trans Prod.ext_iff
      by_cases axes : (place y).1 = (place x).1 <;> simp [Pi.single_apply, same, axes]
    rw [factors]
    exact ⟨(place x).1,
      mem_view (F := F) () ∅ le_rfl ⟨Pi.single (place x).2 1, rfl⟩ fun i _ => mem_span_singleton_self _⟩

/-- Lemma 11.2(c). A new player can have the knowledge of `H` old ones. -/
theorem exists_pooled {H : ℕ} {F : Fin H → TensorFamily X W l} (h : ∀ i, (F i).Bounded Q N E z) :
    ∃ G : TensorFamily X W l, G.Bounded (H * Q) (N ^ H) E z ∧
      ∀ a : ∀ i, (F i).Word, ∃ b, ∀ i, (F i).view (a i) ≤ G.view b := by
  let G : TensorFamily X W l :=
    { Chart := Σ k, (F k).Chart, Symbol := ∀ k, (F k).Symbol, tolerance := z
      position := fun φ => (F φ.1).position φ.2
      rest := fun φ => (F φ.1).rest φ.2
      allowed := fun φ i a => (F φ.1).allowed φ.2 i (a φ.1) }
  have charts : Fintype.card (Σ k, (F k).Chart) ≤ H * Q := by
    simpa using sum_le_card_nsmul univ _ _ fun k _ => (h k).charts
  have symbols : Fintype.card (∀ k, (F k).Symbol) ≤ N ^ H := by
    simpa using prod_le_pow_card univ _ _ fun k _ => (h k).symbols
  refine ⟨G, ⟨charts, symbols, fun φ i a => (h φ.1).allowed _ _ _, fun φ => (h φ.1).rest _, le_rfl⟩,
    fun a => ⟨fun i k => a k i, fun k => span_mono ?_⟩⟩
  exact fun g ⟨φ, Z, few, hg⟩ => ⟨⟨k, φ⟩, Z, few.trans (h k).tolerance, hg⟩

/-- The family of Lemma 11.2(d). The chart `(φ, k)` keeps the axes of the helper `k`, and the other axes of `φ` go into
the rest of the grid. -/
abbrev keepAxes (F : TensorFamily X W l) {l' t : ℕ} (axes : Fin t → Fin l' ↪ Fin l) (z' : ℕ) : TensorFamily X W l' where
  Chart := F.Chart × Fin t
  Symbol := F.Symbol
  tolerance := z'
  position φ i := F.position φ.1 (axes φ.2 i)
  rest φ := F.rest φ.1 * ∏ i ∈ (univ.map (axes φ.2))ᶜ, F.along φ.1 i ⊤
  allowed φ i := F.allowed φ.1 (axes φ.2 i)

theorem Bounded.keepAxes (h : F.Bounded Q N E z) {l' t : ℕ} (axes : Fin t → Fin l' ↪ Fin l) (z' : ℕ) :
    (F.keepAxes axes z').Bounded (Q * t) N E z' where
  charts := by simpa using Nat.mul_le_mul_right t h.charts
  symbols := h.symbols
  allowed _ _ _ := h.allowed _ _ _
  tolerance := le_rfl
  rest φ := by
    have split : W ^ l' * W ^ #(univ.map (axes φ.2))ᶜ = W ^ l := by
      rw [← pow_add]
      exact congrArg _ (by simpa using card_add_card_compl (univ.map (axes φ.2)))
    refine (Nat.mul_le_mul_left _ ((finrank_mul_le _ _).trans (Nat.mul_le_mul_left _ ((finrank_prod_le _ _).trans
      (prod_le_pow_card _ _ _ fun i _ => finrank_along_le_side φ.1 i ⊤))))).trans (le_trans ?_ (h.rest φ.1))
    rw [← split, mul_comm (finrank _ _), mul_assoc]

/-- Lemmas 11.2(d) and 11.6. Every player has `t` helpers in one family, whose order is smaller by the factor `g`. -/
theorem Bounded.exists_helpers (h : F.Bounded Q N E z) {g b l' t : ℕ} (hg : 0 < g) (hb : 0 < b)
    (lower : g * l' ≤ l) (upper : l ≤ 2 * g * l') (ht : t ^ g ≤ 2 ^ l') (hz : 18 * b ^ 2 * z ≤ l) :
    ∃ G : TensorFamily X W l', G.Bounded (Q * t) N E (l' / b) ∧
      ∀ a, ∃ helper : Fin t → G.Word, IsShared g (F.view a) fun v => G.view (helper v) := by
  obtain ⟨axes, spread⟩ := Views.exists_spread_axes (b := b) hg lower upper ht
  refine ⟨F.keepAxes axes (l' / b), h.keepAxes axes _, fun a => ⟨fun k i => a (axes k i), span_mono ?_⟩⟩
  rintro _ ⟨φ, Z, few, r, hr, f, allowed, rfl⟩
  refine ⟨mem_view φ Z few hr allowed, le_trans (Set.ncard_le_ncard fun k missed => ?_)
    (spread Z ((Nat.mul_le_mul_left _ (few.trans h.tolerance)).trans hz))⟩
  refine Nat.lt_of_not_le fun tolerable => missed ?_
  rw [← prod_compl_mul_prod (univ.map (axes k)), ← mul_assoc, Finset.prod_map]
  exact mem_view (F := F.keepAxes axes (l' / b)) (φ, k) {i | axes k i ∈ Z}
    ((Nat.le_div_iff_mul_le hb).2 (by rwa [mul_comm]))
    (mul_mem_mul hr (prod_mem_prod fun i _ => comp_mem_along mem_top)) fun i hi => allowed _ (by simpa using hi)

end SumsOfProducts.TensorFamily
