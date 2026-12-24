import NearLinearGoldreich.Identity.Sorting
import NearLinearGoldreich.Rounds.Grid
import ThreeXors.Pads.TwoPartDecomposition.FunctionsOfView

/-! # On the grid, the factors ignore disjoint sets

Any function of the h parities at a point is a sum of products with one lookup in each direction. For one such product, sort
each axis by its own pointer. Then factor t ignores e bits of part t of the address. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Rounds
open Finset Function Pke Pke.Keys Pke.NormalForm

variable {h v e K : ℕ}

/-- The index of a product: a string on which Dec is 1, and one pointer for each direction. -/
abbrev Product (Dec : V h → F2) (K : ℕ) : Type := {o // Dec o = 1} × (Fin h → Fin K)

theorem card_product_le (Dec : V h → F2) : Fintype.card (Product Dec K) ≤ (2 * K) ^ h := by
  rw [Fintype.card_prod, mul_pow]
  exact Nat.mul_le_mul ((Fintype.card_subtype_le _).trans_eq (by simp)) (by simp)

/-- Write Dec as a sum of indicators, add the constants of an indicator to the first lookups, and multiply out. -/
theorem multiply_out [NeZero K] (Dec : V h → F2) (u : Fin h → Fin K → F2) :
    Dec (fun t => ∑ a, u t a) = ∑ w : Product Dec K, ∏ t, (u t (w.2 t) + if w.2 t = 0 then w.1.1 t + 1 else 0) := by
  have indicator (o : V h) : ∑ w : Fin h → Fin K, ∏ t, (u t (w t) + if w t = 0 then o t + 1 else 0) =
      if (fun t => ∑ a, u t a) = o then 1 else 0 := by
    rw [← Fintype.prod_sum fun t a => u t a + if a = 0 then o t + 1 else 0, ← F2.prod_add_add_one]
    exact prod_congr rfl fun t _ => by simp [sum_add_distrib, add_assoc]
  simp only [Fintype.sum_prod_type, indicator]
  rw [← sum_subtype (univ.filter (Dec · = 1)) (by simp) fun o => if (fun t => ∑ a, u t a) = o then (1 : F2) else 0, sum_ite_eq]
  simpa using F2.eq_ite _

/-- The address, with each part sorted by the pointer that w chooses for it. -/
def sorted (p : Wiring (v + e) v K) (w : Fin h → Fin K) (α : Grid h (v + e)) (c : Fin h × (Fin (v + 1) ⊕ Fin e)) : F2 :=
  Sum.elim (Sorting.coordinates (p (w c.1)) (α c.1)).1 (Sorting.coordinates (p (w c.1)) (α c.1)).2 c.2

/-- The bits of a sorted address that a lookup in the direction t ignores. -/
def ignored (v e : ℕ) (t : Fin h) : Finset (Fin h × (Fin (v + 1) ⊕ Fin e)) := univ.image fun k => (t, .inr k)

theorem card_ignored (t : Fin h) : #(ignored v e t) = e := by
  rw [ignored, card_image_of_injective _ fun _ _ same => by simpa using same, card_univ, Fintype.card_fin]

theorem ignored_disjoint : Pairwise fun t t' : Fin h => Disjoint (ignored v e t) (ignored v e t') := fun t t' ne =>
  disjoint_left.2 fun c hc hc' => by
    obtain ⟨_, -, rfl⟩ := mem_image.1 hc
    obtain ⟨_, -, same⟩ := mem_image.1 hc'
    exact ne (congrArg Prod.fst same).symm

/-- The other bits determine the line and the pointer. -/
theorem lookup_ignores (p : Wiring (v + e) v K) (w : Fin h → Fin K) (t : Fin h) (G : Grid h (v + e) → V v → F2) :
    ∃ φ ∈ Bl (ignored v e t), ∀ α, G (update α t 0) (p (w t) (α t)) = φ (sorted p w α) := by
  have determined : (fun α => G (update α t 0) (p (w t) (α t))) ∈ Via fun α => zeroOn (ignored v e t) (sorted p w α) := fun α β same => by
    have agree (c) (hc : c ∉ ignored v e t) : sorted p w α c = sorted p w β c := by simpa [zeroOn, hc] using congrFun same c
    have first (u : Fin h) : (Sorting.coordinates (p (w u)) (α u)).1 = (Sorting.coordinates (p (w u)) (β u)).1 :=
      funext fun k => agree (u, .inl k) (by simp [ignored])
    refine congrArg₂ G (funext fun u => ?_) (Sorting.pointer_eq _ (first t))
    by_cases hu : u = t
    · rw [hu, update_self, update_self]
    · rw [update_of_ne hu, update_of_ne hu]
      exact Sorting.coordinates_injective _ (Prod.ext (first u) (funext fun k => agree (u, .inr k) (by simp [ignored, Ne.symm hu])))
  obtain ⟨Φ, eq⟩ := Via.exists_eq determined
  exact ⟨fun x => Φ (zeroOn (ignored v e t) x), by simpa using Bl.comp_zeroOn (f := Φ) (W := ∅) (by simp) (ignored v e t), eq⟩

/-- A function of the parities on the grid has the form that Proposition 9.1 asks for. -/
theorem exists_expansion [NeZero K] (Dec : V h → F2) (p : Wiring (v + e) v K) (σ : Fin h → Grid h (v + e) → Secrets v K) :
    ∃ φ : Product Dec K → Fin h → Table _, (∀ w t, φ w t ∈ Bl (ignored v e t)) ∧
      ∀ α, Dec (alongLines p σ α) = ∑ w, ∏ t, φ w t (sorted p w.2 α) := by
  choose φ blind eq using fun (w : Product Dec K) t =>
    lookup_ignores p w.2 t fun line x => σ t line (w.2 t) x + if w.2 t = 0 then w.1.1 t + 1 else 0
  exact ⟨φ, blind, fun α => (multiply_out Dec fun t a => σ t (update α t 0) a (p a (α t))).trans
    (sum_congr rfl fun w _ => prod_congr rfl fun t _ => eq w t α)⟩

theorem hasCirc_sorted {Z : ℕ} (large : 64 ≤ Z) (few : 2 ^ (v + e) ≤ Z) (w : Fin h → Fin K) (α : Grid h (v + e)) (c) :
    HasCirc (fun p : Wiring (v + e) v K => sorted p w α c) (Z ^ 9) :=
  IsProj.comp_circ (g := fun x : V (v + 1) × V e => Sum.elim x.1 x.2 c.2) (by cases c.2 <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop)
    ((Sorting.hasCirc_coordinates large few (α c.1)).comp_proj (f := fun p : Wiring (v + e) v K => p (w c.1)) (by fun_prop))

end NearLinearGoldreich.Rounds
