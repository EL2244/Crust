import ShannonKEM.SquareRootBound.Trial.RecombiningRows
import ShannonKEM.Background.BinomialSums
/-! This file proves that any two vectors of weight `t` differ by a permutation of the positions
(`shuffle`), so that a uniformly random permutation turns any one of them into a uniformly random
vector of weight `t` (`avg_perm`). It also counts these vectors: with `n` positions there are
`n.choose t` of them (`card_ofWeight`). -/
noncomputable section
namespace ShannonKEM
open Classical Sum
variable {α β κ μ : Type} {t : ℕ}
instance : Nonempty (κ ↪ κ) := ⟨⟨id, fun _ _ => id⟩⟩
theorem inj_of_le [Finite α] [Finite β] (h : Nat.card α ≤ Nat.card β) : Nonempty (α ↪ β) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  exact Function.Embedding.nonempty_of_card_le (by simpa using h)
variable [Fintype κ] [Fintype μ]
theorem cast_card_subtype (p : κ → Prop) : (Nat.card {j // p j} : ℚ) = ∑ j, ind (p j) := by
  simp [ind, Fintype.card_subtype]
/-- The weight of a vector, as a sum of indicators. -/
theorem wt_iff (e : κ → Bit) : Nat.card {j // e j = 1} = t ↔ (∑ j, ind (e j = 1)) = (t : ℚ) := by
  rw [← cast_card_subtype, Rat.natCast_inj]
/-- Any two vectors of weight `t` differ by a permutation of the positions. -/
theorem shuffle (e e' : OfWeight κ t) : ∃ g : κ ↪ κ, ∀ j, e.1 (g.1 j) = e'.1 j := by
  have same (c : Bit) : Nat.card {j // e'.1 j = c} = Nat.card {j // e.1 j = c} := by
    rcases F01 c with rfl | rfl
    · have zero : ∀ b : Bit, b = 0 ↔ ¬ b = 1 := by decide
      refine Rat.natCast_inj.1 ?_
      rw [cast_card_subtype, cast_card_subtype]
      simp only [zero, ind_not, Finset.sum_sub_distrib, (wt_iff _).1 e.2, (wt_iff _).1 e'.2]
    · exact e'.2.trans e.2.symm
  let g c := (Finite.card_eq.1 (same c)).some
  exact ⟨(Equiv.ofFiberEquiv g).toEmbedding, Equiv.ofFiberEquiv_map g⟩
/-- Let `Φ` depend on a vector and a choice of positions, and not change when both are permuted.
Then for a uniform choice of positions, a fixed vector is as good as a uniform one. -/
theorem sym (Φ : OfWeight μ t → (κ ↪ μ) → ℚ) (h : ∀ (g : μ ↪ μ) e e', (∀ j, e.1 (g.1 j) = e'.1 j) → ∀ σ, Φ e (σ.trans g) = Φ e' σ) (e : OfWeight μ t) :
    avg (Φ e) = avg fun σ => avg fun w => Φ w σ := by
  have : Nonempty (OfWeight μ t) := ⟨e⟩
  rw [avg_comm, ← avg_const (α := OfWeight μ t) (avg (Φ e))]
  refine avg_congr fun w => ?_
  obtain ⟨g, hg⟩ := shuffle e w
  rw [← Unif.of_inj (φ := fun σ : κ ↪ μ => σ.trans g) (fun a b q => Function.Embedding.ext fun j => g.injective (DFunLike.congr_fun q j)) (Φ e)]
  exact avg_congr (h g e w hg)
/-- All errors of `e`, that is, all its ones, lie in the positions chosen by `σ`. -/
def Covers (e : μ → Bit) (σ : κ → μ) : Prop := ∀ l, e l = 1 → ∃ j, σ j = l
/-- Positions that cover the errors carry the whole weight. -/
theorem wt_comp {e : μ → Bit} (σ : κ ↪ μ) (h : Covers e σ.1) : (∑ j, ind (e j = 1)) = ∑ j, ind (e (σ.1 j) = 1) :=
  (Fintype.sum_of_injective σ.1 σ.2 _ _ (fun b q => ind_neg (mt (h b) q)) fun _ => rfl).symm
/-- The vector `e`, restricted to positions that cover its errors. -/
def OfWeight.pull (e : OfWeight μ t) (σ : κ ↪ μ) (h : Covers e.1 σ.1) : OfWeight κ t := ⟨e.1 ∘ σ.1, (wt_iff _).2 ((wt_comp σ h).symm.trans ((wt_iff _).1 e.2))⟩
/-- An inner product with `e` can be computed on any positions that cover its errors. -/
theorem dot_comp {e : μ → Bit} (σ : κ ↪ μ) (h : Covers e σ.1) (x : μ → Bit) : x ⬝ᵥ e = (x ∘ σ.1) ⬝ᵥ (e ∘ σ.1) :=
  (Fintype.sum_of_injective σ.1 σ.2 _ (fun b => x b * e b)
    (fun b q => by rw [ne1 (mt (h b) q), mul_zero]) fun _ => rfl).symm
/-- A permutation covers all errors. -/
theorem clean_perm (e : κ → Bit) (σ : κ ↪ κ) : Covers e σ.1 := fun l _ => Finite.surjective_of_injective (f := σ.1) σ.2 l
/-- A uniform permutation turns any vector of weight `t` into a uniform one. -/
theorem avg_perm (f : (κ → Bit) → ℚ) (e : OfWeight κ t) : (avg fun σ : κ ↪ κ => f (e.1 ∘ σ.1)) = avg fun w : OfWeight κ t => f w.1 := by
  rw [sym (fun w σ => f (w.1 ∘ σ.1)) (fun g e e' h σ => congrArg f (funext fun j => h _)) e]
  refine (avg_congr fun σ => ?_).trans (avg_const _)
  exact Unif.of_inj (φ := fun w : OfWeight κ t => w.pull σ (clean_perm _ _)) (fun a b q => Subtype.ext (funext fun l => by
    obtain ⟨j, rfl⟩ := Finite.surjective_of_injective (f := σ.1) σ.2 l; exact congrFun (congrArg Subtype.val q) j)) fun w => f w.1

/-- The number of vectors of weight `t`. -/
theorem card_ofWeight : Nat.card (OfWeight κ t) = (Nat.card κ).choose t := by
  let ones : (κ → Bit) ≃ Finset κ :=
    { toFun e := Finset.univ.filter (e · = 1)
      invFun s j := if j ∈ s then 1 else 0
      left_inv e := funext fun j => by rcases F01 (e j) with h | h <;> simp [h]
      right_inv s := by ext; simp }
  rw [Nat.card_eq_fintype_card (α := κ), ← Fintype.card_finset_len, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (ones.subtypeEquiv fun e => by simp [ones, Fintype.card_subtype])
end ShannonKEM
