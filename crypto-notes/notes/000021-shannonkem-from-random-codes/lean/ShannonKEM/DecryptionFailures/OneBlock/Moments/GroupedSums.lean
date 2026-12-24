import ShannonKEM.DecryptionFailures.Steps.BlockBounds
import ShannonKEM.Background.GroupedSums
/-! This file bounds a sum by grouping its terms according to a set of indices, such as a set of
inner blocks. The main result `grp` says that if each term is assigned a subset of a fixed set of
size `N`, and the terms assigned to any one subset of size `j` add up to at most `φ j`, then the
whole sum is at most `bs N φ`, the sum over `j ≤ N` of `φ j` times the binomial coefficient
`N.choose j`. The file also proves two elementary counting inequalities. -/
noncomputable section
namespace ShannonKEM.ReedSolomon.Low
open Classical Counting Tables
variable {C κ : Type} {h n k e : ℕ}
/-- The sum of `φ` of the size, over all subsets of a set of `N` elements. -/
def bs (N : ℕ) (φ : ℕ → ℚ) : ℚ := ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℕ) * φ j
theorem bs_eq (N : ℕ) (φ : ℕ → ℚ) : Bn 1 1 N φ = bs N φ := by
  rw [Bn_congr (g := fun j => if j < N + 1 then φ j else 0) _ fun j q => (ite_eq_left (by omega)).symm, Bn_head]
  exact sum_range_congr _ fun j _ => by rw [pm, one_pow, one_pow, Rat.mul_one, Rat.mul_one, Rat.mul_comm]
/-- Grouping a sum by subsets of `V`, one index at a time. -/
theorem grp0 [Fintype C] (f : C → ℚ) : ∀ {n : ℕ} (S : C → Prop) (V : Fin n → Prop) (A : C → Fin n → Prop) (φ : ℕ → ℚ), (∀ c, S c → ∀ i, A c i → V i) →
    (∀ B : Fin n → Prop, (∀ i, B i → V i) → (∑ c, ind (S c ∧ ∀ i, A c i ↔ B i) * f c) ≤ φ (cn B)) → (∑ c, ind (S c) * f c) ≤ Bn 1 1 (cn V) φ
  | 0, S, V, A, φ, _, q => by
    have := q Fin.elim0 fun i => i.elim0
    rw [cn_nil] at this ⊢
    exact Rat.le_trans (le_of_eq (Fintype.sum_congr _ _ fun c => congrArg (· * f c) (ind_congr ⟨fun w => ⟨w, fun i => i.elim0⟩, (·.1)⟩))) this
  | n + 1, S, V, A, φ, s, q => by
    have p := grp0 f (fun c => S c ∧ ¬ A c 0) (fun i => V i.succ) (fun c i => A c i.succ) φ (fun c w i => s c w.1 i.succ) fun B b => by
      have := q (Matrix.vecCons False B) (Fin.cases False.elim b)
      rw [cn_succ (Matrix.vecCons False B), ite_eq_right (show ¬ Matrix.vecCons False B 0 from id)] at this
      simpa only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Nat.add_zero, iff_false, ← and_assoc] using this
    rw [cn_succ]
    by_cases v : V 0
    · have r := grp0 f (fun c => S c ∧ A c 0) (fun i => V i.succ) (fun c i => A c i.succ) (fun j => φ (j + 1)) (fun c w i => s c w.1 i.succ) fun B b => by
        have := q (Matrix.vecCons True B) (Fin.cases (fun _ => v) b)
        rw [cn_succ (Matrix.vecCons True B), ite_eq_left (show Matrix.vecCons True B 0 from trivial)] at this
        simpa only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, iff_true, ← and_assoc] using this
      rw [ite_eq_left v, Bn, Rat.one_mul, Rat.one_mul]
      refine Rat.le_trans (le_of_eq ?_) (add_le_add r p)
      rw [← Finset.sum_add_distrib]
      exact Fintype.sum_congr _ _ fun c => by rw [ind_and, ind_and, ind_not]; grind
    · rw [ite_eq_right v, Nat.add_zero]
      exact Rat.le_trans (le_of_eq (Fintype.sum_congr _ _ fun c => congrArg (· * f c) (ind_congr ⟨fun w => ⟨w, fun a => v (s c w 0 a)⟩, (·.1)⟩))) p
/-- If the terms with a given subset of size `j` add up to at most `φ j`, the whole sum is at most
`bs N φ`. -/
theorem grp [Fintype C] {f : C → ℚ} {S : C → Prop} (V : Fin n → Prop) (A : C → Fin n → Prop) {φ : ℕ → ℚ} {N : ℕ} (v : cn V = N) (s : ∀ c, S c → ∀ i, A c i → V i)
    (q : ∀ B : Fin n → Prop, (cn fun i => V i ∧ ¬ B i) = N - cn B → (∑ c, ind (S c ∧ ∀ i, A c i ↔ B i) * f c) ≤ φ (cn B)) : (∑ c, ind (S c) * f c) ≤ bs N φ := by
  rw [← bs_eq, ← v]
  refine grp0 f S V A φ s fun B b => q B ?_
  have := cn_split V B
  rw [cn_congr (p := fun i => B i ∧ V i) (q := B) fun i => ⟨(·.1), fun w => ⟨w, b i w⟩⟩, cn_congr (p := fun i => ¬ B i ∧ V i) fun i => And.comm] at this
  omega
theorem cn_inj {α β : Type} [Fintype α] [Fintype β] {p : α → Prop} {q : β → Prop} (f : α → β) (i : ∀ a a', f a = f a' → a = a') (m : ∀ a, p a → q (f a)) : cn p ≤ cn q :=
  Rat.natCast_le_natCast.1 (cast_card_le (fun a : {a // p a} => (⟨f a.1, m _ a.2⟩ : {b // q b})) fun a a' w => Subtype.ext (i _ _ (congrArg Subtype.val w)))
theorem cn_or [Fintype κ] (p q : κ → Prop) : (cn fun i => p i ∨ q i) ≤ cn p + cn q := by
  rw [cn_split _ p]
  exact Nat.add_le_add (cn_inj id (fun _ _ w => w) fun _ w => w.1) (cn_inj id (fun _ _ w => w) fun _ w => w.2.resolve_left w.1)
end ShannonKEM.ReedSolomon.Low
