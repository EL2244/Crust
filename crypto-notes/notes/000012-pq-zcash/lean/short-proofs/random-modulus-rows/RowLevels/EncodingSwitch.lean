import RowLevels.ConjugateTraces
import FoldTower.SamplesStrataCells
/-! The encoding switch: the switch identity, its soundness and completeness, and the closing step. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds.BlockRowProofs
open PolyMultLevels FoldTowerTests

section
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
lemma sum_two (n : ℕ) (g : ℕ → F) : ∑ i ∈ range (2 * n), g i = ∑ i ∈ range n, (g (2 * i) + g (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]

lemma split {q : ℕ} (f : F →+* F) (hf : ∀ a, f a = a ^ q) (n : ℕ) (s : ℕ → F) :
    tot q (2 * n) s = tot (q ^ 2) n (fun i => s (2 * i)) + tot (q ^ 2) n (fun i => s (2 * i + 1)) ^ q := by
  simp only [tot]
  rw [sum_two, ← hf, map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hf, ← pow_mul q, ← pow_mul, ← pow_succ]

lemma step {q : ℕ} (f : F →+* F) (hf : ∀ a, f a = a ^ q) {n : ℕ} (hn : ∀ a : F, a ^ q ^ (2 * n) = a)
    (s : ℕ → F) (ς : F) : tot (q ^ 2) n (fun i => s (2 * i) + ς ^ q ^ (2 * n - 2 * i) * s (2 * i + 1)) =
      tot (q ^ 2) n (fun i => s (2 * i)) + ς * tot (q ^ 2) n fun i => s (2 * i + 1) := by
  simp only [tot, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [← pow_mul q, ← pow_hom f hf, map_add, map_mul, pow_hom f hf, pow_hom f hf, pow_hom f hf, ← pow_mul,
    ← pow_add, Nat.sub_add_cancel (by omega), hn]

lemma sw (φ : V) : ∀ (m q : ℕ) (f : F →+* F), (∀ a, f a = a ^ q) → (∀ a : F, a ^ q ^ 2 ^ m = a) →
    ∀ (s : ℕ → Dual F V) (v : F),
    (v ≠ tot q (2 ^ m) (fun i => s i φ) → (switch m q s v).RBR fun o => o.1 φ ≠ o.2) ∧
    (v = tot q (2 ^ m) (fun i => s i φ) → (switch m q s v).Complete fun o => o.1 φ = o.2)
  | 0, q, _, _, _, s, v => ⟨fun h e => h (by simpa [tot] using e.symm), fun h => by
      simpa [tot, switch, Proto.Complete] using h.symm⟩
  | m + 1, q, f, hf, hn, s, v => by
    have ih := sw φ m (q ^ 2) (f ^ 2) (pow_hom f hf 2) (by simpa only [← pow_mul, ← pow_succ'] using hn)
    rw [pow_succ'] at hn
    have st := step f hf hn fun i => s i φ
    simp only [switch, Proto.RBR, Proto.Complete]
    rw [pow_succ', split f hf]
    refine ⟨fun h v₁ => ⟨fun ς => v - v₁ ^ q + ς * v₁ = tot (q ^ 2) (2 ^ m) (fun i => s (2 * i) φ) +
      ς * tot (q ^ 2) (2 ^ m) fun i => s (2 * i + 1) φ, ?_, fun ς hς => (ih _ _).1 ?_⟩,
      fun h => ⟨tot (q ^ 2) (2 ^ m) fun i => s (2 * i + 1) φ, fun ς => (ih _ _).2 ?_⟩⟩
    · refine le_of_le_of_eq (Pr_once fun y y' e e' => by_contra fun ne => h ?_) (by simp)
      have : v₁ = tot (q ^ 2) (2 ^ m) fun i => s (2 * i + 1) φ :=
        mul_left_cancel₀ (sub_ne_zero.2 ne) (by linear_combination e - e')
      rw [this] at e
      linear_combination e
    · simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, st] using hς
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, st]
      linear_combination h
end

theorem switch_sound {E F V : Type} [Field E] [Field F] [Algebra E F] [Fintype E] [Fintype F]
    [AddCommGroup V] [Module F V] {m : ℕ} (hm : finrank E F = 2 ^ m) (s : ℕ → Dual F V) (v : F) (φ : V)
    (h : v ≠ tot (Fintype.card E) (2 ^ m) fun i => s i φ) :
    (switch m (Fintype.card E) s v).RBR fun o => o.1 φ ≠ o.2 :=
  (sw φ m _ (FiniteField.frobeniusAlgHom E F) (fun _ => rfl) (hm ▸ fix) s v).1 h

theorem switch_complete {E F V : Type} [Field E] [Field F] [Algebra E F] [Fintype E] [Fintype F]
    [AddCommGroup V] [Module F V] {m : ℕ} (hm : finrank E F = 2 ^ m) (s : ℕ → Dual F V) (φ : V) :
    (switch m (Fintype.card E) s (tot (Fintype.card E) (2 ^ m) fun i => s i φ)).Complete fun o => o.1 φ = o.2 :=
  (sw φ m _ (FiniteField.frobeniusAlgHom E F) (fun _ => rfl) (hm ▸ fix) s _).2 rfl

theorem switch_identity {E F X J : Type} [Field E] [Field F] [Algebra E F] [Fintype E] [Fintype F]
    [Fintype X] [Fintype J] (e : Basis J E F) (es : J → F)
    (hes : ∀ j j', Algebra.trace E F (es j * e j') = if j' = j then 1 else 0) (Ψ : J → X → F) (W : J → X → E) :
    ∑ j, ∑ x, Ψ j x * algebraMap E F (W j x) = tot (Fintype.card E) (finrank E F) fun i =>
      firstW (Fintype.card E) (finrank E F) es Ψ i fun x => ∑ j, W j x • e j := by
  have hp := pow_hom (FiniteField.frobeniusAlgHom E F : F →+* F) (q := Fintype.card E) fun _ => rfl
  have hW : ∀ j x, W j x = Algebra.trace E F (es j * ∑ j', W j' x • e j') := fun j x => by
    simp [mul_sum, hes]
  simp only [tot, firstW, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  generalize hφ : (fun x => ∑ j, W j x • e j) = φ
  simp only [show ∀ x, ∑ j, W j x • e j = φ x from congrFun hφ] at hW ⊢
  simp only [hW, FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_eq_fintype_card, mul_sum]
  rw [sum_comm]
  simp only [sum_comm (t := range _)]
  refine sum_congr rfl fun i hi => ?_
  rw [← hp, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hp, mul_right_comm, mul_pow _ (_ ^ _), ← pow_mul, ← pow_add, Nat.sub_add_cancel (mem_range.1 hi).le, fix,
    mul_comm]

theorem closing {F : Type} [Field F] [Fintype F] {n : ℕ} (v c : F) (a b : Fin n → F) :
    (v ≠ c + ∑ i, a i * b i → ∀ α : Fin n → F, Pr (fun γ : Fin n → F =>
      v + ∑ i, γ i * α i = c + ∑ i, (α i * b i + γ i * a i)) ≤ 1 / Fintype.card F) ∧
    (v = c + ∑ i, a i * b i → ∀ γ : Fin n → F, v + ∑ i, γ i * a i = c + ∑ i, (a i * b i + γ i * a i)) := by
  refine ⟨fun h α => ?_, fun h γ => by rw [h, sum_add_distrib, add_assoc]⟩
  have := merge_uniform (F := F) (I := Fin n) (v - c - ∑ i, α i * b i) (α - a) (by
    by_contra hn
    rw [not_or, not_not, not_not, sub_eq_zero (a := α)] at hn
    exact h (by rw [← hn.2]; linear_combination hn.1))
  refine le_trans (le_of_eq (Pr_congr fun γ => ?_)) (this.trans_eq (by simp))
  simp only [id, Pi.sub_apply, mul_sub, sum_sub_distrib, sum_add_distrib]
  constructor <;> intro e <;> linear_combination e
end BlockRowFolds.BlockRowProofs
