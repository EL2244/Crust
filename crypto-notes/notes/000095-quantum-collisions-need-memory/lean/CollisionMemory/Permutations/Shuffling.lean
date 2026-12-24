import CollisionMemory.Model.Outputs
import CollisionMemory.Permutations.Labels
import Shared.Quantum.Queries.Indicators
import Shared.Algebra.MvPolynomial.Symmetrization

/-!
# Shuffling the positions and the values

An algorithm can apply random permutations to the positions and to the values, at no cost in queries or memory. Its
acceptance probability then depends only on the multiplicities in the bag of values.
-/

noncomputable section
namespace CollisionMemory
open Finset Function Shared.Quantum
variable {X X' Y : Type} [Fintype X] [Fintype X'] {T S n : ℕ}

theorem bag_sum (f : X ⊕ X' → Y) : bag f = bag (fun j => f (.inl j)) + bag fun j => f (.inr j) := by
  rw [bag, ← univ_disjSum_univ, val_disjSum, Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  rfl

theorem bag_map (f : X → Y) (σ : Y → Y) : (bag f).map σ = bag fun j => σ (f j) := Multiset.map_map _ _ _

theorem Accepts.of_eq {a b : (X → Y) → ℝ} (h : Accepts T S a) (eq : ∀ f, a f = b f) : Accepts T S b := funext eq ▸ h

/-- `a m` is the probability that some algorithm accepts an input with `n` positions and the bag of values `m`. -/
def AcceptsBag (T S n : ℕ) (a : Multiset Y → ℝ) : Prop :=
  ∀ (X : Type) [Fintype X], Fintype.card X = n → Accepts T S fun f : X → Y => a (bag f)

/-- Some of the positions may be fixed. -/
theorem AcceptsBag.fix {a : Multiset Y → ℝ} {M : ℕ} (h : AcceptsBag T S M a) (pos : 0 < n) (m : Multiset Y)
    (total : n + Multiset.card m = M) : AcceptsBag T S n fun v => a (v + m) := by
  intro X _ card
  obtain ⟨j₀⟩ : Nonempty X := Fintype.card_pos_iff.1 (card ▸ pos)
  classical
  refine ((h (X ⊕ m) (by simpa [card] using total)).substitute (Sum.elim id fun _ => j₀)
    (Sum.elim (fun _ y => y) fun y _ => (y : Y))).of_eq fun f => congrArg a ?_
  rw [bag_sum]
  exact congrArg (bag f + ·) m.map_univ_coe

/-- Or they may be free. -/
theorem AcceptsBag.withFree {a : Multiset Y → ℝ} {r : ℕ} (h : AcceptsBag T S (n + r) a) (pos : 0 < n) (μ : Law Y) :
    AcceptsBag T S n (withFree μ r a) := by
  induction r generalizing n with
  | zero => rwa [withFree_zero]
  | succ r ih =>
    have more := ih (n := n + 1) (by rwa [add_right_comm]) n.succ_pos
    intro X _ card
    refine (Accepts.mix μ fun y => more.fix pos {y} rfl X card).of_eq fun f => ?_
    simp only [withFree_succ, add_comm (bag f), Multiset.singleton_add]

theorem exists_perm_of_bag_eq {f g : X → Y} (h : bag f = bag g) : ∃ τ : Equiv.Perm X, ∀ j, g (τ j) = f j := by
  classical
  have count (f : X → Y) (y : Y) : Fintype.card {j // f j = y} = (bag f).count y := by
    rw [Fintype.card_subtype, bag, Multiset.count_map]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm)
  have e (y : Y) : {j // f j = y} ≃ {j // g j = y} := Fintype.equivOfCardEq (by rw [count, count, h])
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

variable [DecidableEq X]

/-- **Lemma 9.4(a).** A function of low degree that depends only on the number of ones is a polynomial in that number. -/
theorem exists_polynomial {d : ℕ → ℝ} {k : ℕ} (h : DegreeIn (fun b : X → Bool => b) k fun b => d #{j | b j}) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ k ∧ ∀ r ≤ Fintype.card X, q.eval (r : ℝ) = d r := by
  obtain ⟨q, degree, value⟩ := h.hasCubeDegreeLE.exists_polynomial_in_weight
  refine ⟨q, degree, fun r hr => mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.choose_pos hr).ne') ?_⟩
  have count : #{b : X → Bool | #{j | b j} = r} = (Fintype.card X).choose r := by
    simpa using sum_prod_cubePoint_mul_prod_sub (R := ℝ) (∅ : Finset X) r
  rw [← value, ← count, ← nsmul_eq_mul]
  exact sum_eq_card_nsmul fun b hb => congrArg d (mem_filter.1 hb).2

variable [Fintype Y] [DecidableEq Y]

/-- The algorithm `a`, after random permutations of the values and of the positions. -/
def shuffled (a : (X → Y) → ℝ) (f : X → Y) : ℝ :=
  (unif (Equiv.Perm Y)).ex fun σ => (unif (Equiv.Perm X)).ex fun τ => a fun j => σ (f (τ j))

theorem Accepts.exists_shuffled {a : (X → Y) → ℝ} (h : Accepts T S a) :
    ∃ b : Multiset Y → ℝ, AcceptsBag T S (Fintype.card X) b ∧ IgnoresLabels b ∧ ∀ f, b (bag f) = shuffled a f := by
  have factors : (shuffled a).FactorsThrough bag := fun f g eq => by
    obtain ⟨ρ, same⟩ := exists_perm_of_bag_eq eq
    refine Law.ex_congr _ fun σ => Eq.trans ?_ (ex_unif_comp (law_mul_left ρ) _)
    exact Law.ex_congr _ fun τ => congrArg a (funext fun j => congrArg σ (same _).symm)
  obtain ⟨b, value, junk⟩ : ∃ b : Multiset Y → ℝ, (∀ f, b (bag f) = shuffled a f) ∧ ∀ m, (¬∃ f : X → Y, bag f = m) → b m = 0 :=
    ⟨_, factors.extend_apply 0, Function.extend_apply' _ _⟩
  refine ⟨b, fun X' _ card => ?_, fun ρ m => ?_, value⟩
  · have e : X ≃ X' := Fintype.equivOfCardEq card.symm
    have shuffle : Accepts T S (shuffled a) :=
      .mix _ fun σ : Equiv.Perm Y => .mix _ fun τ : Equiv.Perm X => h.substitute τ fun _ => σ
    refine (shuffle.substitute e fun _ y => y).of_eq fun f => ?_
    rw [← value, bag, bag, ← Multiset.map_univ_val_equiv e, Multiset.map_map]
    rfl
  by_cases is_bag : ∃ f : X → Y, bag f = m
  · obtain ⟨f, rfl⟩ := is_bag
    rw [bag_map, value, value]
    exact ex_unif_comp (law_mul_right ρ) fun σ : Equiv.Perm Y => (unif (Equiv.Perm X)).ex fun τ => a fun j => σ (f (τ j))
  · rw [junk m is_bag]
    exact junk _ fun ⟨f, eq⟩ => is_bag ⟨fun j => ρ.symm (f j), by rw [← bag_map f, eq]; simp⟩

/-- Shuffling does not change the mean over a set of functions that is closed under shuffling. -/
theorem ex_shuffled_on [Nonempty Y] (a : (X → Y) → ℝ) (P : (X → Y) → Prop) [DecidablePred P]
    (closed : ∀ (σ : Equiv.Perm Y) (τ : Equiv.Perm X) (f : X → Y), P (fun j => σ (f (τ j))) ↔ P f) :
    (unif (X → Y)).ex (fun f => if P f then shuffled a f else 0) = (unif (X → Y)).ex fun f => if P f then a f else 0 := by
  have inside (f : X → Y) : (if P f then shuffled a f else 0) = shuffled (fun g => if P g then a g else 0) f := by
    by_cases h : P f <;> simp only [shuffled, closed, h, ite_true, ite_false, Law.ex_const]
  rw [Law.ex_congr _ inside]
  refine (Law.ex_comm _ _ _).trans ((Law.ex_congr _ fun σ => ?_).trans (Law.ex_const _ _))
  refine (Law.ex_comm _ _ _).trans ((Law.ex_congr _ fun τ => ?_).trans (Law.ex_const _ _))
  exact ex_unif_equiv (Equiv.arrowCongr (Equiv.symm τ) σ) fun g => if P g then a g else 0

theorem withFree_all [Nonempty Y] {a : (X → Y) → ℝ} {b : Multiset Y → ℝ} (value : ∀ f, b (bag f) = shuffled a f) :
    withFree (unif Y) (Fintype.card X) b 0 = (unif (X → Y)).ex a := by
  have := ex_shuffled_on a (fun _ => True) fun _ _ _ => Iff.rfl
  simp only [ite_true, ← value] at this
  rw [withFree, ← card_univ, ← ex_values_eq_sample, ← unif_fun]
  simpa only [zero_add, bag] using this

end CollisionMemory
