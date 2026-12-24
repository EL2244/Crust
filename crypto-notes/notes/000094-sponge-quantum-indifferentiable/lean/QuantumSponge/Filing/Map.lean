import QuantumSponge.Simulator
import QuantumSponge.Filing.Tables
import QuantumSponge.Filing.Cells
import QuantumSponge.Filing.Products

/-! # From tables to the ideal world (Lemma 9.3)

A forgotten state looks like one that was never computed, so two trees could end up in the same registers, and their amplitudes
would add. The projection at the leaves prevents this: no leaf is ever forgotten, and the leaves determine the tree. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum Function
open scoped Kronecker

namespace Setting
variable {Φ Z M Ω X G : Type} (S : Setting Φ Z M Ω X G) [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
  [Nonempty X] [Fintype G] [DecidableEq G] [Inhabited G]

/-- The hidden registers of the ideal world: the purified oracle and the simulator's memory. -/
abbrev Ideal : Type := (S.paths → X) × S.Memory

/-- The paper's Φᵒ writes each state of a table into the registers of its path, and projects away the uniform superposition at
every leaf other than `o`. The entries off the tree go to the simulator's private database. -/
def write (o : List M) : Matrix S.Ideal S.Table ℂ :=
  of fun k x => (∏ p : S.paths, S.cell p (Childless (S.Has x.1) p ∧ p.val ≠ o) (k.1 p, k.2.1 p) (x.1 p)) * ket x.2 k.2.2

/-- The table is a tree that contains `o`. -/
def Fits (o : List M) (x : S.Table) : Prop := PrefixClosed (S.Has x.1) ∧ S.Has x.1 o

/-- The registers of `p` are in their initial state. -/
structure Blank (p : S.paths) (χ : Ket S.Ideal) : Prop where
  empty : ∀ k, χ k ≠ 0 → k.2.1 p = none
  uniform : ∀ f y μ, χ (update f p y, μ) = χ (f, μ)

variable {S} {o : List M} {k : S.Ideal} {x : S.Table} {y : Ket S.Table} {T : List M → Prop}

theorem cell_ne_zero (h : S.write o k x ≠ 0) (p : S.paths) :
    S.cell p (Childless (S.Has x.1) p ∧ p.val ≠ o) (k.1 p, k.2.1 p) (x.1 p) ≠ 0 :=
  fun zero => left_ne_zero_of_mul h (prod_eq_zero (mem_univ p) zero)

theorem private_eq (h : S.write o k x ≠ 0) : k.2.2 = x.2 := by_contra fun ne => right_ne_zero_of_mul h (ket_of_ne ne)

/-- The projection is irrelevant at a path that is not a leaf, or whose register is not empty. -/
theorem write_eq_write_nil (h : ¬Childless (S.Has x.1) o ∨ S.extend none k.2.1 o ≠ none) : S.write o k x = S.write [] k x := by
  refine congrArg (· * ket x.2 k.2.2) (prod_congr rfl fun p _ => ?_)
  by_cases hp : p.val = o
  · subst hp
    rcases h with h | h
    · simp only [h, false_and]
    · rw [extend_coe] at h
      obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 h
      rw [hg]
      exact S.cell_some_congr _ _ _ _ _
  · simp only [ne_eq, hp, ne_nil_of_mem p.2]

theorem write_eq_write_nil_of_notMem (h : o ∉ S.paths) (k : S.Ideal) (x : S.Table) : S.write o k x = S.write [] k x :=
  congrArg (· * ket x.2 k.2.2) (prod_congr rfl fun p _ => by
    simp only [ne_eq, ne_nil_of_mem p.2, show p.val ≠ o from fun e => h (e ▸ p.2)])

/-- Decompressing the register of `q` shows its state, if the projection was omitted there. -/
theorem stateAt_of_write {q : S.paths} {s : X} (B : S.paths → Op (Option G)) (hB : B q = compression G) (hx : x.1 q = some s)
    (h : (tensorPi B *ᵥ fun g => S.write q (k.1, g, k.2.2) x) k.2.1 ≠ 0) : S.stateAt q (k.1 q) ((k.2.1 q).getD default) = s := by
  let v (p : S.paths) : Ket (Option G) := fun g => S.cell p (Childless (S.Has x.1) p ∧ p.val ≠ q) (k.1 p, g) (x.1 p)
  rw [show (fun g => S.write q (k.1, g, k.2.2) x) = ket x.2 k.2.2 • fun g : S.paths → Option G => ∏ p, v p (g p) from
    funext fun _ => mul_comm _ _, mulVec_smul, tensorPi_mulVec_prod] at h
  have factor : (B q *ᵥ v q) (k.2.1 q) ≠ 0 := fun zero => right_ne_zero_of_mul h (prod_eq_zero (mem_univ q) zero)
  simp only [hB, v, hx] at factor
  exact S.stateAt_of_decompress (by simp) factor

/-! ## One tree -/

/-- On one tree, `write` is a tensor product, so bounds for the single cells multiply. -/
theorem prob_write_le_prod (tree : ∀ x, y x ≠ 0 → S.Has x.1 = T) (E : S.paths → X × Option G → Prop) (c : S.paths → ℝ)
    (hc : ∀ p, 0 ≤ c p) (bound : ∀ (p : S.paths) leaf ζ, (∀ s, ζ s ≠ 0 → ∃ x, y x ≠ 0 ∧ x.1 p = s) →
      outcomeProb (S.cell p leaf *ᵥ ζ) (E p) ≤ c p * normSq ζ) :
    outcomeProb (S.write o *ᵥ y) (fun k => ∀ p, E p (k.1 p, k.2.1 p)) ≤ (∏ p, c p) * normSq y := by
  let cells (k : S.Ideal) : (S.paths → X × Option G) × Finset (Ω × X) := (fun p => (k.1 p, k.2.1 p), k.2.2)
  let A (p : S.paths) := S.cell p (Childless T p ∧ p.val ≠ o)
  have inj : cells.Injective := LeftInverse.injective (g := fun c => (fun p => (c.1 p).1, fun p => (c.1 p).2, c.2)) fun _ => rfl
  have product : S.write o *ᵥ y = (tensorPi A ⊗ₖ (1 : Op (Finset (Ω × X)))).submatrix cells id *ᵥ y :=
    mulVec_congr fun x hx k => by simp only [write, of_apply, tree x hx, ket_apply]; rfl
  rw [product]
  exact prob_tensor_le inj A (fun p s => ∃ x, y x ≠ 0 ∧ x.1 p = s) E c hc (fun p => bound p _) y fun x hx _ => ⟨x, hx, rfl⟩

theorem prob_cell_le (tree : ∀ x, y x ≠ 0 → S.Has x.1 = T) (p : S.paths) (leaf : Prop) (ζ : Ket (Option X))
    (h : ∀ s, ζ s ≠ 0 → ∃ x, y x ≠ 0 ∧ x.1 p = s) (E : X × Option G → Prop) : outcomeProb (S.cell p leaf *ᵥ ζ) E ≤ 1 * normSq ζ := by
  rw [one_mul]
  refine (outcomeProb_le_normSq _ _).trans (S.normSq_cell_le (ne_nil_of_mem p.2) leaf (or_iff_not_imp_left.2 fun absent w => ?_))
  by_contra present
  obtain ⟨x, hx, e⟩ := h _ absent
  obtain ⟨x', hx', e'⟩ := h _ present
  have has : S.Has x'.1 p := has_coe.2 (by simp [e'])
  rw [tree x' hx', ← tree x hx] at has
  exact has_coe.1 has e

/-- An event that concerns one cell can be bounded in that cell alone. -/
theorem prob_write_le (tree : ∀ x, y x ≠ 0 → S.Has x.1 = T) (q : S.paths) (E : X × Option G → Prop) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ leaf ζ, (∀ s, ζ s ≠ 0 → ∃ x, y x ≠ 0 ∧ x.1 q = s) → outcomeProb (S.cell q leaf *ᵥ ζ) E ≤ c * normSq ζ) :
    outcomeProb (S.write o *ᵥ y) (fun k => E (k.1 q, k.2.1 q)) ≤ c * normSq y := by
  have := prob_write_le_prod (o := o) tree (fun p a => p = q → E a) (fun p => if p = q then c else 1)
    (fun p => by split_ifs <;> positivity) fun p leaf ζ h => by
      split_ifs with e
      · subst e; simpa using bound leaf ζ h
      · exact prob_cell_le tree p leaf ζ h _
  simpa only [forall_eq, prod_ite_eq', mem_univ, ite_true] using this

/-! ## Different trees -/

theorem blank_write {p : S.paths} (h : x.1 p = none) (w : (S.paths → Option G) → ℂ) : S.Blank p fun k => w k.2.1 * S.write o k x where
  empty k hk := by
    have := cell_ne_zero (right_ne_zero_of_mul hk) p
    rw [h, Iteration.cell_none] at this
    exact by_contra fun ne => right_ne_zero_of_mul this (ket_of_ne ne)
  uniform f y μ := by
    refine congrArg (fun c => w μ.1 * (c * ket x.2 μ.2)) (prod_congr rfl fun q _ => ?_)
    by_cases e : q = p
    · rw [e, h, Iteration.cell_none, Iteration.cell_none]
    · simp only [update_of_ne e]

/-- A leaf is never forgotten. -/
theorem Blank.braket_write {p : S.paths} {χ : Ket S.Ideal} (blank : S.Blank p χ) (has : S.Has x.1 p)
    (leaf : Childless (S.Has x.1) p ∧ p.val ≠ o) : braket (fun k => S.write o k x) χ = 0 := by
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (has_coe.1 has)
  rw [braket_def, Fintype.sum_prod_type, sum_comm]
  refine sum_eq_zero fun μ _ => ?_
  have along (f : S.paths → X) : ∑ y, star (S.write o (update f p y, μ) x) * χ (update f p y, μ) = 0 := by
    simp only [blank.uniform, ← sum_mul, ← star_sum]
    by_cases zero : χ (f, μ) = 0
    · rw [zero, mul_zero]
    have split (y : X) : S.write o (update f p y, μ) x = S.cell p (Childless (S.Has x.1) p ∧ p.val ≠ o) (y, none) (some s) *
        (∏ q ∈ univ.erase p, S.cell q (Childless (S.Has x.1) q ∧ q.val ≠ o) (f q, μ.1 q) (x.1 q)) * ket x.2 μ.2 := by
      refine congrArg (· * ket x.2 μ.2) ((mul_prod_erase _ _ (mem_univ p)).symm.trans (congrArg₂ _ ?_ (prod_congr rfl fun q hq => ?_)))
      · simp only [update_self, hs, show μ.1 p = none from blank.empty _ zero]
      · simp only [update_of_ne (ne_of_mem_erase hq)]
    simp only [split, ← sum_mul, S.sum_cell_leaf (ne_nil_of_mem p.2) leaf, zero_mul, star_zero]
  have := sum_swap_cell p fun (f : S.paths → X) _ => star (S.write o (f, μ) x) * χ (f, μ)
  simp only [along, sum_const_zero, sum_const, nsmul_eq_mul, ← mul_sum] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (by simp)

/-- Different trees have orthogonal images, even after a measurement of the simulator's registers. So a bound can be proved for
one tree at a time. -/
theorem norm_le_of_trees {A : Matrix S.Ideal S.Table ℂ} (w : (S.paths → Option G) → S.Table → ℂ)
    (hA : ∀ k x, A k x = w k.2.1 x * S.write o k x) (fits : ∀ x, y x ≠ 0 → S.Fits o x) {ε : ℝ} (hε : 0 ≤ ε)
    (each : ∀ T, ‖A *ᵥ mask (S.Has ·.1 = T) y‖₂ ≤ ε * ‖mask (S.Has ·.1 = T) y‖₂) : ‖A *ᵥ y‖₂ ≤ ε * ‖y‖₂ := by
  have apart {x x' : S.Table} (fit : S.Fits o x') {p} (has : S.Has x.1 p) (out : ¬S.Has x'.1 p) : braket (A · x) (A · x') = 0 := by
    obtain ⟨q, has, out, leaf⟩ := exists_leaf fit.1 (has.mem fun e => out (e ▸ has_nil)) has out
    rw [← (blank_write (o := o) (of_not_not (mt has_coe.2 out)) fun g => star (w g x) * w g x').braket_write (o := o) has
      ⟨leaf, fun e => out (e ▸ fit.2)⟩]
    exact sum_congr rfl fun k _ => by simp only [hA, Pi.star_apply, star_mul]; ring
  have gram {x x'} (hx : y x ≠ 0) (hx' : y x' ≠ 0) (ne : braket (A · x) (A · x') ≠ 0) : S.Has x.1 = S.Has x'.1 :=
    funext fun p => propext ⟨fun h => by_contra fun h' => ne (apart (fits x' hx') h h'),
      fun h => by_contra fun h' => ne (by rw [← star_braket, apart (fits x hx) h h', star_zero])⟩
  obtain ⟨s, hs, -⟩ := exists_classes (fun x : S.Table => S.Has x.1) fun x : S.Table => S.Has x.1
  rw [norm_le_iff_normSq_le hε, ← sum_classes y _ hs, mul_sum]
  conv_lhs => rw [← show _ = y from sum_mask _ hs fun _ => y]
  rw [mulVec_sum, normSq_sum_of_orthogonal]
  · exact sum_le_sum fun T _ => (norm_le_iff_normSq_le hε).1 (each T)
  · intro T _ T' _ ne
    rw [braket_mulVec_left, mulVec_mulVec]
    refine sum_eq_zero fun x _ => by_contra fun h => ne ?_
    obtain ⟨hT, hx⟩ := mask_ne_zero.1 (star_ne_zero.1 (left_ne_zero_of_mul h))
    obtain ⟨x', entry, hx'⟩ := exists_ne_zero_of_mulVec_ne_zero (right_ne_zero_of_mul h)
    exact hT.symm.trans ((gram hx (mask_ne_zero.1 hx').2 entry).trans (mask_ne_zero.1 hx').1)

/-- **Lemma 9.3.** Writing a superposition of trees does not increase its norm. -/
theorem norm_write_le (fits : ∀ x, y x ≠ 0 → S.Fits o x) : ‖S.write o *ᵥ y‖₂ ≤ ‖y‖₂ := by
  refine (norm_le_of_trees (fun _ _ => 1) (fun _ _ => (one_mul _).symm) fits zero_le_one fun T => ?_).trans_eq (one_mul _)
  have tree (x) (hx : mask (S.Has ·.1 = T) y x ≠ 0) : S.Has x.1 = T := (mask_ne_zero.1 hx).1
  rw [one_mul, norm₂_le_norm₂]
  simpa only [implies_true, outcomeProb_true, prod_const_one, one_mul] using
    prob_write_le_prod (o := o) tree (fun _ _ => True) (fun _ => 1) (fun _ => zero_le_one) fun p leaf ζ h => prob_cell_le tree p leaf ζ h _

end Setting

end QuantumSponge
