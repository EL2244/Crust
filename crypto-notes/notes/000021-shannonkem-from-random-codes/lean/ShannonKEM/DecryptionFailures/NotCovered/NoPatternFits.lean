import ShannonKEM.DecryptionFailures.NotCovered.OneTerm
import ShannonKEM.DecryptionFailures.PackedTables.SumOverBlocks
/-! This file shows what must hold when the correct polynomial is not covered by any test pattern
that erases `e ≥ 1` inner blocks. By the main result `det`, more than `e` blocks then do not rank
the correct symbol first, and either more than `e` of these ranks have a bit length above `L.most`,
or the bit lengths of the ranks break a limit given by `L.budget`, at an index that is bounded in
terms of the reliabilities of the blocks and at which the budget starts or drops. The file also
defines `gate`, a sum over the indices at which the budget starts or drops. -/
noncomputable section
namespace ShannonKEM.ReedSolomon.Patterns
open Classical Counting ShannonKEM.Tables
variable {Ξ : Type} {n e : ℕ} {L : Level}
theorem cn_up {p q : Fin n → Prop} (h : ∀ x, p x → q x) : cn p ≤ cn q := Rat.natCast_le_natCast.1 (by rw [cn_eq, cn_eq]; exact Finset.sum_le_sum fun x _ => ind_le (h x))
theorem cn_one {p : Fin n → Prop} {r} (h : p r) : 1 ≤ cn p := Finite.card_pos_iff.2 ⟨⟨r, h⟩⟩
/-- If the budget is below `c` somewhere, it is so already at an index where it starts or drops. -/
theorem drop (C : ℕ → ℕ) (c : ℕ) : ∀ x, C x < c → ∃ y, y ≤ x ∧ C y < c ∧ (y = 0 ∨ C y < C (y - 1))
  | 0, h => ⟨0, Nat.le_refl _, h, .inl rfl⟩
  | x + 1, h => by
    by_cases w : C x < c
    · obtain ⟨y, a, b⟩ := drop C c x w; exact ⟨y, by omega, b⟩
    · exact ⟨x + 1, Nat.le_refl _, h, .inr (by rw [Nat.add_sub_cancel]; omega)⟩
/-- **A necessary condition for not being covered.** There are `a + 1 + e` blocks of nonzero rank.
Two of them, `u` and `v`, are at least as reliable as `x - y` and `y` of the blocks of rank 0, and
the bit lengths are over the budget at `x`. -/
theorem det (he : 1 ≤ e) {I S : Fin (L.k + e) → ℕ} (h : ¬ L.Covered I S) : ∃ a x y u v l, (cn fun i => ¬ I i = 0) = a + 1 + e ∧ (x = 0 ∨ L.budget (a + 1) x < L.budget (a + 1) (x - 1)) ∧ y ≤ x / 2 ∧
    u ≠ v ∧ ¬ I u = 0 ∧ ¬ I v = 0 ∧ (x - y ≤ cn fun i => I i = 0 ∧ S i ≤ S u) ∧ (y ≤ cn fun i => I i = 0 ∧ S i ≤ S v) ∧ 1 ≤ l ∧ l ≤ L.most + 1 ∧ (e < cn fun i => ¬ I i = 0 ∧ l ≤ cl L.most I i) ∧
    (l = L.most + 1 ∨ L.budget (a + 1) x + e * l < (∑ i, @ite _ (¬ I i = 0) (propDecidable _) (min l (cl L.most I i)) 0) + L.eta * l) := by
  rw [Level.covered_iff] at h
  obtain ⟨E, hE, o⟩ := aside (fun i => Nat.size (I i)) L.k (Nat.le_add_right ..)
  have cE : cn E = e := by have := cn_le E; rw [cn_not, Nat.card_fin] at hE; omega
  obtain ⟨i, hi⟩ := Classical.not_forall.1 fun w => h ⟨E, hE, .inl w⟩
  obtain ⟨i1, i2⟩ := Classical.not_imp.1 hi
  obtain ⟨v, hv⟩ := some_of (p := E) (by omega)
  obtain ⟨u, u1, top⟩ : ∃ u, ¬ E u ∧ ∀ j, ¬ E j → (I j).size ≤ (I u).size :=
    Set.exists_max_image {j | ¬ E j} (fun j => (I j).size) (Set.toFinite _) ⟨i, i1⟩
  have l1 := Nat.le_trans (len_pos.2 i2) (top i i1)
  have mk (j) (w : E j) : ¬ I j = 0 := len_pos.1 (Nat.le_trans l1 (o u j u1 w))
  obtain ⟨a, ha⟩ := Nat.le.dest (cn_one (p := fun j => ¬ E j ∧ ¬ I j = 0) ⟨i1, i2⟩)
  have c1 : (cn fun i => ¬ I i = 0) = a + 1 + e := by rw [cn_split _ E, ← ha, cn_congr (q := E) fun j => ⟨(·.1), fun w => ⟨w, mk j w⟩⟩]; omega
  have c2 (l) (p : l ≤ Nat.size (I u)) (q : l ≤ L.most + 1) : e < cn fun i => ¬ I i = 0 ∧ l ≤ cl L.most I i := by
    have := cn_one (p := fun j => ¬ E j ∧ ¬ I j = 0 ∧ l ≤ cl L.most I j) ⟨u1, len_pos.1 l1, Nat.le_min.2 ⟨p, q⟩⟩
    have := cn_up (q := fun j => E j ∧ ¬ I j = 0 ∧ l ≤ cl L.most I j) fun j (w : E j) => ⟨w, mk j w, Nat.le_min.2 ⟨Nat.le_trans p (o u j u1 w), q⟩⟩
    rw [cn_split _ E]; omega
  by_cases w : Nat.size (I u) ≤ L.most
  · have z : ¬ _ := fun z => h ⟨E, hE, .inr ⟨_, w, top, z⟩⟩
    simp only [Classical.not_forall] at z
    obtain ⟨r, s, x, ne, r1, s1, hx, c⟩ := z
    have id (t) : Nat.card {i // (¬ E i ∧ I i = 0) ∧ S i ≤ t} ≤ cn fun i => I i = 0 ∧ S i ≤ t := cn_up fun _ w => ⟨w.1.2, w.2⟩
    have hx := Nat.le_trans hx (Nat.add_le_add (id _) (id _))
    rw [show Nat.card {i // ¬ E i ∧ I i ≠ 0} = a + 1 from ha.symm.trans (Nat.add_comm ..)] at c
    obtain ⟨x, x1, x2, x3⟩ := drop _ _ x (Nat.lt_of_not_le c)
    have t := tot_le (a := fun i => if E i then 0 else Nat.size (I i)) (b := fun i => if E i then Nat.size (I u) else 0) (c := fun i => @ite _ (¬ I i = 0) (propDecidable _) (min (Nat.size (I u)) (cl L.most I i)) 0)
      (d := fun i => if E i then 0 else 0) fun j => by
        have := o u j u1; have := top j; have := len_pos (i := I j)
        simp only [cl] at *
        by_cases y : E j <;> simp only [y, ite_true, ite_false, forall_const, not_false_iff] at * <;> split <;> omega
    rw [ShannonKEM.NoiseLaw.tot_if, ShannonKEM.NoiseLaw.tot_if, cE] at t
    have r1 := r1.elim (mk r) fun w => w
    have s1 := s1.elim (mk s) fun w => w
    rcases Nat.le_total (cn fun i => I i = 0 ∧ S i ≤ S s) (cn fun i => I i = 0 ∧ S i ≤ S r) with q | q
    · exact ⟨a, x, min (x / 2) _, r, s, _, c1, x3, Nat.min_le_left .., ne, r1, s1, by omega, Nat.min_le_right .., l1, by omega, c2 _ (Nat.le_refl _) (by omega), .inr (by omega)⟩
    · exact ⟨a, x, min (x / 2) _, s, r, _, c1, x3, Nat.min_le_left .., ne.symm, s1, r1, by omega, Nat.min_le_right .., l1, by omega, c2 _ (Nat.le_refl _) (by omega), .inr (by omega)⟩
  · exact ⟨a, 0, 0, u, v, _, c1, .inl rfl, Nat.zero_le _, fun q => u1 (q ▸ hv), len_pos.1 l1, mk v hv, Nat.zero_le _, Nat.zero_le _, by omega, Nat.le_refl _, c2 _ (by omega) (Nat.le_refl _), .inl rfl⟩
theorem ct_map (f : Ξ → ℕ) (l : ℕ) (r : List Ξ) :
    (r.map f).countP (l ≤ ·) = ct (fun x => l ≤ f x) r :=
  List.countP_map.trans (List.countP_congr (by simp))
/-- The sum of `f` over the indices at which the budget for `j - e` changed symbols starts or drops.
It is 0 if all `j` blocks can be erased. -/
def gate (L : Level) (e j : ℕ) (f : ℕ → ℚ) : ℚ := if e < j then ∑ x ∈ Finset.range (2 * (L.k - (j - e)) + 1), if x = 0 ∨ L.budget (j - e) x < L.budget (j - e) (x - 1) then f x else 0 else 0
theorem ex_gate {p : Ξ → Prop} (j : ℕ) (f : List Ξ → ℕ → ℚ) : (ex p n fun r => gate L e j (f r)) = gate L e j fun x => ex p n fun r => f r x := by
  unfold gate; split
  · rw [ex_sum_range]; exact sum_range_congr _ fun x _ => by split; rfl; exact ex_zero'
  · exact ex_zero'
end ShannonKEM.ReedSolomon.Patterns
