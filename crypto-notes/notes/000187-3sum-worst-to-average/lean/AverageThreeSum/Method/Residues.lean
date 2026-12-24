import AverageThreeSum.Method.Solvers
import MerklePuzzles.Vectors.FromIntegers

/-!
# From vectors to residues (Lemma 6.11)

The reduction works with vectors over a small field, and the solver may expect residues modulo `P`. We read a vector as
the digits of a number. This respects sums except for the carries, so we try all patterns of carries.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter
open scoped Classical

section
variable {C E J : Type} [Fintype C] {q m ℓ : ℕ} [NeZero q] (P : ℕ)

/-- The number with the digits `v` is below the largest multiple of `P` that is at most `q ^ m`. -/
abbrev IsSmall (v : Fin m → ZMod q) : Prop := (number v).val < count (Fin m → ZMod q) / P * P

/-- The number with the digits `v`, modulo `P`. If it is not small, it is replaced by a fresh residue. -/
def residue (v : Fin m → ZMod q) (fresh : ZMod P) : ZMod P := if IsSmall P v then ((number v).val : ZMod P) else fresh

/-- The sum of some numbers whose digits add up to `σ` with the carries `c`. -/
def withCarries (σ : Fin m → ZMod q) (c : Fin m → Fin ℓ) : ZMod P :=
  (number σ).val + ∑ i, (q * (c i).val * q ^ i.val : ZMod P)

/-- **Lemma 6.11(b),** for any number of terms. A carry is at most this number. -/
theorem exists_carries (terms : Fintype.card C < ℓ) (v : C → Fin m → ZMod q) :
    ∃ c : Fin m → Fin ℓ, withCarries P (∑ t, v t) c = ∑ t, ((number (v t)).val : ZMod P) := by
  let column (i : Fin m) : ℕ := ∑ t, (v t i).val
  have digits (u : Fin m → ZMod q) : (number u).val = ∑ i : Fin m, (u i).val * q ^ i.val :=
    (number_table u).trans (Finset.sum_congr rfl fun _ _ => congrArg (· * _) (number_zmod _))
  have carried (i : Fin m) : ((∑ t, v t) i).val + q * (column i / q) = ∑ t, (v t i).val := by
    have digit : (∑ t, v t) i = (column i : ZMod q) := by
      simp only [column, Finset.sum_apply, Nat.cast_sum, ZMod.natCast_zmod_val]
    rw [digit, ZMod.val_natCast, Nat.mod_add_div]
  have bounded (i : Fin m) : column i ≤ q * Fintype.card C :=
    (Finset.sum_le_sum fun t _ => (ZMod.val_lt (v t i)).le).trans_eq (by simp [mul_comm])
  refine ⟨fun i => ⟨column i / q, (Nat.div_le_of_le_mul (bounded i)).trans_lt terms⟩, ?_⟩
  simp only [withCarries, digits, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_mul, ← Nat.cast_mul, ← Nat.cast_add, carried, Nat.cast_sum, Finset.sum_mul]

variable [NeZero P]

/-- Every residue comes from equally many small vectors. -/
theorem sum_small (φ : ZMod P → ℝ) :
    (∑ v : Fin m → ZMod q, if IsSmall P v then φ (number v).val else 0) = (q ^ m / P : ℕ) * ∑ z, φ z := by
  have period : ∑ i ∈ Finset.range P, φ i = ∑ z, φ z :=
    (Finset.sum_range _).trans (Fintype.sum_equiv number.symm _ _ fun i => congrArg φ (number_symm_zmod i).symm)
  have periods (k : ℕ) : ∑ i ∈ Finset.range (k * P), φ i = k * ∑ z, φ z := by
    induction k with
    | zero => simp
    | succ k ih => simp [add_mul, Finset.sum_range_add, ih, period]
  have fits := Nat.div_mul_le_self (q ^ m) P
  calc _ = ∑ i ∈ Finset.range (q ^ m), if i < q ^ m / P * P then φ i else 0 := by
        rw [Finset.sum_range]
        exact Fintype.sum_equiv (number (J := Fin m → ZMod q)) _ _ fun _ => if_congr Iff.rfl rfl rfl
    _ = _ := by
        rw [← periods, ← Finset.sum_filter]
        exact Finset.sum_congr (Finset.ext fun i => by simp; omega) fun _ _ => rfl

/-- **Lemma 6.11(a), first part.** -/
theorem half_le_pr_small (enough : P ≤ q ^ m) : 1 / 2 ≤ (unif (Fin m → ZMod q)).pr (IsSmall P) := by
  have vectors : Fintype.card (Fin m → ZMod q) = q ^ m := card_eq_count _
  have exactly : (unif (Fin m → ZMod q)).pr (IsSmall P) = (q ^ m / P : ℕ) * P / Fintype.card (Fin m → ZMod q) := by
    rw [Law.pr_eq, ex_unif, sum_small P fun _ => 1]
    simp
  have rest : q ^ m < q ^ m / P * P + P := Nat.lt_div_mul_add (NeZero.pos P)
  have one : P ≤ q ^ m / P * P := Nat.le_mul_of_pos_left P (Nat.div_pos enough (NeZero.pos P))
  rw [exactly, div_le_div_iff₀ two_pos (Nat.cast_pos.2 Fintype.card_pos), vectors]
  exact_mod_cast (by omega : 1 * q ^ m ≤ q ^ m / P * P * 2)

/-- **Lemma 6.11(a), second part.** The residue is uniform, and independent of whether the vector is small. -/
theorem law_residue :
    (((unif (Fin m → ZMod q)).prod (unif (ZMod P))).map fun p => (IsSmall P p.1, residue P p.1 p.2)) =
      ((unif (Fin m → ZMod q)).map (IsSmall P)).prod (unif (ZMod P)) := by
  refine Law.ext' fun φ => sub_eq_zero.1 ?_
  let centred (z : ZMod P) : ℝ := φ (True, z) - (unif (ZMod P)).ex fun z => φ (True, z)
  have zero : ∑ z, centred z = 0 := by rw [sum_eq_card_mul_ex_unif, Law.ex_sub, Law.ex_const, sub_self, mul_zero]
  simp only [Law.ex_map, Law.ex_prod]
  rw [← Law.ex_sub]
  calc _ = (unif (Fin m → ZMod q)).ex fun v => if IsSmall P v then centred (number v).val else 0 :=
        Law.ex_congr _ fun v => by by_cases small : IsSmall P v <;> simp [residue, centred, small]
    _ = 0 := by rw [ex_unif, sum_small, zero, mul_zero, zero_div]

variable [Finite E]

/-- The same for a whole table: given that the entries at some positions are small, the residues are still uniform. -/
theorem ex_residues {position : C → E} (distinct : Function.Injective position) (φ : (E → ZMod P) → ℝ) :
    ((unif (E → Fin m → ZMod q)).ex fun v => (unif (E → ZMod P)).ex fun fresh =>
      (if ∀ t, IsSmall P (v (position t)) then 1 else 0) * φ fun e => residue P (v e) (fresh e)) =
    (unif (Fin m → ZMod q)).pr (IsSmall P) ^ Fintype.card C * (unif (E → ZMod P)).ex φ := by
  let allSmall (small : E → Prop) : ℝ := if ∀ t, small (position t) then 1 else 0
  let test (x : E → Prop × ZMod P) : ℝ := (allSmall fun e => (x e).1) * φ fun e => (x e).2
  have independent := congrArg (fun μ => (Law.pi fun _ : E => μ).ex test) (law_residue (q := q) (m := m) P)
  simp only [test, Law.pi_map, Law.pi_prod, Law.ex_map, Law.ex_prod, ← unif_pi] at independent
  refine Eq.trans (by simp only [allSmall]; congr!) (independent.trans ?_)
  rw [← pr_unif_forall, ← pr_unif_comp (law_restrict distinct), Law.pr_eq]
  simp only [Law.ex_const_mul, Law.ex_mul_const, allSmall]
  congr!

variable (ℓ) in
/-- Turn all entries into residues, and call `A` once for each pattern of carries. -/
def throughResidues (A : (E → ZMod P) × ZMod P → Law (Set J)) (input : (E → Fin m → ZMod q) × (Fin m → ZMod q)) :
    Law (Set J) :=
  (unif (E → ZMod P)).bind fun fresh =>
    collect fun c : Fin m → Fin ℓ => A (fun e => residue P (input.1 e) (fresh e), withCarries P input.2 c)

/-- If the entries on `j` are small, then one of the calls gets the right target. -/
theorem listsTarget_le_throughResidues (terms : Fintype.card C < ℓ) (enough : P ≤ q ^ m)
    (A : (E → ZMod P) × ZMod P → Law (Set J)) {position : J → C → E} {j : J}
    (distinct : Function.Injective (position j)) : listsTarget position A j ≤
      2 ^ Fintype.card C * listsTarget position (throughResidues (q := q) (m := m) ℓ P A) j := by
  let finds (h : E → ZMod P) : ℝ := (A (h, ∑ t, h (position j t))).pr (j ∈ ·)
  have small := half_le_pr_small P enough
  have nonneg : 0 ≤ (unif _).ex finds := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..
  rw [← div_le_iff₀' (by positivity), ← one_div_mul_eq_div, ← one_div_pow]
  calc (1 / 2) ^ Fintype.card C * (unif _).ex finds
    _ ≤ (unif (Fin m → ZMod q)).pr (IsSmall P) ^ Fintype.card C * (unif _).ex finds := by gcongr
    _ ≤ _ := ?_
  rw [← ex_residues P distinct]
  refine Law.ex_mono _ fun v => Law.ex_mono (unif _) fun fresh => ?_
  split_ifs with small
  · obtain ⟨c, right⟩ := exists_carries P terms fun t => v (position j t)
    exact le_of_eq_of_le (by simp only [one_mul, finds, right, residue, small, ite_true]) (pr_le_pr_collect _ c j)
  · exact (zero_mul _).trans_le (Law.pr_nonneg ..)

end

variable [Scale]

/-- The field grows with `N`, so a vector with `O(log N)` bits has only `N ^ o(1)` patterns of carries. -/
theorem small_carries {K : ℕ} (pos : 0 < K) {m : ℕ → ℕ} (poly : Poly fun N => fieldSize K N ^ m N) (ℓ : ℕ) :
    Small fun N => ℓ ^ m N := .of_pow_le poly fun k => by
  filter_upwards [eventually_le_logScale (ℓ ^ k)] with N large
  have field : logScale N + 1 ≤ fieldSize K N := (Nat.le_mul_of_pos_left _ pos).trans (le_leastPrime _)
  exact (pow_right_comm ℓ (m N) k).trans_le (Nat.pow_le_pow_left (by omega) _)

variable [Model] {C : Type} [Fintype C] {E J : ℕ → Type} [∀ N, Stored (J N)] [∀ N, Fintype (J N)] [Sized J 0]
  [∀ N, Stored (E N)] [∀ N, Numbered (E N)] [∀ N, Finite (E N)] [Index E] {position : ∀ N, J N → C → E N}
  {good : Set ℕ} {s x : ℝ}

/-- **Lemma 6.11.** A solver modulo `P` is as good as one for vectors, if there are at least `P` of them. -/
theorem Searches.of_residues {P : ℕ → ℕ} [Param P] [∀ N, NeZero (P N)]
    (h : Searches good position (fun N => ZMod (P N)) s x) (distinct : ∀ N j, Function.Injective (position N j))
    {K : ℕ} (pos : 0 < K) (m : ℕ → ℕ) [Param m] [Small m] (poly : Poly fun N => fieldSize K N ^ m N)
    (enough : ∀ᶠ N in atTop, P N ≤ fieldSize K N ^ m N) :
    Searches good position (fun N => Fin (m N) → ZMod (fieldSize K N)) s x := by
  obtain ⟨reads, A, T, cost, _, _, succeeds⟩ := h
  obtain ⟨ℓ, terms⟩ := exists_gt (Fintype.card C)
  have := cost.nonneg
  have : Few fun N => Fin (m N) → Fin ℓ := ⟨small_carries pos poly ℓ⟩
  obtain ⟨_, _⟩ := poly
  have calls : Fast s fun N
      (p : ((E N → Fin (m N) → ZMod (fieldSize K N)) × (Fin (m N) → ZMod (fieldSize K N))) × (E N → ZMod (P N)))
      (c : Fin (m N) → Fin ℓ) => (fun e => residue (P N) (p.1.1 e) (p.2 e), withCarries (P N) p.1.2 c) :=
    Fast.of_local (by unfold residue withCarries; dsimp only [IsSmall]; locality)
  refine ⟨reads, fun N => throughResidues ℓ (P N) (A N), fun N => T N * 2 ^ Fintype.card C,
    Prints.draw (Prints.each calls cost), inferInstance, .infer, ?_⟩
  filter_upwards [succeeds, enough] with N succeeds enough mem
  refine (succeeds mem).trans ?_
  push_cast
  rw [mul_assoc, Finset.mul_expect _ _ (2 ^ _)]
  gcongr _ * ?_
  exact Finset.expect_le_expect fun j _ => listsTarget_le_throughResidues (P N) terms enough (A N) (distinct N j)

end AverageThreeSum
