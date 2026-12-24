import ThreeXors.AnyPredicate.DistinctPositions.ConditioningOnDistinctness
import ThreeXors.AnyPredicate.ToParities.SumOfNoisyParities
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples

/-! # The square array

Suppose that noisy parities are available only for the K-tuples in a set D, such as those with distinct positions. The
sum of K of them is a noisy parity on a square array of positions, and their tuples may be taken as its rows or as its
columns. Rejection sampling makes the array uniform among those whose rows, or whose columns, all lie in D
(`squareTrial_is_parity`). If D is invariant under shifts, this squares the fraction of missing tuples, up to a factor
K² (`pr_not_rowsOrColumnsIn_le`).

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace DistinctPositions
open Pke KeySearch Finset Classical NoisyPredicate
open AnyPredicate (Hyperedge)

/-- The rule for conditioning on D, when the subset is described by another type Ω. -/
theorem pr_equiv_subtype_mul_pr {Ω R : Type} [Finite Ω] [Nonempty Ω] [Finite R] [Nonempty R] {D : R → Prop}
    (e : Ω ≃ {a // D a}) (E : R → Prop) :
    ((unif Ω).pr fun ω => E (e ω).1) * (unif R).pr D = (unif R).pr fun a => D a ∧ E a := by
  haveI : Nonempty {a // D a} := ⟨e (Classical.choice inferInstance)⟩
  rw [← pr_subtype_mul_pr D E, ← law_bijective e.bijective, pr_law]

theorem unif_pr_pos_of_witness {R : Type} [Finite R] [Nonempty R] {D : R → Prop} {a : R} (h : D a) :
    0 < (unif R).pr D := by
  have := Fintype.ofFinite R
  refine lt_of_lt_of_le ?_ (Law.pr_mono _ (E := (· = a)) fun b e => e ▸ h)
  rw [pr_unif_eq]
  exact one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

/-- Splits a union into two disjoint cases. -/
theorem pr_or_and_eq_add {R : Type} (μ : Law R) (D D' E : R → Prop) :
    (μ.pr fun a => (D a ∨ D' a) ∧ E a) = (μ.pr fun a => D a ∧ E a) + μ.pr fun a => D' a ∧ ¬D a ∧ E a := by
  rw [Law.pr_eq, Law.pr_eq, Law.pr_eq, ← Law.ex_add]
  refine congrArg _ (funext fun a => ?_)
  by_cases a1 : D a <;> by_cases a2 : D' a <;> by_cases a3 : E a <;> simp [a1, a2, a3]

variable {w K : ℕ} {N : Type} [Finite N] [Nonempty N]

/-- One sample of a noisy parity of the key x, as a pair of its tuple and its output. -/
def noisyParitySample (ν : N → F2) (x : Key w) (ω : Hyperedge w K × N) : Hyperedge w K × F2 :=
  (ω.1, par K ν (fun l => x (ω.1 l)) ω.2)

/-- One sample of a noisy parity whose tuple is uniform in the set D. -/
def noisyParitySampleIn (D : Hyperedge w K → Prop) (ν : N → F2) (x : Key w) (ω : {a // D a} × N) : Hyperedge w K × F2 :=
  noisyParitySample ν x (ω.1.1, ω.2)

/-- A tuple in D together with a coin is the same as a pair whose tuple lies in D. -/
def subtypeTimesCoinEquiv {R : Type} (D : R → Prop) (N : Type) : {a // D a} × N ≃ {q : R × N // D q.1} :=
  ⟨fun ω => ⟨(ω.1.1, ω.2), ω.1.2⟩, fun q => (⟨q.1.1, q.2⟩, q.1.2), fun _ => rfl, fun _ => rfl⟩

/-- The set D of tuples is invariant under adding one string to all positions. -/
def ClosedUnderShift (D : Hyperedge w K → Prop) : Prop := ∀ a c, D a → D fun l => a l + c

/-- Restricting the tuple to D changes the distribution of a sample by at most the fraction of tuples outside D. -/
theorem noisyParitySampleIn_close (D : Hyperedge w K → Prop) [Nonempty {a // D a}] (ν : N → F2) (x : Key w) :
    Close ((unif (Hyperedge w K)).pr fun a => ¬D a) (law (noisyParitySampleIn D ν x)) (law (noisyParitySample ν x)) :=
  fun E => by
  have c := pr_equiv_subtype_mul_pr (subtypeTimesCoinEquiv D N) fun q => E (noisyParitySample ν x q)
  have o := (Law.pr_mono (unif (Hyperedge w K × N)) (E := fun q => E (noisyParitySample ν x q))
    fun q h => (Classical.em (D q.1)).imp (fun d => And.intro d h) id).trans (Law.pr_or_le _ _ _)
  have m := Law.pr_mono (unif (Hyperedge w K × N)) (E := fun q => D q.1 ∧ E (noisyParitySample ν x q)) fun q h => h.2
  rw [pr_unif_fst (Ξ := N) D] at c
  rw [pr_unif_fst (Ξ := N) fun a => ¬D a] at o
  rw [pr_law, pr_law, abs_le]
  have a0 := (unif ({a // D a} × N)).pr_nonneg fun ω => E (noisyParitySampleIn D ν x ω)
  have a1 := (unif ({a // D a} × N)).pr_le_one fun ω => E (noisyParitySampleIn D ν x ω)
  have r1 := (unif (Hyperedge w K)).pr_le_one D
  replace c : ((unif ({a // D a} × N)).pr fun ω => E (noisyParitySampleIn D ν x ω)) * _ = _ := c
  rw [Law.pr_not] at o ⊢
  have t1 := mul_le_mul_of_nonneg_left r1 a0
  have t2 := mul_le_mul_of_nonneg_right a1 (sub_nonneg.2 r1)
  rw [mul_sub] at t2
  constructor <;> linarith

/-- The transpose of a square array of positions. -/
def transposeTuples (W : Fin K → Hyperedge w K) : Fin K → Hyperedge w K := fun i l => W l i

/-- All rows of the array W lie in D. -/
def AllRowsIn (D : Hyperedge w K → Prop) (W : Fin K → Hyperedge w K) : Prop := ∀ i, D (W i)

/-- The K² positions a, arranged as a square, have all their rows in D or all their columns in D. -/
def RowsOrColumnsIn (D : Hyperedge w K → Prop) (a : Hyperedge w (K * K)) : Prop :=
  AllRowsIn D ((concatTuplesEquiv w K K).symm a) ∨ AllRowsIn D (transposeTuples ((concatTuplesEquiv w K K).symm a))

theorem closedUnderShift_rowsOrColumnsIn {D : Hyperedge w K → Prop} (h : ClosedUnderShift D) :
    ClosedUnderShift (RowsOrColumnsIn D) := fun _ c d => d.imp (fun r i => h _ c (r i)) fun r i => h _ c (r i)

theorem nonempty_rowsOrColumnsIn (D : Hyperedge w K → Prop) [n : Nonempty {a // D a}] :
    Nonempty {a // RowsOrColumnsIn D a} :=
  ⟨⟨concatTuplesEquiv w K K fun _ => n.some.1, .inl (by rw [Equiv.symm_apply_apply]; exact fun _ => n.some.2)⟩⟩

/-- The fraction of missing tuples is squared, up to a factor K². A missing array has both a row and a column outside D.
These share an entry, but they are independent events, because D is invariant under shifts. -/
theorem pr_not_rowsOrColumnsIn_le {D : Hyperedge w K → Prop} (h : ClosedUnderShift D) :
    ((unif (Hyperedge w (K * K))).pr fun a => ¬RowsOrColumnsIn D a) ≤
      K ^ 2 * ((unif (Hyperedge w K)).pr fun a => ¬D a) ^ 2 := by
  -- Bound the probability that row i and column j both lie outside D.
  have one (c : Fin K × Fin K) : ((unif (Fin K → Hyperedge w K)).pr fun W => ¬D (W c.1) ∧ ¬D (transposeTuples W c.2)) ≤
      ((unif (Hyperedge w K)).pr fun a => ¬D a) ^ 2 := by
    obtain ⟨i, j⟩ := c
    -- Replace column j by a fresh tuple, shifted so that it agrees with row i. The array is still uniform.
    let Ψ : (Fin K → Hyperedge w K) × Hyperedge w K → Fin K → Hyperedge w K :=
      fun z p q => if q = j then z.2 p + (z.1 i j - z.2 i) else z.1 p q
    have l : law Ψ = unif _ := law_of_surjective (AddMonoidHom.mk' Ψ fun a b => funext fun p => funext fun q => by
        show (if q = j then a.2 p + b.2 p + (a.1 i j + b.1 i j - (a.2 i + b.2 i)) else a.1 p q + b.1 p q) =
          (if q = j then a.2 p + (a.1 i j - a.2 i) else a.1 p q) + if q = j then b.2 p + (b.1 i j - b.2 i) else b.1 p q
        split
        · funext t
          show a.2 p t + b.2 p t + (a.1 i j t + b.1 i j t - (a.2 i t + b.2 i t)) =
            a.2 p t + (a.1 i j t - a.2 i t) + (b.2 p t + (b.1 i j t - b.2 i t))
          ring
        · rfl)
      fun W => ⟨(W, transposeTuples W j), funext fun p => funext fun q => by
        show (if q = j then W p j + (W i j - W i j) else W p q) = W p q
        split
        · next e => rw [sub_self, add_zero, e]
        · rfl⟩
    -- Row i is unchanged, and the shift keeps a fresh tuple in D inside D.
    have r := pr_unif_and (fun W : Fin K → Hyperedge w K => ¬D (W i)) fun b : Hyperedge w K => ¬D b
    have r2 : ((unif (Fin K → Hyperedge w K)).pr fun W => ¬D (W i)) = (unif (Hyperedge w K)).pr fun a => ¬D a :=
      congrArg (fun μ : Law (Hyperedge w K) => μ.pr fun a => ¬D a) (law_apply (K := fun _ : Fin K => Hyperedge w K) i)
    rw [r2, ← _root_.sq] at r
    rw [← l, pr_law, ← r]
    refine Law.pr_mono _ fun z g => ⟨fun d => g.1 ?_, fun d => g.2 ?_⟩
    · have e : Ψ z i = z.1 i := funext fun q => by
        show (if q = j then z.2 i + (z.1 i j - z.2 i) else z.1 i q) = _
        split
        · next e => rw [e, add_comm, sub_add_cancel]
        · rfl
      exact e ▸ d
    · have e : transposeTuples (Ψ z) j = fun p => z.2 p + (z.1 i j - z.2 i) := funext fun p => ite_eq_left rfl
      exact e ▸ h _ _ d
  -- Take a union bound over the K² pairs of a row and a column.
  have un := Law.pr_exists_le_card_mul_const _ one
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← _root_.sq] at un
  rw [← law_bijective (concatTuplesEquiv w K K).bijective, pr_law]
  refine le_trans (Law.pr_mono _ fun W g => ?_) un
  unfold RowsOrColumnsIn at g
  rw [Equiv.symm_apply_apply] at g
  obtain ⟨i, a⟩ := not_forall.1 fun r => g (.inl r)
  obtain ⟨j, b⟩ := not_forall.1 fun r => g (.inr r)
  exact ⟨(i, j), a, b⟩

/-- One trial of rejection sampling. It adds K noisy parities, and the coin c decides whether their tuples become the
rows or the columns. As columns they are accepted only if some row lies outside D, so that no array arises twice. -/
def squareTrial (D : Hyperedge w K → Prop) (c : F2) (z : Fin K → Hyperedge w K × F2) : F2 × Hyperedge w (K * K) × F2 :=
  if c = 0 then (1, concatTuples fun i => (z i).1, ∑ i, (z i).2)
  else (if AllRowsIn D (transposeTuples fun i => (z i).1) then 0 else 1,
    concatTuples (transposeTuples fun i => (z i).1), ∑ i, (z i).2)

/-- The trial accepts with probability at least 1/2, and then gives exactly a noisy parity on a uniform array whose rows
or columns lie in D. Its noise is the sum of K noise bits. -/
theorem squareTrial_is_parity (D : Hyperedge w K → Prop) [n : Nonempty {a // D a}] [Nonempty {a // RowsOrColumnsIn D a}]
    (ν : N → F2) (x : Key w) :
    ∃ p : ℝ, 1 / 2 ^ 1 ≤ p ∧ ∀ E : Hyperedge w (K * K) × F2 → Prop,
      ((unif ((Fin K → {a // D a} × N) × F2)).pr fun ω =>
        (squareTrial D ω.2 fun i => noisyParitySampleIn D ν x (ω.1 i)).1 = 1 ∧
        E (squareTrial D ω.2 fun i => noisyParitySampleIn D ν x (ω.1 i)).2) =
      p * (law (noisyParitySampleIn (RowsOrColumnsIn D) (fun n : Fin K → N => ∑ a, ν (n a)) x)).pr E := by
  -- The probability p of acceptance is half the ratio of the allowed arrays to those whose rows lie in D.
  let R := (Fin K → Hyperedge w K) × (Fin K → N)
  have ρ0 : 0 < (unif R).pr fun q => AllRowsIn D q.1 :=
    unif_pr_pos_of_witness (a := (fun _ => n.some.1, fun _ => Classical.choice inferInstance)) fun _ => n.some.2
  have ρ1 := Law.pr_mono (unif R) (E := fun q => AllRowsIn D q.1)
      (E' := fun q => AllRowsIn D q.1 ∨ AllRowsIn D (transposeTuples q.1)) fun q => .inl
  refine ⟨((unif R).pr fun q => AllRowsIn D q.1 ∨ AllRowsIn D (transposeTuples q.1)) /
    ((unif R).pr fun q => AllRowsIn D q.1) / 2, ?_, fun E => ?_⟩
  · have := (one_le_div ρ0).2 ρ1
    linarith
  -- Write both distributions as a uniform array, conditioned on its rows, or on its rows or columns.
  let E0 : R → Prop := fun q => E (noisyParitySample (fun n : Fin K → N => ∑ a, ν (n a)) x (concatTuples q.1, q.2))
  let e1 : (Fin K → {a // D a} × N) ≃ {q : R // AllRowsIn D q.1} :=
    ⟨fun ω => ⟨(fun i => (ω i).1.1, fun i => (ω i).2), fun i => (ω i).1.2⟩, fun q i => (⟨q.1.1 i, q.2 i⟩, q.1.2 i),
      fun _ => rfl, fun _ => rfl⟩
  let e2 : {a // RowsOrColumnsIn D a} × (Fin K → N) ≃ {q : R // AllRowsIn D q.1 ∨ AllRowsIn D (transposeTuples q.1)} :=
    ⟨fun ω => ⟨((concatTuplesEquiv w K K).symm ω.1.1, ω.2), ω.1.2⟩,
      fun q =>
        (⟨concatTuplesEquiv w K K q.1.1, by unfold RowsOrColumnsIn; rw [Equiv.symm_apply_apply]; exact q.2⟩, q.1.2),
      fun ω => Prod.ext (Subtype.ext ((concatTuplesEquiv w K K).apply_symm_apply _)) rfl,
      fun q => Subtype.ext (Prod.ext ((concatTuplesEquiv w K K).symm_apply_apply _) rfl)⟩
  let e3 : R ≃ R :=
    ⟨fun q => (transposeTuples q.1, q.2), fun q => (transposeTuples q.1, q.2), fun _ => rfl, fun _ => rfl⟩
  have c0 := pr_equiv_subtype_mul_pr e1 E0
  have c1 := pr_equiv_subtype_mul_pr e1 fun q => ¬AllRowsIn D (transposeTuples q.1) ∧ E0 (transposeTuples q.1, q.2)
  have c2 := pr_equiv_subtype_mul_pr e2 E0
  -- An allowed array either has all rows in D, or is the transpose of such an array and is not one itself.
  have c3 : ((unif R).pr fun q =>
        AllRowsIn D q.1 ∧ ¬AllRowsIn D (transposeTuples q.1) ∧ E0 (transposeTuples q.1, q.2)) =
      (unif R).pr fun q => AllRowsIn D (transposeTuples q.1) ∧ ¬AllRowsIn D q.1 ∧ E0 q :=
    congrArg (fun μ : Law R => μ.pr fun q => AllRowsIn D (transposeTuples q.1) ∧ ¬AllRowsIn D q.1 ∧ E0 q)
      (law_bijective e3.bijective)
  rw [pr_or_and_eq_add, ← c3, ← c0, ← c1] at c2
  have lab (ω : Fin K → {a // D a} × N) :
      ∑ i, (noisyParitySampleIn D ν x (ω i)).2 = ∑ a, ∑ l, x ((ω a).1.1 l) + ∑ a, ν (ω a).2 := sum_add_distrib
  have b : (law (noisyParitySampleIn (RowsOrColumnsIn D) (fun n : Fin K → N => ∑ a, ν (n a)) x)).pr E =
      (unif ({a // RowsOrColumnsIn D a} × (Fin K → N))).pr fun ω => E0 (e2 ω).1 := by
    rw [pr_law]
    exact congrArg _ (funext fun ω =>
      congrArg (fun a => E (noisyParitySample (fun n : Fin K → N => ∑ a, ν (n a)) x (a, ω.2)))
      ((concatTuplesEquiv w K K).apply_symm_apply _).symm)
  -- The coin 0 gives the first kind.
  have a0 : ((unif (Fin K → {a // D a} × N)).pr fun ω =>
        (squareTrial D 0 fun i => noisyParitySampleIn D ν x (ω i)).1 = 1 ∧
        E (squareTrial D 0 fun i => noisyParitySampleIn D ν x (ω i)).2) =
      (unif (Fin K → {a // D a} × N)).pr fun ω => E0 (e1 ω).1 := congrArg _ (funext fun ω => by
    unfold squareTrial
    rw [ite_eq_left rfl, lab, ← sum_concatTuples]
    exact propext ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩)
  -- The coin 1 gives the second kind, since transposing does not change the parity.
  have a1 : ((unif (Fin K → {a // D a} × N)).pr fun ω =>
        (squareTrial D 1 fun i => noisyParitySampleIn D ν x (ω i)).1 = 1 ∧
        E (squareTrial D 1 fun i => noisyParitySampleIn D ν x (ω i)).2) =
      (unif (Fin K → {a // D a} × N)).pr fun ω => ¬AllRowsIn D (transposeTuples (e1 ω).1.1) ∧
        E0 (transposeTuples (e1 ω).1.1, (e1 ω).1.2) := congrArg _ (funext fun ω => by
    unfold squareTrial
    have t : ∑ a, ∑ l, x ((ω a).1.1 l) = ∑ p, x (concatTuples (transposeTuples fun i => (ω i).1.1) p) :=
      sum_comm.trans (sum_concatTuples x (transposeTuples fun i => (ω i).1.1)).symm
    rw [ite_eq_right (by decide), lab, t]
    refine propext (and_congr ?_ Iff.rfl)
    show (if AllRowsIn D (transposeTuples (e1 ω).1.1) then (0 : F2) else 1) = 1 ↔ _
    split
    · next c => exact ⟨fun h => absurd h (by decide), fun h => absurd c h⟩
    · next c => exact ⟨fun _ => c, fun _ => rfl⟩)
  -- Average over the coin.
  rw [← law_bijective (Equiv.prodComm _ _).bijective, pr_law, pr_unif_prod, ex_unif_F2, b]
  refine (congrArg (· / 2) (congrArg₂ (· + ·) a0 a1)).trans ?_
  rw [← add_mul] at c2
  show (_ + _) / 2 = _
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm, c2, mul_div_assoc, div_self ρ0.ne', mul_one]

end DistinctPositions
