import ShiftConjugacy.EdgeShifts
import ShiftConjugacy.Periods.LeastPeriods
/-! The trace of A^k counts the points of period k. -/
namespace ShiftConjugacy.Periods
open Matrix Finset Function
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℕ)

theorem sum_tuples {α : Type} [Fintype α] {k : ℕ} (F : (Fin (k + 1) → α) → ℕ) :
    ∑ f, F f = ∑ a, ∑ f : Fin k → α, F (Fin.cons a f) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]; rfl

/-- An entry of A^(k+1) counts the paths of k + 1 edges. -/
theorem count_paths (k : ℕ) (i j : ι) :
    ∑ f : Fin (k + 1) → Arc A, (if (f 0).1 = i then
      if (∀ a : Fin k, (f a.castSucc).2.1 = (f a.succ).1) ∧ (f (Fin.last k)).2.1 = j then 1 else 0 else 0) =
    (A ^ (k + 1)) i j := by
  induction k generalizing i with
  | zero =>
    rw [sum_tuples]
    refine (sum_congr rfl fun e _ => ?_).trans ((sum_arcs A i fun l => if l = j then 1 else 0).trans (by simp))
    rw [Fintype.sum_unique]
    exact if_congr .rfl (if_congr (and_iff_right fun a => a.elim0) rfl rfl) rfl
  | succ k ih =>
    rw [sum_tuples, pow_succ', Matrix.mul_apply]
    refine (sum_congr rfl fun e _ => ?_).trans (sum_arcs A i fun l => (A ^ (k + 1)) l j)
    by_cases h : e.1 = i
    · rw [ite_eq_left h, ← ih]
      refine sum_congr rfl fun f _ => (ite_eq_left h).trans ?_
      rw [← ite_and]
      refine if_congr ?_ rfl rfl
      rw [Fin.forall_fin_succ, and_assoc]
      exact and_congr eq_comm Iff.rfl
    · rw [ite_eq_right h]; exact sum_eq_zero fun _ _ => ite_eq_right h

/-- So the trace counts the closed paths. -/
theorem count_cycles (k : ℕ) :
    Fintype.card {f : Fin (k + 1) → Arc A // ∀ a, (f a).2.1 = (f (a + 1)).1} = trace (A ^ (k + 1)) := by
  simp only [trace, Matrix.diag_apply, ← count_paths]
  rw [sum_comm, Fintype.card_subtype, card_filter]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  exact if_congr (by rw [Fin.forall_fin_succ']; simp) rfl rfl

/-- A point of period `k` is a closed path of `k` edges, repeated for ever. -/
theorem count_periodic {k : ℕ} (hk : 0 < k) :
    ∃ s : Finset (ℤ → Edge ι), (∀ x, x ∈ s ↔ x ∈ edgeShift A ∧ Periodic x k) ∧ s.card = trace (A ^ k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨π, hπ⟩ : ∃ π : ℤ → Fin (k + 1), ∀ i, ((π i : ℕ) : ℤ) = i % (k + 1 : ℕ) :=
    ⟨fun i => ⟨(i % (k + 1 : ℕ)).toNat, by have := Int.emod_lt_of_pos i (b := (k + 1 : ℕ)) (by omega); omega⟩,
      fun i => Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))⟩
  have inj : ∀ {a b : Fin (k + 1)}, ((a : ℕ) : ℤ) = (b : ℕ) → a = b := fun h => Fin.ext (Int.ofNat_inj.1 h)
  have π_val : ∀ a : Fin (k + 1), π (a : ℕ) = a := fun a => inj (by rw [hπ, Int.emod_eq_of_lt] <;> omega)
  have π_succ : ∀ i, π (i + 1) = π i + 1 := fun i => inj (by simp [Fin.val_add, hπ])
  let F : {f : Fin (k + 1) → Arc A // ∀ a, (f a).2.1 = (f (a + 1)).1} ↪ (ℤ → Edge ι) :=
    ⟨fun f i => (f.1 (π i)).toEdge, fun f g h => Subtype.ext (funext fun a => Arc.toEdge_injective (by
      simpa only [π_val] using congrFun h (a : ℕ)))⟩
  refine ⟨univ.map F, fun x => ?_, by rw [card_map, card_univ, count_cycles]⟩
  rw [Finset.mem_map]
  refine ⟨?_, fun ⟨hx, h⟩ => ?_⟩
  · rintro ⟨f, -, rfl⟩
    exact ⟨(ofArcs (fun i => f.1 (π i)) fun i => by rw [π_succ]; exact f.2 _).2,
      fun i => congrArg (fun a => (f.1 a).toEdge) (inj (by rw [hπ, hπ, Int.add_emod_right]))⟩
  · have same : ∀ i, x (π i : ℕ) = x i := fun i => by rw [hπ, periodic_emod h]
    refine ⟨⟨fun a => arcAt ⟨x, hx⟩ (a : ℕ), fun a => ?_⟩, mem_univ _, funext same⟩
    change (x _).tgt = (x _).src
    rw [(hx _).2, ← same, π_succ, π_val]

end ShiftConjugacy.Periods
