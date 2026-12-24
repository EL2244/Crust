import OneWayHelp.World.Reads
import Shared.Probability.Coupling

/-!
# Few queries cannot detect a small random change

Suppose that the world is changed at random, in such a way that no fixed query is likely to notice. Then neither is an
adversary with few queries. We couple the tables of the two worlds optimally, entry by entry, and follow the adversary
in the unchanged world until an answer differs.
-/

noncomputable section
namespace OneWayHelp
open Function

variable {I α : Type} {R : I → Type}

/-- Let `J t` be the entries that are read when the table is `t`. Whether an entry is read does not depend on that
entry, so it costs only its own statistical distance. -/
theorem statDist_le_of_adaptive [Finite I] [DecidableEq I] (μ μ' : ∀ i, Law (R i)) {g g' : (∀ i, R i) → α}
    (bad : (∀ i, R i) → Prop) (J : (∀ i, R i) → Finset I) (adaptive : ∀ t i v, i ∈ J (update t i v) → i ∈ J t)
    (same : ∀ t t', ¬bad t → (∀ i ∈ J t, t' i = t i) → g' t' = g t) :
    statDist ((Law.pi μ).map g) ((Law.pi μ').map g') ≤
      (Law.pi μ).pr bad + (Law.pi μ).ex fun t => ∑ i ∈ J t, statDist (μ i) (μ' i) := by
  have := Fintype.ofFinite I
  choose π coupled optimal using fun i => exists_optimal_coupling (μ i) (μ' i)
  let old (w : ∀ i, R i × R i) (i : I) : R i := (w i).1
  have left : Law.pi μ = (Law.pi π).map old :=
    (congrArg Law.pi (funext fun i => (coupled i).1.symm)).trans (Law.pi_map ..)
  have right : Law.pi μ' = (Law.pi π).map fun w i => (w i).2 :=
    (congrArg Law.pi (funext fun i => (coupled i).2.symm)).trans (Law.pi_map ..)
  have entry (i : I) : ((Law.pi π).pr fun w => i ∈ J (old w) ∧ (w i).1 ≠ (w i).2) ≤
      (Law.pi π).ex fun w => if i ∈ J (old w) then statDist (μ i) (μ' i) else 0 := by
    rw [Law.pr_pi_update π i]
    refine Law.ex_mono _ fun w => ?_
    split_ifs with read
    · exact (Law.pr_mono _ fun v h => by simpa using h.2).trans_eq (optimal i)
    · refine (Law.pr_eq_zero _ fun v h => read (adaptive _ i v.1 ?_)).le
      have : old (update w i v) = update (old w) i v.1 :=
        funext fun j => apply_update (fun j (p : R j × R j) => p.1) w i v j
      exact this ▸ h.1
  rw [left, right, Law.map_map, Law.map_map, Law.pr_map, Law.ex_map]
  calc _ ≤ (Law.pi π).pr fun w => g (old w) ≠ g' fun i => (w i).2 := (close_map_map _ _ _).statDist_le
    _ ≤ ((Law.pi π).pr fun w => bad (old w)) + (Law.pi π).pr fun w => ∃ i, i ∈ J (old w) ∧ (w i).1 ≠ (w i).2 :=
        Law.pr_le_add _ fun w ne => by
          by_contra h
          exact ne (same _ _ (fun b => h (.inl b)) fun i hi => by_contra fun e => h (.inr ⟨i, hi, Ne.symm e⟩)).symm
    _ ≤ _ := add_le_add le_rfl <| (Law.pr_exists_le ..).trans <| (Finset.sum_le_sum fun i _ => entry i).trans_eq <| by
        rw [← Law.ex_sum]
        exact Law.ex_congr _ fun w => by simp

namespace Reads
variable {allowed : I → Prop} {q : ℕ} {f : World → (∀ i, R i) → α}

/-- The queries `S t` to the helper and `J t` to the table, when the world is `Z` and the table is `t`. -/
theorem exists_asked [DecidableEq I] (h : Reads allowed q f) (Z : World) :
    ∃ (S : (∀ i, R i) → Finset (Query (∀ κ, Helper κ))) (J : (∀ i, R i) → Finset I),
      (∀ t, (S t).card ≤ q) ∧ (∀ t, (J t).card ≤ q) ∧ (∀ t, ∀ i ∈ J t, allowed i) ∧
      (∀ t i v, i ∈ J (update t i v) → i ∈ J t) ∧
      ∀ t (Z' : World) t', (∀ x ∈ S t, ask Z'.toHelper x = ask Z.toHelper x) → (∀ i ∈ J t, t' i = t i) →
        f Z' t' = f Z t := by
  have := Classical.decEq (Query (∀ κ, Helper κ))
  induction h with
  | const a => exact ⟨fun _ => ∅, fun _ => ∅, by simp⟩
  | askHelper x f _ ih =>
    obtain ⟨S, J, fewS, fewJ, ok, adaptive, same⟩ := ih (ask Z.toHelper x)
    refine ⟨fun t => insert x (S t), J, fun t => (Finset.card_insert_le ..).trans (Nat.succ_le_succ (fewS t)),
      fun t => Nat.le_succ_of_le (fewJ t), ok, adaptive, fun t Z' t' hS hJ => ?_⟩
    rw [Finset.forall_mem_insert] at hS
    exact (congrArg (f · Z' t') hS.1).trans (same t Z' t' hS.2 hJ)
  | askTable i f hi _ ih =>
    choose S J fewS fewJ ok adaptive same using ih
    refine ⟨fun t => S (t i) t, fun t => insert i (J (t i) t), fun t => Nat.le_succ_of_le (fewS _ t),
      fun t => (Finset.card_insert_le ..).trans (Nat.succ_le_succ (fewJ _ t)),
      fun t => (Finset.forall_mem_insert ..).2 ⟨hi, ok _ t⟩, fun t j v hj => ?_, fun t Z' t' hS hJ => ?_⟩
    · refine Finset.mem_insert.2 (or_iff_not_imp_left.2 fun ne => adaptive _ t j v ?_)
      have := (Finset.mem_insert.1 hj).resolve_left ne
      rwa [update_of_ne (Ne.symm ne)] at this
    · rw [Finset.forall_mem_insert] at hJ
      exact (congrArg (f · Z' t') hJ.1).trans (same _ t Z' t' hS hJ.2)

/-- The world changes from `Z` to a random `Z' o`. If each answer of the helper changes with probability at most `ε`,
and each entry of the table by at most `δ` on average, then `q` queries see a difference of at most `q (ε + δ)`. -/
theorem ex_statDist_le [Finite I] (h : Reads allowed q f) (μ : ∀ i, World → Law (R i)) {O : Type} (ρ : Law O)
    (Z : World) (Z' : O → World) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (answers : ∀ x, (ρ.pr fun o => ask (Z' o).toHelper x ≠ ask Z.toHelper x) ≤ ε)
    (entries : ∀ i, allowed i → (ρ.ex fun o => statDist (μ i Z) (μ i (Z' o))) ≤ δ) :
    (ρ.ex fun o => statDist ((Law.pi fun i => μ i Z).map (f Z)) ((Law.pi fun i => μ i (Z' o)).map (f (Z' o)))) ≤
      q * ε + q * δ := by
  have := Classical.decEq I
  obtain ⟨S, J, fewS, fewJ, ok, adaptive, same⟩ := h.exists_asked Z
  refine (ρ.ex_mono fun o => statDist_le_of_adaptive _ _
    (fun t => ∃ x ∈ S t, ask (Z' o).toHelper x ≠ ask Z.toHelper x) J adaptive
    fun t t' good => same t (Z' o) t' fun x hx => by_contra fun ne => good ⟨x, hx, ne⟩).trans ?_
  rw [Law.ex_add]
  refine add_le_add ((Law.ex_comm ..).trans_le (Law.ex_le_const _ fun t => ?_))
    ((Law.ex_comm ..).trans_le (Law.ex_le_const _ fun t => ?_))
  · exact (ρ.pr_exists_mem_le_card_mul (S t) fun x _ => answers x).trans (by grw [fewS t])
  · grw [Law.ex_sum, Finset.sum_le_card_nsmul _ _ δ fun i hi => entries i (ok t i hi), nsmul_eq_mul, fewJ t]

end Reads
end OneWayHelp
