import SecretSBoxes.Circuits

/-!
# Selecting samples

An attacker cannot choose its samples, but it can choose a short part of each: from a batch of samples, it takes the first
in which that part has the wanted value.
-/

noncomputable section
namespace SecretSBoxes
open Complexity Fintype

/-- Disjoint batches of samples are independent. -/
theorem iid_batches {O H B : Type} [Finite H] [Finite B] (μ : Law O) {M : ℕ} (place : H × B ↪ Fin M) :
    ((μ.iid (Fin M)).map fun data h i => data (place (h, i))) = (μ.iid B).iid H := by
  have flat := Law.pi_map_comp (fun _ : Fin M => μ) place.injective
  rw [Law.pi_uncurry] at flat
  simpa only [Law.map_map, Law.map_id] using congrArg (Law.map · fun data h i => data (h, i)) flat

variable {E D : Type} [Fintype E] [DecidableEq E] [Zero D]

/-- The rest of the first entry whose short part is `e`. -/
def firstWith (e : E) : (b : ℕ) → (Fin b → E × D) → D
  | 0, _ => 0
  | b + 1, batch => if (batch 0).1 = e then (batch 0).2 else firstWith e b fun i => batch i.succ

/-- If the short part is uniform, and the rest then has the law `rest`, the selected entry has the law `rest e`. -/
theorem firstWith_close [Nonempty E] (rest : E → Law D) (e : E) (b : ℕ) : Close ((1 - 1 / card E) ^ b)
    ((((unif E).bind fun e => (rest e).map fun d => (e, d)).iid (Fin b)).map (firstWith e b)) (rest e) := by
  induction b with
  | zero =>
    refine fun P => (abs_sub_le_iff.2 ⟨?_, ?_⟩).trans (pow_zero _).ge <;>
      exact (sub_le_self _ (Law.pr_nonneg _ _)).trans (Law.pr_le_one _ _)
  | succ b later =>
    generalize same : ((unif E).bind fun e => (rest e).map fun d => (e, d)) = μ at later
    have split : (μ.iid (Fin (b + 1))).map (firstWith e (b + 1)) =
        (unif E).bind fun e' => if e' = e then rest e else (μ.iid (Fin b)).map (firstWith e b) := by
      rw [Law.iid, Law.pi_finCons, Law.bind_map]
      conv_lhs => arg 1; rw [← same]
      rw [Law.bind_bind]
      refine Law.bind_congr _ fun e' => ?_
      by_cases found : e' = e <;> simp [firstWith, found, Law.map_map, Law.map_bind]
    have close := Close.bind_ex (unif E) (g := fun _ => rest e) (e := fun e' => if e' = e then 0 else (1 - 1 / card E) ^ b)
      (f := fun e' => if e' = e then rest e else (μ.iid (Fin b)).map (firstWith e b))
      fun e' => by split_ifs; exacts [.refl _, later]
    rwa [Law.bind_const, ← split, Law.ex_ite, pr_unif_eq, mul_zero, zero_add, ← pow_succ'] at close

variable [Bits E] [Faithful E] [Bits D]

omit [Fintype E] in
theorem firstWith_circuit (e : E) (b : ℕ) : HasCirc (firstWith (D := D) e b) (b * (len E + 3 * len D)) := by
  induction b with
  | zero => exact (IsProj.const 0).hasCirc
  | succ b later =>
    have test := (hasCirc_eq_const e).comp (wires fun batch : Fin (b + 1) → E × D => (batch 0).1)
    have choice := test.ite (wires fun batch => (batch 0).2)
      (later.comp (wires fun (batch : Fin (b + 1) → E × D) i => batch i.succ))
    exact (choice.mono (by rw [Nat.succ_mul b]; omega)).congr fun batch => by
      by_cases found : (batch 0).1 = e <;> simp [firstWith, found]

/-- For each `h`, the map `split h` divides a sample into a short uniform part and a rest. One circuit selects, for all
`h` independently, the rest of a sample whose short part is `wanted h`. -/
theorem select_samples [Nonempty E] {O H : Type} [Bits O] [Fintype H] {M k : ℕ} (split : H → O → E × D)
    (free : ∀ h, IsProj (split h)) (wanted : H → E) (enough : card H * (k * card E) ≤ M) :
    ∃ select : (Fin M → O) → H → D, HasCirc select (M * (len E + 3 * len D)) ∧
      ∀ (μ : Law O) (rest : H → E → Law D), (∀ h, μ.map (split h) = (unif E).bind fun e => (rest h e).map fun d => (e, d)) →
        Close (card H / 2 ^ k) ((μ.iid (Fin M)).map select) (Law.pi fun h => rest h (wanted h)) := by
  obtain ⟨place⟩ : Nonempty (H × Fin (k * card E) ↪ Fin M) := Function.Embedding.nonempty_of_card_le (by simpa using enough)
  refine ⟨fun data h => firstWith (wanted h) _ fun i => split h (data (place (h, i))), ?_, fun μ rest laws => ?_⟩
  · refine (HasCirc.pi_const fun h => (firstWith_circuit (wanted h) _).comp_proj
      (.pi fun i => (free h).comp (.apply (place (h, i))))).mono ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ enough
  · have close := Close.pi fun h =>
      (firstWith_close (rest h) (wanted h) (k * card E)).mono (never_happens_le card_pos le_rfl)
    simp only [← laws, Law.iid, Law.pi_map, Law.map_map] at close
    rw [← Law.iid, ← Law.iid, ← iid_batches μ place, Law.map_map] at close
    exact close.mono (by simp [div_eq_mul_inv])

end SecretSBoxes
