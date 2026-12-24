import TowerProofs.ProofCore
/-! Lazy sampling for any ideal primitive that is uniform on a finite set Ω, and any oracle program. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype
namespace TowerProofs
/-- An ideal primitive: uniform ω in Ω; the query q shows the entry ans ω q; Gr ω is the set of entries of ω. -/
structure Ideal (Qy Ent : Type) where
  Ω : Type
  fin : Fintype Ω
  ans : Ω → Qy → Ent
  Gr : Ω → Ent → Prop
  gr_ans : ∀ ω q, Gr ω (ans ω q)
  ans_gr : ∀ ω ω' q, Gr ω (ans ω' q) → ans ω q = ans ω' q
attribute [instance] Ideal.fin
namespace Ideal
variable {Qy Ent α : Type} (I : Ideal Qy Ent)
noncomputable def con (D : Finset Ent) : Finset I.Ω := {ω | ∀ e ∈ D, I.Gr ω e}
/-- D and all entries that the program is shown -/
noncomputable def log (ω : I.Ω) : OP Qy Ent α → Finset Ent → Finset Ent
  | .ret _, D => D
  | .ask q k, D => log ω (k (I.ans ω q)) (insert (I.ans ω q) D)
noncomputable def cost (b : Finset Ent → Qy → ℝ) (ω : I.Ω) : OP Qy Ent α → Finset Ent → ℝ
  | .ret _, _ => 0
  | .ask q k, D => b D q + cost b ω (k (I.ans ω q)) (insert (I.ans ω q) D)
theorem cost_nonneg {b : Finset Ent → Qy → ℝ} (h : ∀ D q, 0 ≤ b D q) (ω) (p : OP Qy Ent α) (D) : 0 ≤ I.cost b ω p D := by
  induction p generalizing D with
  | ret => exact le_rfl
  | ask q k ih => exact add_nonneg (h _ _) (ih _ _)
theorem sub_log (ω) (p : OP Qy Ent α) (D) : D ⊆ I.log ω p D := by
  induction p generalizing D with
  | ret => exact Subset.rfl
  | ask q k ih => exact (subset_insert _ _).trans (ih _ _)
theorem log_gr (ω) (p : OP Qy Ent α) (D) (h : ∀ e ∈ D, I.Gr ω e) : ∀ e ∈ I.log ω p D, I.Gr ω e := by
  induction p generalizing D with
  | ret => exact h
  | ask q k ih => exact ih _ _ (forall_mem_insert _ _ _ |>.mpr ⟨I.gr_ans _ _, h⟩)
theorem calls_log (ω) (p : OP Qy Ent α) (D) : ∀ c ∈ p.calls (I.ans ω), c.2 ∈ I.log ω p D := by
  induction p generalizing D with
  | ret => simp [OP.calls]
  | ask q k ih =>
    intro c m
    rcases List.mem_cons.mp m with rfl | m
    exacts [I.sub_log ω (k _) (insert _ D) (mem_insert_self _ _), ih _ _ c m]
theorem mem_con {D ω} : ω ∈ I.con D ↔ ∀ e ∈ D, I.Gr ω e := by simp [con]
theorem fiber (D q) (ω' : I.Ω) : {ω ∈ I.con D | I.ans ω q = I.ans ω' q} = I.con (insert (I.ans ω' q) D) := by
  ext ω; simp only [con, mem_filter, mem_univ, true_and, forall_mem_insert]
  exact ⟨fun h => ⟨h.2 ▸ I.gr_ans ω q, h.1⟩, fun h => ⟨h.2, I.ans_gr _ _ _ h.1⟩⟩

/-- If one more answer moves a log D into R for at most a b D q fraction of the primitives that agree with D,
the final log is in R with probability at most the mean sum of b along the run. R need not be monotone. -/
theorem lazy (R : Finset Ent → Prop) (b : Finset Ent → Qy → ℝ) (h0 : ∀ D q, 0 ≤ b D q)
    (hb : ∀ D q, ¬ R D → (#{ω ∈ I.con D | R (insert (I.ans ω q) D)} : ℝ) ≤ b D q * #(I.con D))
    (p : OP Qy Ent α) (D) (hD : ¬ R D) : (#{ω ∈ I.con D | R (I.log ω p D)} : ℝ) ≤ ∑ ω ∈ I.con D, I.cost b ω p D := by
  induction p generalizing D with
  | ret => simp [log, cost, hD]
  | ask q k ih =>
    simp only [log, cost, sum_add_distrib, sum_const, nsmul_eq_mul]
    have h1 : (#{ω ∈ I.con D | R (I.log ω (k (I.ans ω q)) (insert (I.ans ω q) D))} : ℝ) ≤
        #{ω ∈ I.con D | R (insert (I.ans ω q) D)} +
        #{ω ∈ I.con D | ¬ R (insert (I.ans ω q) D) ∧ R (I.log ω (k (I.ans ω q)) (insert (I.ans ω q) D))} := by
      rw [← Nat.cast_add]
      refine Nat.cast_le.mpr ((card_le_card fun ω h => ?_).trans (card_union_le _ _))
      simp only [mem_filter, mem_union] at h ⊢; tauto
    refine h1.trans (add_le_add ((hb D q hD).trans (mul_comm _ _).le) ?_)
    have mp : ∀ ω ∈ I.con D, I.ans ω q ∈ (I.con D).image (I.ans · q) := fun ω m => mem_image_of_mem _ m
    rw [← sum_fiberwise_of_maps_to mp, card_eq_sum_card_fiberwise (f := (I.ans · q)) (t := (I.con D).image (I.ans · q))
      (fun ω m => mp ω (mem_filter.mp m).1), Nat.cast_sum]
    refine sum_le_sum fun e he => ?_
    obtain ⟨ω', -, rfl⟩ := mem_image.mp he
    rw [sum_congr rfl (g := fun ω => I.cost b ω (k (I.ans ω' q)) (insert (I.ans ω' q) D)) fun ω m => by rw [(mem_filter.mp m).2], fiber]
    by_cases r : R (insert (I.ans ω' q) D)
    · rw [filter_false_of_mem fun ω m e => (mem_filter.mp m).2.1 (e ▸ r), card_empty, Nat.cast_zero]
      exact sum_nonneg fun ω _ => I.cost_nonneg h0 _ _ _
    · refine le_trans (Nat.cast_le.mpr (card_le_card fun ω m => ?_)) (ih _ _ r)
      rw [← fiber]
      simp only [mem_filter] at m ⊢
      exact ⟨⟨m.1.1, m.2⟩, m.2 ▸ m.1.2.2⟩

/-- probability of an event of the primitive -/
noncomputable def Pr (E : I.Ω → Prop) : ℝ := (#{ω | E ω} : ℝ) / Fintype.card I.Ω
theorem Pr_mono {E F : I.Ω → Prop} (h : ∀ ω, E ω → F ω) : I.Pr E ≤ I.Pr F :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun ω m => by
    simp only [mem_filter, mem_univ, true_and] at m ⊢; exact h ω m)) (by positivity)
theorem Pr_or (E F : I.Ω → Prop) : I.Pr (fun ω => E ω ∨ F ω) ≤ I.Pr E + I.Pr F := by
  rw [Pr, Pr, Pr, ← add_div, ← Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ((card_le_card fun ω m => ?_).trans (card_union_le _ _))) (by positivity)
  simpa using m
theorem lazy_max (R : Finset Ent → Prop) (hR : ¬ R ∅) (b : Finset Ent → Qy → ℝ) (h0 : ∀ D q, 0 ≤ b D q)
    (hb : ∀ D q, ¬ R D → (#{ω ∈ I.con D | R (insert (I.ans ω q) D)} : ℝ) ≤ b D q * #(I.con D))
    (p : OP Qy Ent α) {M : ℝ} (M0 : 0 ≤ M) (hM : ∀ ω, I.cost b ω p ∅ ≤ M) : I.Pr (fun ω => R (I.log ω p ∅)) ≤ M := by
  have h := I.lazy R b h0 hb p ∅ hR
  rw [show I.con ∅ = univ by simp [con]] at h
  refine div_le_of_le_mul₀ (by positivity) M0 (le_trans (by convert h) ?_)
  simpa [mul_comm] using sum_le_card_nsmul univ _ M fun ω _ => hM ω
/-- a cost that is affine in the size of the log -/
theorem cost_affine {b : Finset Ent → Qy → ℝ} {u v : ℝ} (hv : 0 ≤ v) {M : ℕ} (hb : ∀ D q, #D < M → b D q ≤ u + v * #D) (ω) (p : OP Qy Ent α) (D)
    (hM : #D + (p.calls (I.ans ω)).length ≤ M) :
    I.cost b ω p D ≤ (p.calls (I.ans ω)).length * (u + v * #D) + v * ((p.calls (I.ans ω)).length * ((p.calls (I.ans ω)).length - 1) / 2) := by
  induction p generalizing D with
  | ret => simp [cost, OP.calls]
  | ask q k ih =>
    simp only [OP.calls, List.length_cons] at hM
    have h1 := ih (I.ans ω q) (insert (I.ans ω q) D) (by have := card_insert_le (I.ans ω q) D; omega)
    have h2 : (#(insert (I.ans ω q) D) : ℝ) ≤ #D + 1 := by exact_mod_cast card_insert_le _ _
    have h3 := hb D q (by omega)
    simp only [cost, OP.calls, List.length_cons, Nat.cast_add, Nat.cast_one]
    generalize ((k (I.ans ω q)).calls (I.ans ω)).length = n at *
    have : (n : ℝ) * (v * #(insert (I.ans ω q) D)) ≤ n * (v * (#D + 1)) := by gcongr
    nlinarith
/-- probability given the set-up log D0 -/
noncomputable def PrC (D0 : Finset Ent) (E : I.Ω → Prop) : ℝ := (#{ω ∈ I.con D0 | E ω} : ℝ) / #(I.con D0)
theorem PrC_mono {D0} {E F : I.Ω → Prop} (h : ∀ ω ∈ I.con D0, E ω → F ω) : I.PrC D0 E ≤ I.PrC D0 F :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun ω m => by
    simp only [mem_filter] at m ⊢; exact ⟨m.1, h ω m.1 m.2⟩)) (by positivity)
theorem PrC_or (D0) (E F : I.Ω → Prop) : I.PrC D0 (fun ω => E ω ∨ F ω) ≤ I.PrC D0 E + I.PrC D0 F := by
  rw [PrC, PrC, PrC, ← add_div, ← Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ((card_le_card fun ω m => ?_).trans (card_union_le _ _))) (by positivity)
  simp only [mem_filter, mem_union] at m ⊢; tauto
theorem PrC_empty (E) : I.PrC ∅ E = I.Pr E := by simp [PrC, Pr, con]
/-- one more answer moves a log of fewer than M entries into R with probability at most u + v |D| -/
def Step (R : Finset Ent → Prop) (M : ℕ) (u v : ℝ) : Prop :=
  ∀ D q, #D < M → ¬ R D → (#{ω ∈ I.con D | R (insert (I.ans ω q) D)} : ℝ) ≤ (u + v * #D) * #(I.con D)
theorem bound {R : Finset Ent → Prop} {M Q : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (s : I.Step R M u v) {D0} (h0 : ¬ R D0) (hM : #D0 + Q ≤ M)
    (A : OP Qy Ent α) (hQ : ∀ ω, (A.calls (I.ans ω)).length ≤ Q) :
    I.PrC D0 (fun ω => R (I.log ω A D0)) ≤ Q * (u + v * #D0) + v * (Q ^ 2 / 2) := by
  have h := I.lazy R (fun D _ => if #D < M then u + v * #D else 1) (fun D _ => by split <;> positivity) (fun D q n => by
    split
    · exact s D q ‹_› n
    · rw [one_mul]; exact Nat.cast_le.mpr (card_filter_le _ _)) A D0 h0
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (h.trans ?_)
  rw [mul_comm, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun ω _ => (I.cost_affine hv (M := M) (fun D q l => (if_pos l).le) ω A D0 (by have := hQ ω; omega)).trans ?_
  have q : ((A.calls (I.ans ω)).length : ℝ) ≤ Q := by exact_mod_cast hQ ω
  have n0 : (0 : ℝ) ≤ (A.calls (I.ans ω)).length := by positivity
  gcongr
  nlinarith
end Ideal

/-- the random function -/
@[reducible] noncomputable def rf (In Out : Type) [Fintype In] [Fintype Out] : Ideal In (In × Out) where
  Ω := In → Out
  fin := inferInstance
  ans ω x := (x, ω x)
  Gr ω e := ω e.1 = e.2
  gr_ans _ _ := rfl
  ans_gr _ _ _ h := congrArg _ h
theorem rf_fresh {In Out : Type} [Fintype In] [Fintype Out] (D : Finset (In × Out)) (x) (hx : ∀ e ∈ D, e.1 ≠ x) (S : Finset Out) :
    #{ω ∈ (rf In Out).con D | ω x ∈ S} * Fintype.card Out ≤ #S * #((rf In Out).con D) := by
  rw [← card_univ, ← card_product, ← card_product]
  refine card_le_card_of_injOn (fun p => (p.1 x, Function.update p.1 x p.2)) ?_ ?_
  · rintro ⟨ω, y⟩ h
    simp only [Ideal.mem_con, coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true] at h ⊢
    exact ⟨h.2, (Ideal.mem_con _).mpr fun e m => (Function.update_of_ne (hx e m) _ _).trans ((Ideal.mem_con _).mp h.1 e m)⟩
  · rintro ⟨ω, y⟩ - ⟨ω', y'⟩ - e
    simp only [Prod.mk.injEq] at e ⊢
    refine ⟨funext fun z => ?_, by simpa using congrFun e.2 x⟩
    by_cases hz : z = x
    · exact hz ▸ e.1
    · simpa [Function.update_of_ne hz] using congrFun e.2 z
/-- the step hypothesis of lazy, for a random function -/
theorem rf_step {In Out : Type} [Fintype In] [Fintype Out] [Nonempty Out] {R : Finset (In × Out) → Prop} {D x} {β : ℝ} (hβ : 0 ≤ β) (hD : ¬ R D)
    (h : (∀ e ∈ D, e.1 ≠ x) → (#{y | R (insert (x, y) D)} : ℝ) ≤ β * Fintype.card Out) :
    (#{ω ∈ (rf In Out).con D | R (insert ((rf In Out).ans ω x) D)} : ℝ) ≤ β * #((rf In Out).con D) := by
  by_cases f : ∀ e ∈ D, e.1 ≠ x
  · have hO : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos
    have := (Nat.cast_le (α := ℝ)).mpr (rf_fresh D x f {y | R (insert (x, y) D)})
    push_cast at this
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (this.trans ?_)) hO
    · congr 3; ext ω; simp only [mem_filter, mem_univ, true_and]
    · have h2 := mul_le_mul_of_nonneg_right (h f) (Nat.cast_nonneg (α := ℝ) #((rf In Out).con D))
      linarith
  · push Not at f
    obtain ⟨e, m, rfl⟩ := f
    rw [filter_false_of_mem, card_empty, Nat.cast_zero]; · positivity
    intro ω c
    have : (rf In Out).ans ω e.1 = e := Prod.ext rfl ((Ideal.mem_con _).mp c e m)
    rwa [this, insert_eq_of_mem m]
end TowerProofs
