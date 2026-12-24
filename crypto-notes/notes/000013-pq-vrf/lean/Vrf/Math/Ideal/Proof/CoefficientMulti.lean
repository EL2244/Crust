import Vrf.Math.Ideal.Proof.CoefficientRun
import Vrf.Math.Ideal.Proof.CoefficientCount
/-! # Many hits and multicollisions among adaptive calls to a uniform table

The table `H : A → B` may stand among other oracles: the answer to a call `z` reads the table at most at the point `pt z`. -/
noncomputable section
namespace Vrf.Ideal
open Common Classical Function Finset
open scoped ENNReal
variable {Z α A B : Type} {R : Z → Type} [Fintype A] [Fintype B] [Nonempty B]

/-- The points of the table that the calls of a transcript touch. -/
def touched (pt : Z → Option A) (τ : Transcript R) : Finset A := univ.filter fun a => ∃ e ∈ τ, pt e.1 = some a
/-- The answer to `z` reads the table at most at `pt z`, and not inside `S`. -/
def Reads (pt : Z → Option A) (S : Finset A) (g : (A → B) → (z : Z) → R z) : Prop :=
  ∀ z H H', (∀ a, pt z = some a → a ∉ S → H a = H' a) → g H z = g H' z

variable [DecidableEq A]
theorem hits_from {pt : Z → Option A} {o : Z → Bool} (ho : ∀ z a, pt z = some a → o z) (W : A → B → Prop) {ρ : ℝ≥0∞}
    (hW : ∀ a, mean (unif B) (fun v => ind (W a v)) ≤ ρ) (p : Prog Z R α) :
    ∀ (m t : ℕ) (S : Finset A) (g : (A → B) → (z : Z) → R z) (L : Transcript R), p.Calls o m → Reads pt S g →
      touched pt L ⊆ S → mean (unif (A → B)) (fun H => mean (run (g H) p L) fun r =>
        ind (t ≤ ((touched pt r.2 \ S).filter fun a => W a (H a)).card)) ≤ m.choose t * ρ ^ t := by
  induction p with
  | ret a =>
    intro m t S g L _ _ hL
    simp only [run_ret, mean_pure, sdiff_eq_empty_iff_subset.2 hL]
    cases t <;> simp
  | draw q k ih =>
    intro m t S g L hp hg hL
    simp only [run_draw, mean_bind]
    rw [mean_comm]; exact mean_le _ fun b _ => ih b m t S g L (hp b) hg hL
  | ask z k ih =>
    intro m t S g L hp hg hL
    obtain ⟨H₀⟩ : Nonempty (A → B) := inferInstance
    simp only [run_ask]
    by_cases hz : ∃ x, pt z = some x ∧ x ∉ S
    · obtain ⟨x, hx, hS⟩ := hz
      obtain _ | t := t
      · simp
      have h1 := hp.1; have h2 := hp.2
      rw [ho z x hx] at h1 h2
      obtain _ | m := m
      · simp at h1
      have e : ∀ H v, g (update H x v) z = g (update H₀ x v) z := fun H v => hg z _ _ fun a ha _ => by
        rw [hx] at ha; cases ha; simp
      have step : ∀ v t, _ := fun v t => ih (g (update H₀ x v) z) m t (insert x S) (fun H => g (update H x v))
        (⟨z, g (update H₀ x v) z⟩ :: L) (h2 _)
        (fun z H H' h => hg z _ _ fun a ha n => by
          by_cases c : a = x
          · subst c; simp
          · rw [update_of_ne c, update_of_ne c]; exact h a ha (by simp [c, n]))
        (fun a ha => by
          simp only [touched, mem_filter, mem_univ, true_and, List.mem_cons, exists_eq_or_imp] at ha
          rcases ha with ha | ha
          · rw [hx] at ha; cases ha; exact mem_insert_self _ _
          · exact mem_insert_of_mem (hL (by simpa only [touched, mem_filter, mem_univ, true_and] using ha)))
      have sub : ∀ (T : Finset A) (H : A → B) v, (T \ S).filter (fun a => W a (update H x v a)) ⊆
          (if W x v then {x} else ∅) ∪ (T \ insert x S).filter fun a => W a (H a) := fun T H v a ha => by
        rw [mem_filter, mem_sdiff] at ha
        by_cases c : a = x
        · subst c; rw [update_self] at ha; simp [ha.2]
        · rw [update_of_ne c] at ha; simp [ha, c]
      rw [mean_table_update x]
      simp only [e]
      calc _ ≤ mean (unif B) fun v => ind (W x v) * (m.choose t * ρ ^ t) + m.choose (t + 1) * ρ ^ (t + 1) := by
            refine mean_mono _ fun v _ => ?_
            by_cases c : W x v
            · rw [ind_pos c, one_mul]
              refine le_trans (le_trans ?_ (step v t)) le_self_add
              refine mean_mono _ fun H _ => mean_ind_mono _ fun r _ h => ?_
              have := (card_le_card (sub (touched pt r.2) H v)).trans (card_union_le _ _)
              rw [if_pos c, card_singleton] at this; omega
            · refine le_trans (le_trans ?_ (step v (t + 1))) le_add_self
              refine mean_mono _ fun H _ => mean_ind_mono _ fun r _ h => ?_
              have := card_le_card (sub (touched pt r.2) H v)
              rw [if_neg c, empty_union] at this; omega
        _ ≤ ρ * (m.choose t * ρ ^ t) + m.choose (t + 1) * ρ ^ (t + 1) := by
            rw [mean_add_const, mean_mul_const]; gcongr; exact hW x
        _ = _ := by rw [Nat.choose_succ_succ]; push_cast; ring
    · push Not at hz
      have e : ∀ H, g H z = g H₀ z := fun H => hg z _ _ fun a ha n => absurd (hz a ha) n
      simp only [e]
      refine (ih _ _ t S g _ (hp.2 _) hg fun a ha => ?_).trans ?_
      · simp only [touched, mem_filter, mem_univ, true_and, List.mem_cons, exists_eq_or_imp] at ha
        exact ha.elim (hz a) fun ha => hL (by simpa only [touched, mem_filter, mem_univ, true_and] using ha)
      · gcongr; exact Nat.sub_le _ _

variable {pt : Z → Option A} {o : Z → Bool} {g : (A → B) → (z : Z) → R z} {p : Prog Z R α} {q : ℕ}
/-- **Many hits.** If each value is rare with chance at most `ρ`, then `q` calls touch `t` rare values with chance at most
`(q choose t) ρ^t`. -/
theorem hits (ho : ∀ z a, pt z = some a → o z) (hg : Reads pt ∅ g) (hp : p.Calls o q) (W : A → B → Prop) {ρ : ℝ≥0∞}
    (hW : ∀ a, mean (unif B) (fun v => ind (W a v)) ≤ ρ) (t : ℕ) :
    mean (unif (A → B)) (fun H => mean (fixed (g H) (transcript p)) fun r =>
      ind (t ≤ ((touched pt r.2).filter fun a => W a (H a)).card)) ≤ q.choose t * ρ ^ t := by
  simpa only [sdiff_empty, run_nil] using hits_from ho W hW p q t ∅ g [] hp hg (by simp [touched])

/-- **Multicollisions.** `t + 1` touched points whose values, each moved by its own shift, agree under the homomorphism `φ`:
the chance is at most `(q choose (t + 1)) / |image of φ|^t`. -/
theorem multicollision {B C : Type} [Fintype B] [AddCommGroup B] [AddCommGroup C] [DecidableEq C] {g : (A → B) → (z : Z) → R z}
    (ho : ∀ z a, pt z = some a → o z) (hg : Reads pt ∅ g) (hp : p.Calls o q) (φ : B →+ C) (s : A → B) (t : ℕ) :
    mean (unif (A → B)) (fun H => mean (fixed (g H) (transcript p)) fun r =>
      ind (∃ c, t + 1 ≤ ((touched pt r.2).filter fun a => φ (H a + s a) = c).card)) ≤
      q.choose (t + 1) * (Nat.card φ.range : ℝ≥0∞)⁻¹ ^ t := by
  have c0 : (Nat.card φ.range : ℝ≥0∞) ≠ 0 := by
    have : Finite φ.range := Set.finite_range φ
    exact_mod_cast Nat.card_pos.ne'
  have cd : (univ.image φ).card = Nat.card φ.range := by
    rw [← Set.ncard_coe_finset, coe_image, coe_univ, Set.image_univ, ← Nat.card_coe_set_eq]; rfl
  calc _ ≤ mean (unif (A → B)) fun H => ∑ c ∈ univ.image φ, mean (fixed (g H) (transcript p)) fun r =>
          ind (t + 1 ≤ ((touched pt r.2).filter fun a => φ (H a + s a) = c).card) := by
        refine mean_mono _ fun H _ => le_trans (mean_ind_mono _ fun r _ ⟨c, h⟩ => ⟨c, ?_, h⟩) (mean_ind_exists_le _ _ _)
        obtain ⟨a, ha⟩ := card_pos.1 (Nat.succ_pos t |>.trans_le h)
        exact (mem_filter.1 ha).2 ▸ mem_image_of_mem _ (mem_univ _)
    _ ≤ ∑ _c ∈ univ.image φ, q.choose (t + 1) * (Nat.card φ.range : ℝ≥0∞)⁻¹ ^ (t + 1) := by
        rw [mean_sum]; refine sum_le_sum fun c _ => ?_
        convert hits ho hg hp (fun a v => φ (v + s a) = c) (fun a => by
          simpa only [map_add, ← eq_sub_iff_add_eq] using hom_hits φ (c - φ (s a))) (t + 1)
    _ = _ := by
        rw [sum_const, nsmul_eq_mul, cd, pow_succ', mul_left_comm, ← mul_assoc (Nat.card φ.range : ℝ≥0∞),
          ENNReal.mul_inv_cancel c0 (by simp), one_mul]

/-- `(q choose t) ≤ q^t / t!`. -/
theorem choose_le (q t : ℕ) : (q.choose t : ℝ≥0∞) ≤ q ^ t / t.factorial := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast t.factorial_ne_zero)) (Or.inl (by simp))]
  have := Nat.descFactorial_le_pow q t
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at this
  exact_mod_cast this

end Vrf.Ideal
