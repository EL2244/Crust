import TowerProofs.LazySampling
import Support.SeededPinGenerators

/-! The switch: an event on the ordered view of a slice that is rare for a random function is rare for any ideal primitive
whose fresh slice answers are almost uniform and whose other queries rarely land in the slice. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset Classical
namespace CommitFirst.OracleSwitch
open TowerProofs SampledLists
open UniformProbability (Pr)
variable {X Y Qy Ent α : Type} [Fintype X] [Fintype Y] [Nonempty Y] (E : List (X × Y) → Prop)
def Dep : OP X Y α → ℕ → Prop
  | .ret _, _ => True
  | .ask _ k, n => 0 < n ∧ ∀ c, Dep (k c) (n - 1)
theorem Dep.succ : ∀ {p : OP X Y α} {n}, Dep p n → Dep p (n + 1)
  | .ret _, _, _ => trivial
  | .ask _ _, _ + 1, h => ⟨Nat.succ_pos _, fun c => (h.2 c).succ⟩
noncomputable def lk (h : List (X × Y)) (x : X) : Option Y := (h.find? (·.1 = x)).map (·.2)
theorem lk_app (h : List (X × Y)) (t z) : lk (h ++ [t]) z = (lk h z).or (if t.1 = z then some t.2 else none) := by
  unfold lk; rw [List.find?_append]; cases h.find? (·.1 = z) <;> by_cases e : t.1 = z <;> simp [e]
/-- the best chance with n more calls of a random function that agrees with h -/
noncomputable def val : ℕ → List (X × Y) → ℚ
  | 0, h => if E h then 1 else 0
  | n + 1, h => univ.fold max (val n h) fun x => Ex fun y => val n (h ++ [(x, (lk h x).getD y)])
theorem val_le (n h) : val E n h ≤ val E (n + 1) h := (le_fold_max _).2 (.inl le_rfl)
theorem ex_le (n h x) : Ex (fun y => val E n (h ++ [(x, (lk h x).getD y)])) ≤ val E (n + 1) h :=
  (le_fold_max _).2 (.inr ⟨x, mem_univ _, le_rfl⟩)
theorem val_0 (h) : ∀ n, val E 0 h ≤ val E n h
  | 0 => le_rfl
  | n + 1 => (val_0 h n).trans (val_le E n h)
theorem val_pos (n h) : 0 ≤ val E n h := le_trans (by unfold val; split <;> norm_num) (val_0 E h n)
theorem upd (z : X) (p : (X → Y) → Prop) : Pr p = Ex fun o => Pr fun G => p (Function.update G z o) := by
  have i : Function.Involutive fun u : Y × (X → Y) => (u.2 z, Function.update u.2 z u.1) := fun u => by simp
  have := Pr_bij i.bijective fun u => p u.2
  rw [Pr_eq_Ex (fun u : Y × _ => p u.2), Pr_eq_Ex, Ex_prod, Ex_prod] at this
  simp only [← Pr_eq_Ex] at this; rw [this]; simp [Ex]
theorem best : ∀ n h, ∃ B : OP X Y Unit, Dep B n ∧
    val E n h ≤ Pr fun G : X → Y => E (h ++ B.calls fun z => (lk h z).getD (G z))
  | 0, h => ⟨.ret (), trivial, by by_cases e : E h <;> simp [val, OP.calls, e, Pr]⟩
  | n + 1, h => by
    rcases (le_fold_max _).1 (le_refl (val E (n + 1) h)) with e | ⟨x, -, e⟩
    · obtain ⟨B, a, b⟩ := best n h
      exact ⟨B, a.succ, e.trans b⟩
    choose B a b using fun y => best n (h ++ [(x, y)])
    refine ⟨.ask x B, ⟨Nat.succ_pos _, a⟩, e.trans ?_⟩
    rw [upd x]
    refine Ex_mono fun y => (b _).trans (le_of_eq (congrArg _ (funext fun G => ?_)))
    simp only [OP.calls, Function.update_self, List.append_assoc, List.singleton_append]
    congr 4
    funext z
    rw [lk_app]
    by_cases c : x = z
    · subst c; cases lk h x <;> simp
    · cases lk h z <;> simp [c, Ne.symm c]

variable (I : Ideal Qy Ent) (tv : Ent → Option (X × Y))
/-- the slice entries that the program is shown, in order -/
def view (ω : I.Ω) (p : OP Qy Ent α) : List (X × Y) := (p.calls (I.ans ω)).filterMap fun c => tv c.2
def St (M : ℕ) (r ν : ℝ) : Prop := ∀ D q, #D < M →
  (∃ x, (∀ e ∈ D, ∀ y, tv e ≠ some (x, y)) ∧ ∃ f : Ent → Y, (∀ ω, tv (I.ans ω q) = some (x, f (I.ans ω q))) ∧
    ∀ y, (#{ω ∈ I.con D | f (I.ans ω q) = y} : ℝ) * Fintype.card Y ≤ r * #(I.con D)) ∨
  (#{ω ∈ I.con D | I.ans ω q ∉ D ∧ tv (I.ans ω q) ≠ none} : ℝ) ≤ ν * #(I.con D)
def Inv (D : Finset Ent) (h : List (X × Y)) : Prop := ∀ x y, lk h x = some y ↔ ∃ e ∈ D, tv e = some (x, y)
theorem fib (D q) (P : Ent → I.Ω → Prop) (c : Ent → ℝ) (h : ∀ ω' ∈ I.con D,
    (#{ω ∈ I.con (insert (I.ans ω' q) D) | P (I.ans ω' q) ω} : ℝ) ≤ c (I.ans ω' q) * #(I.con (insert (I.ans ω' q) D))) :
    (#{ω ∈ I.con D | P (I.ans ω q) ω} : ℝ) ≤ ∑ ω ∈ I.con D, c (I.ans ω q) := by
  have mp : ∀ ω ∈ I.con D, I.ans ω q ∈ (I.con D).image (I.ans · q) := fun ω m => mem_image_of_mem _ m
  rw [← sum_fiberwise_of_maps_to mp, card_eq_sum_card_fiberwise (f := (I.ans · q)) (t := (I.con D).image (I.ans · q))
    (fun ω m => mp ω (mem_filter.mp m).1), Nat.cast_sum]
  refine sum_le_sum fun e he => ?_
  obtain ⟨ω', m', rfl⟩ := mem_image.mp he
  rw [sum_congr rfl (g := fun _ => c (I.ans ω' q)) fun ω m => by rw [(mem_filter.mp m).2], I.fiber, sum_const,
    nsmul_eq_mul, mul_comm]
  refine le_trans (Nat.cast_le.mpr (card_le_card fun ω m => ?_)) (h ω' m')
  rw [← I.fiber]
  simp only [mem_filter] at m ⊢
  exact ⟨⟨m.1.1, m.2⟩, m.2 ▸ m.1.2⟩
variable {I tv} {M : ℕ} {r ν : ℝ} (hr : 1 ≤ r) (hν : 0 ≤ ν) (S : St I tv M r ν)
include hr hν S
theorem run (p : OP Qy Ent α) : ∀ D h n, Inv tv D h → #D + n ≤ M → (∀ ω ∈ I.con D, (p.calls (I.ans ω)).length ≤ n) →
    (#{ω ∈ I.con D | E (h ++ view I tv ω p)} : ℝ) ≤ r ^ n * (val E n h + n * ν) * #(I.con D) := by
  have vp : ∀ n h, (0 : ℝ) ≤ val E n h := fun n h => by exact_mod_cast val_pos E n h
  induction p with
  | ret a =>
    intro D h n _ _ _
    have := vp n h
    have r1 := one_le_pow₀ (n := n) hr
    by_cases e : E h
    · have v : (1 : ℝ) ≤ val E n h := by exact_mod_cast (if_pos e).ge.trans (val_0 E h n)
      exact (Nat.cast_le.2 (card_filter_le _ _)).trans (le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le r1 (le_add_of_le_of_nonneg v (by positivity))))
    · rw [filter_false_of_mem fun ω _ => by simpa [view, OP.calls] using e, card_empty, Nat.cast_zero]; positivity
  | ask q k ih =>
    intro D h n iv hM hn
    cases n with
    | zero => rw [show I.con D = ∅ from eq_empty_of_forall_notMem fun ω m => by simpa [OP.calls] using hn ω m]; simp
    | succ n => ?_
    have r1 := one_le_pow₀ (n := n) hr
    have vw : ∀ ω, h ++ view I tv ω (.ask q k) = h ++ (tv (I.ans ω q)).toList ++ view I tv ω (k (I.ans ω q)) := fun ω => by
      simp only [view, OP.calls, List.filterMap_cons]; cases tv (I.ans ω q) <;> simp
    simp only [vw]
    have st := fun ω' (m : ω' ∈ I.con D) i => ih (I.ans ω' q) (insert (I.ans ω' q) D) (h ++ (tv (I.ans ω' q)).toList) n i
      (by have := card_insert_le (I.ans ω' q) D; omega) fun ω m => by
        rw [← I.fiber, mem_filter] at m
        have := hn ω m.1
        rw [OP.calls, m.2] at this
        exact Nat.le_of_succ_le_succ this
    have N0 : (0 : ℝ) ≤ #(I.con D) := by positivity
    have v1 := vp (n + 1) h
    rcases S D q (by omega) with ⟨x, fr, f, f1, f2⟩ | o
    · have l0 : lk h x = none := Option.eq_none_iff_forall_ne_some.2 fun y e => have ⟨e, a, b⟩ := (iv x y).1 e; fr e a y b
      refine (fib I D q (fun e ω => E (h ++ (tv e).toList ++ view I tv ω (k e))) (fun e => r ^ n * (val E n (h ++ [(x, f e)]) + n * ν))
        fun ω m => ?_).trans ?_
      · have := st ω m fun z y => by
          rw [f1, Option.toList_some, lk_app, exists_mem_insert, ← iv, f1]
          by_cases c : x = z
          · subst c; simp [l0]
          · simp [c]
        rwa [f1] at this ⊢
      have Y0 : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
      have e1 : ∑ ω ∈ I.con D, (val E n (h ++ [(x, f (I.ans ω q))]) : ℝ) ≤ r * #(I.con D) * val E (n + 1) h := by
        have := ex_le E n h x
        simp only [l0, Option.getD_none, Ex] at this
        have : (∑ y, (val E n (h ++ [(x, y)]) : ℝ)) / Fintype.card Y ≤ val E (n + 1) h := by exact_mod_cast this
        refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity))
        rw [← sum_fiberwise (I.con D) fun ω => f (I.ans ω q), ← mul_div_assoc, le_div_iff₀ Y0, sum_mul, mul_sum]
        refine sum_le_sum fun y _ => ?_
        rw [sum_congr rfl (g := fun _ => (val E n (h ++ [(x, y)]) : ℝ)) fun ω m => by rw [(mem_filter.mp m).2], sum_const,
          nsmul_eq_mul, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (f2 y) (vp _ _)
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, pow_succ, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      push_cast
      have : (0 : ℝ) ≤ n * ν * #(I.con D) := by positivity
      have : (0 : ℝ) ≤ ν * #(I.con D) := by positivity
      nlinarith
    · refine (fib I D q (fun e ω => E (h ++ (tv e).toList ++ view I tv ω (k e)))
        (fun e => (if e ∉ D ∧ tv e ≠ none then 1 else 0) + r ^ n * (val E (n + 1) h + n * ν)) fun ω m => ?_).trans ?_
      · split_ifs with b
        · exact (Nat.cast_le.2 (card_filter_le _ _)).trans (le_mul_of_one_le_left (by positivity)
            (le_add_of_nonneg_right (by positivity)))
        rw [zero_add]
        have k1 : Inv tv (insert (I.ans ω q) D) (h ++ (tv (I.ans ω q)).toList) ∧
            val E n (h ++ (tv (I.ans ω q)).toList) ≤ val E (n + 1) h := by
          cases t : tv (I.ans ω q) with
          | none => exact ⟨fun z y => by simp [iv z y, t], by simpa using val_le E n h⟩
          | some u =>
            have d : I.ans ω q ∈ D := by_contra fun d => b ⟨d, by simp [t]⟩
            have l := (iv u.1 u.2).2 ⟨_, d, t⟩
            refine ⟨fun z y => ?_, by simpa [l, Ex] using ex_le E n h u.1⟩
            rw [insert_eq_of_mem d, ← iv, Option.toList_some, lk_app]
            by_cases c : u.1 = z
            · subst c; simp [l]
            · simp [c]
        refine (st ω m k1.1).trans ?_
        have : (val E n (h ++ (tv (I.ans ω q)).toList) : ℝ) ≤ val E (n + 1) h := by exact_mod_cast k1.2
        gcongr
      rw [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul]
      have a : r ^ n ≤ r ^ (n + 1) := pow_le_pow_right₀ hr (by omega)
      have b : (0 : ℝ) ≤ (val E (n + 1) h + n * ν) * #(I.con D) := by positivity
      have c : (0 : ℝ) ≤ ν * #(I.con D) := by positivity
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right a b, mul_le_mul_of_nonneg_right (r1.trans a) c]
/-- **The switch.** -/
theorem switch {Q : ℕ} {β : ℚ} (hQ : Q ≤ M) (rf : ∀ B : OP X Y Unit, Dep B Q → Pr (fun G : X → Y => E (B.calls G)) ≤ β)
    (A : OP Qy Ent α) (a : ∀ ω, (A.calls (I.ans ω)).length ≤ Q) :
    I.PrC ∅ (fun ω => E (view I tv ω A)) ≤ r ^ Q * (β + Q * ν) := by
  obtain ⟨B, d, b⟩ := best E Q []
  have v : (val E Q [] : ℝ) ≤ β := by exact_mod_cast b.trans (rf B d)
  have p : (0 : ℝ) ≤ val E Q [] := by exact_mod_cast val_pos E Q []
  have := p.trans v
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ((run E hr hν S A ∅ [] Q (fun x y => by simp [lk]) (by simpa)
    fun ω _ => a ω).trans (by gcongr))
end CommitFirst.OracleSwitch
#print axioms CommitFirst.OracleSwitch.switch
