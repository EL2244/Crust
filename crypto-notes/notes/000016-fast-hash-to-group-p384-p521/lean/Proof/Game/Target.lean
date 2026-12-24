import Proof.Game.Lower
import Proof.Game.Cost

/-! # Two instances of the composition theorem -/
namespace HashToGroup.Game
open Proof
open Function Finset
open scoped Classical
set_option linter.unusedSectionVars false

variable {C M X Y : Type} {R : C → Type}

/-- A call of the composed adversary asks at most c questions for each question of the adversary. -/
theorem compose_asks {A : Adversary R M X} {S : Simulator M X Y} {a c : ℕ} (hS : ∀ m s, (S.step m s).Asks c)
    {i : C} {s : A.State × S.State} (h : (A.step i s.1).Asks a) : ((A.compose S).step i s).Asks (c * a) := by
  refine (asks_iff_cost _ _).2 (((((asks_iff_cost _ _).1 h).scale c).via (fun m s => ?_) _).bind (m := 0)
    fun _ => trivial)
  rw [Nat.mul_one]; exact (asks_iff_cost _ _).1 (hS m s)

variable [DecidableEq M] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

/-! ## A given set -/

theorem hit_le {σ : Type} (B : Finset Y) (P : Prog M (fun _ => Y) (M × σ)) (n : ℕ) (T : M → Option Y)
    (hT : ∀ m y, T m = some y → y ∉ B) (h : P.Asks n) :
    pr ((P.run randomOracle T).bind fun r => (randomOracle r.1.1 r.2).bind fun u => PMF.pure (decide (u.1 ∈ B)))
      ≤ (n + 1) * (#B / Fintype.card Y) := by
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hβ : (0 : ℝ) ≤ #B / Fintype.card Y := by positivity
  induction P generalizing n T with
  | ret a =>
    simp only [Prog.run, PMF.pure_bind]
    cases e : T a.1 with
    | some y => simp only [ro_some e, PMF.pure_bind, pr_pure, hT _ _ e]; simpa using by positivity
    | none =>
      simp only [ro_none e, PMF.bind_bind, PMF.pure_bind, pr_bind_uniform, pr_pure]
      have : (∑ y : Y, if decide (y ∈ B) = true then (1 : ℝ) else 0) = #B := by simp [sum_boole]
      rw [this]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  | rand p k ih =>
    simp only [Prog.run, PMF.bind_bind]
    exact pr_bind_le_const _ _ (by positivity) fun ω => ih ω n T hT (by cases n <;> exact h ω)
  | ask m k ih =>
    cases n with
    | zero => exact h.elim
    | succ n =>
    simp only [Prog.run, PMF.bind_bind]
    cases e : T m with
    | some y =>
      simp only [ro_some e, PMF.pure_bind]
      refine (ih y n T hT (h y)).trans ?_
      push_cast; nlinarith
    | none =>
      simp only [ro_none e, PMF.bind_bind, PMF.pure_bind, pr_bind_uniform]
      rw [div_le_iff₀ hY]
      calc _ ≤ ∑ y : Y, ((if y ∈ B then 1 else 0) + (n + 1) * (#B / Fintype.card Y) : ℝ) :=
            sum_le_sum fun y _ => by
              split_ifs with hy
              · exact (pr_le_one _).trans (le_add_of_nonneg_right (by positivity))
              · rw [zero_add]
                refine ih y n _ (fun m' y' e' => ?_) (h y)
                by_cases hm : m' = m
                · subst hm; rw [update_self] at e'; cases e'; exact hy
                · rw [update_of_ne hm] at e'; exact hT _ _ e'
        _ = _ := by
            rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
            simp only [sum_boole, filter_mem_eq_inter, univ_inter]
            push_cast; field_simp; ring

/-- Against a random oracle, q questions hit B with probability at most (q + 1) |B| / |Y|. -/
theorem target_ideal (B : Finset Y) (A : Adversary (fun _ : Unit => M) M Y) {q : ℕ}
    (h : (A.step () A.init).Asks q) : win id (targetGame B) A ≤ (q + 1) * (#B / Fintype.card Y) := by
  refine le_of_eq_of_le ?_ (hit_le B _ q (fun _ => none) (fun _ _ e => by cases e) h)
  simp only [win, Prog.accept, pr, targetGame, Prog.run, gameWorld, PMF.bind_map, PMF.map_bind, PMF.pure_map,
    comp_def, id]

/-- By composition, q questions to h find a message whose image lies in B with probability at most
(q + 1) (|B| / |Y| + ε). -/
theorem target_le {f : X → Y} {S : Simulator M X Y} {ε : ℝ} (h : Indifferentiable f S ε)
    (hS : ∀ m s, (S.step m s).Asks 1) (B : Finset Y) (A : Adversary (fun _ : Unit => M) M X) {q : ℕ}
    (hA : (A.step () A.init).Asks q) : win f (targetGame B) A ≤ (q + 1) * (#B / Fintype.card Y + ε) := by
  have c : (against (targetGame B) A : Distinguisher M X Y).Cost (fun _ => 1) (q + 1) := by
    refine Prog.Cost.bind (m := 0) (Prog.Cost.bind
      (((asks_iff_cost _ _).1 hA).rename (e := Sum.inl) _ fun _ => rfl) fun _ => ?_) fun _ => trivial
    exact ⟨le_rfl, fun _ => trivial⟩
  have a := composition h id (targetGame B) A ((asks_iff_cost _ _).2 c)
  have b := target_ideal B (A.compose S) (compose_asks hS (s := (A.init, S.init)) hA)
  have := (abs_le.1 a).2
  simp only [id_comp, Nat.one_mul] at this b
  push_cast at this; linarith

/-! ## Logarithms -/

/-- Against a random oracle, naming the logarithm of an answer is finding the logarithm of any given point. -/
theorem log_ideal [AddCommGroup Y] {G : Y} {n : ℕ} [NeZero n] (hn : Fintype.card Y = n) (hG : addOrderOf G = n) (Q : Y)
    (B : Adversary (fun _ : Unit => M × ℤ) M Y) :
    win id (logGame G) B = ((logSolver n G Q B).bind fun k => .ret (decide (Q = k • G))).accept
      randomOracle fun _ => none := by
  have bij : Bijective fun r : Fin n => Q + r.1 • G := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b e => Fin.ext ?_, by simp [hn]⟩
    exact nsmul_injOn_Iio_addOrderOf (a.2.trans_eq hG.symm) (b.2.trans_eq hG.symm) (add_left_cancel e)
  let P : Prog M (fun _ => Y) Bool :=
    (B.step () B.init).bind fun a => .ask a.1.1 fun y => .ret (decide (y = a.1.2 • G))
  have a : P.out randomOracle (fun _ => none) = P.out (seen (Equiv.ofBijective _ bij)) fun _ => none := by
    refine out_state _ _ (fun (T : M → Option (Fin n)) m => (T m).map (Equiv.ofBijective _ bij)) (fun m T => ?_) P fun _ => none
    cases e : T m with
    | some x => rw [ro_some (x := Equiv.ofBijective _ bij x) (by simp [e])]; simp [seen, ro_some e, PMF.pure_map]
    | none =>
      rw [ro_none (by simp [e]), uniform_equiv (Equiv.ofBijective _ bij)]
      simp only [seen, ro_none e, PMF.map_bind, PMF.pure_map, map_update]
  have b := out_rename randomOracle id (fun _ (r : Fin n) => Q + r.1 • G) P fun _ : M => none
  refine Eq.trans ?_ ((congrArg pr (a.trans b.symm)).trans ?_)
  · simp only [win, Prog.accept, pr, Prog.out, P, logGame, run_bind, Prog.run, gameWorld, PMF.bind_map, PMF.map_bind,
      PMF.pure_map, comp_def, id]
  · simp only [P, logSolver, rename_bind, bind_assoc, Prog.rename, Prog.bind, sub_smul, natCast_zsmul, eq_sub_iff_add_eq]
    rfl

/-- By composition, whoever names the logarithm of a hash finds the logarithm of any given point. -/
theorem log_le [AddCommGroup Y] {f : X → Y} {S : Simulator M X Y} {ε : ℝ} (h : Indifferentiable f S ε) {G : Y}
    {n : ℕ} [NeZero n] (hn : Fintype.card Y = n) (hG : addOrderOf G = n) (Q : Y) (A : Adversary (fun _ : Unit => M × ℤ) M X) {q : ℕ}
    (hA : (A.step () A.init).Asks q) :
    win f (logGame G) A ≤ ((logSolver n G Q (A.compose S)).bind fun k =>
      .ret (decide (Q = k • G))).accept randomOracle (fun _ => none) + (q + 1) * ε := by
  have c : (against (logGame G) A : Distinguisher M X Y).Cost (fun _ => 1) (q + 1) := by
    refine Prog.Cost.bind (m := 0) (Prog.Cost.bind
      (((asks_iff_cost _ _).1 hA).rename (e := Sum.inl) _ fun _ => rfl) fun _ => ?_) fun _ => trivial
    exact ⟨le_rfl, fun _ => trivial⟩
  have a := (abs_le.1 (composition h id (logGame G) A ((asks_iff_cost _ _).2 c))).2
  rw [← log_ideal hn hG]
  simp only [id_comp] at a
  push_cast at a; linarith

theorem logSolver_asks [AddCommGroup Y] (n : ℕ) (G Q : Y) {B : Adversary (fun _ : Unit => M × ℤ) M Y} {q : ℕ}
    (h : (B.step () B.init).Asks q) : (logSolver n G Q B).Asks (q + 1) :=
  (asks_iff_cost _ _).2 <| (((asks_iff_cost _ _).1 h).rename (e := id) _ fun _ => rfl).bind fun _ =>
    show Prog.Cost _ (.ask _ _) 1 from ⟨le_rfl, fun _ => trivial⟩

end HashToGroup.Game
