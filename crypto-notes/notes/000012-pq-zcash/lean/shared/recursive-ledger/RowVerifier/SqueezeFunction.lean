import TowerProofs.IopCompilation
/-! A random function whose every answer y also shows three further values, the squeezes under lo y. The function is plain; the program only sees more. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype
namespace TowerProofs.SqueezeOracle
structure Sq (In Out Dg : Type) where
  lo : Out → Dg
  cv : In → Dg
  sq : In → Dg → ℕ → In
  Is : In → Prop
  is : ∀ z d, ∀ j < 3, Is (sq z d j) ∧ cv (sq z d j) = d
  ne : ∀ z d, sq z d 0 ≠ sq z d 1 ∧ sq z d 0 ≠ sq z d 2 ∧ sq z d 1 ≠ sq z d 2
abbrev Ce (Out : Type) := Out × Out × Out × Out
variable {In Out Dg : Type} [Fintype In] [Fintype Out] [Nonempty Out]
theorem pt (P : Finset (In × Out)) (x y) (h : ∀ e ∈ P, e.1 ≠ x) : #((rf In Out).con (insert (x, y) P)) * Fintype.card Out ≤ #((rf In Out).con P) := by
  have := rf_fresh P x h {y}
  rw [card_singleton, one_mul] at this
  refine le_trans (le_of_eq ?_) this
  congr 2; ext ω; simp only [mem_filter, mem_singleton]; rw [Ideal.mem_con, Ideal.mem_con, forall_mem_insert, and_comm]
namespace Sq
variable (s : Sq In Out Dg)
def cell (ω : In → Out) (z : In) : Ce Out := let d := s.lo (ω z); (ω z, ω (s.sq z d 0), ω (s.sq z d 1), ω (s.sq z d 2))
@[reducible] noncomputable def ideal : Ideal In (In × Ce Out) where
  Ω := In → Out
  fin := inferInstance
  ans ω z := (z, s.cell ω z)
  Gr ω e := s.cell ω e.1 = e.2
  gr_ans _ _ := rfl
  ans_gr _ _ _ h := congrArg _ h
noncomputable def add (e : In × Ce Out) (P : Finset (In × Out)) := let d := s.lo e.2.1; insert (s.sq e.1 d 2, e.2.2.2.2) (insert (s.sq e.1 d 1, e.2.2.2.1) (insert (s.sq e.1 d 0, e.2.2.1) (insert (e.1, e.2.1) P)))
theorem mem_add {e P ω} : ω ∈ (rf In Out).con (s.add e P) ↔ s.cell ω e.1 = e.2 ∧ ω ∈ (rf In Out).con P := by
  obtain ⟨z, a, b, c, d⟩ := e
  rw [Ideal.mem_con, Ideal.mem_con]; simp only [add, forall_mem_insert, cell, Prod.mk.injEq]
  constructor
  · rintro ⟨h, k, l, rfl, m⟩; exact ⟨⟨rfl, l, k, h⟩, m⟩
  · rintro ⟨⟨rfl, l, k, h⟩, m⟩; exact ⟨h, k, l, rfl, m⟩
theorem step {R : Finset (In × Ce Out) → Prop} {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (lp : ∀ d, (#{y | s.lo y = d} : ℝ) ≤ p * Fintype.card Out)
    (h : ∀ D x, ¬ R D → (#{y | R (insert (x, y) D)} : ℝ) ≤ (u + v * #D) * Fintype.card (Ce Out)) (hs : ∀ D x c, ¬ R D → s.Is x → (∀ e ∈ D, e.1 ≠ x) → ¬ R (insert (x, c) D)) (M) :
    s.ideal.Step R M u (v + 2 * p) := fun D z _ n => by
  by_cases f : ∀ e ∈ D, e.1 ≠ z
  swap
  · push Not at f
    obtain ⟨e, m, rfl⟩ := f
    rw [filter_false_of_mem, card_empty, Nat.cast_zero]; · positivity
    intro ω c
    have : s.ideal.ans ω e.1 = e := Prod.ext rfl ((Ideal.mem_con _).mp c e m)
    rwa [this, insert_eq_of_mem m]
  by_cases i : s.Is z
  · rw [filter_false_of_mem, card_empty, Nat.cast_zero]; · positivity
    exact fun ω _ => hs D z _ n i f
  let P := D.biUnion (s.add · ∅)
  let F := D.image (s.cv ·.1) ∪ D.image (s.lo ·.2.1)
  have cP : s.ideal.con D = (rf In Out).con P := by
    ext ω; rw [Ideal.mem_con, Ideal.mem_con]; simp only [P, mem_biUnion]
    exact ⟨fun g e ⟨x, m, k⟩ => (Ideal.mem_con _).1 (s.mem_add.2 ⟨g x m, (Ideal.mem_con _).2 (by simp)⟩) e k, fun g x m => (s.mem_add.1 ((Ideal.mem_con _).2 fun e k => g e ⟨x, m, k⟩)).1⟩
  have pP : ∀ e ∈ P, e.1 ≠ z ∧ s.cv e.1 ∈ F := fun e m0 => by
    obtain ⟨x, m, k⟩ := mem_biUnion.1 m0; clear m0
    have q : ∀ j < 3, s.sq x.1 (s.lo x.2.1) j ≠ z ∧ s.cv (s.sq x.1 (s.lo x.2.1) j) ∈ F := fun j l => ⟨fun g => i (g ▸ (s.is _ _ j l).1), by rw [(s.is _ _ j l).2]; exact mem_union_right _ (mem_image_of_mem _ m)⟩
    simp only [add, mem_insert, notMem_empty, or_false] at k
    rcases k with rfl | rfl | rfl | rfl
    exacts [q 2 (by omega), q 1 (by omega), q 0 (by omega), ⟨f x m, mem_union_left _ (mem_image_of_mem _ m)⟩]
  have hO : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos
  have fb : ∀ c : Ce Out, s.lo c.1 ∉ F → #((rf In Out).con (s.add (z, c) P)) * Fintype.card (Ce Out) ≤ #((rf In Out).con P) := fun c g => by
    have q : ∀ j < 3, ∀ e ∈ insert (z, c.1) P, e.1 ≠ s.sq z (s.lo c.1) j := fun j l => forall_mem_insert _ _ _ |>.2 ⟨fun k => i ((show z = _ from k) ▸ (s.is _ _ j l).1), fun e m k => g (by rw [← (s.is z (s.lo c.1) j l).2, ← k]; exact (pP e m).2)⟩
    have t := s.ne z (s.lo c.1)
    simp only [Fintype.card_prod, ← mul_assoc]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (pt P z c.1 fun e m => (pP e m).1)
    refine le_trans (Nat.mul_le_mul_right _ ?_) (pt _ _ c.2.1 (q 0 (by omega)))
    refine le_trans (Nat.mul_le_mul_right _ ?_) (pt _ _ c.2.2.1 (forall_mem_insert _ _ _ |>.2 ⟨t.1, q 1 (by omega)⟩))
    exact pt _ _ c.2.2.2 (forall_mem_insert _ _ _ |>.2 ⟨t.2.2, forall_mem_insert _ _ _ |>.2 ⟨t.2.1, q 2 (by omega)⟩⟩)
  let S : Finset (Ce Out) := {c | R (insert (z, c) D) ∧ s.lo c.1 ∉ F}
  have sub : #{ω ∈ s.ideal.con D | R (insert (s.ideal.ans ω z) D)} ≤ #{ω ∈ (rf In Out).con P | ω z ∈ F.biUnion fun d => {y | s.lo y = d}} + ∑ c ∈ S, #((rf In Out).con (s.add (z, c) P)) := by
    refine le_trans (card_le_card fun ω m => ?_) ((card_union_le _ _).trans (add_le_add le_rfl card_biUnion_le))
    obtain ⟨a, b⟩ := mem_filter.1 m; rw [cP] at a
    by_cases g : s.lo (ω z) ∈ F
    · exact mem_union_left _ (mem_filter.2 ⟨a, mem_biUnion.2 ⟨_, g, by simp⟩⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨s.cell ω z, mem_filter.2 ⟨mem_univ _, b, g⟩, s.mem_add.2 ⟨rfl, a⟩⟩)
  have a1 := (Nat.cast_le (α := ℝ)).2 (rf_fresh P z (fun e m => (pP e m).1) (F.biUnion fun d => {y | s.lo y = d}))
  have a2 : (#(F.biUnion fun d => ({y | s.lo y = d} : Finset Out)) : ℝ) ≤ 2 * #D * (p * Fintype.card Out) := by
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    rw [Nat.cast_sum]; refine (sum_le_card_nsmul _ _ _ fun d _ => lp d).trans ?_
    have : (#F : ℝ) ≤ 2 * #D := by rw [two_mul]; exact_mod_cast (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    rw [nsmul_eq_mul]; gcongr
  have hC : (0 : ℝ) < Fintype.card (Ce Out) := by exact_mod_cast Fintype.card_pos
  have a3 : ((∑ c ∈ S, #((rf In Out).con (s.add (z, c) P)) : ℕ) : ℝ) ≤ (u + v * #D) * #((rf In Out).con P) := by
    refine le_of_mul_le_mul_right ?_ hC
    have := (Nat.cast_le (α := ℝ)).2 (sum_le_card_nsmul S _ _ fun c m => fb c (mem_filter.1 m).2.2)
    rw [← sum_mul, Nat.cast_mul, smul_eq_mul, Nat.cast_mul] at this
    have k : (#S : ℝ) ≤ _ := le_trans (Nat.cast_le.2 (card_le_card fun c m => mem_filter.2 ⟨mem_univ _, (mem_filter.1 m).2.1⟩)) (h D z n)
    refine this.trans ?_; rw [mul_right_comm]; gcongr
  have a4 : (#{ω ∈ (rf In Out).con P | ω z ∈ F.biUnion fun d => {y | s.lo y = d}} : ℝ) ≤ 2 * p * #D * #((rf In Out).con P) := by
    refine le_of_mul_le_mul_right ?_ hO
    push_cast at a1; refine a1.trans ((mul_le_mul_of_nonneg_right a2 (by positivity)).trans (le_of_eq (by ring)))
  have := (Nat.cast_le (α := ℝ)).2 sub
  rw [Nat.cast_add] at this
  have e : (#(s.ideal.con D) : ℝ) = #((rf In Out).con P) := by rw [cP]
  rw [e]; refine le_trans (by convert this) (by linarith)
end Sq
end TowerProofs.SqueezeOracle
