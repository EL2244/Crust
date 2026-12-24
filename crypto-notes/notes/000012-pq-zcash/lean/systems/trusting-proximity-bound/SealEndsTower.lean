import TowerJoin
import SealLastLevel
/-! The seal's last level as the ending of a tower, and the weights of points modulo `N`. -/
open Polynomial Finset Module PolyMultLevels FoldTowerTests
open scoped Classical NNReal
namespace TowerLevels
variable {B F V : Type} [Field B] [Field F] [Algebra B F] [Fintype F] [AddCommGroup V] [Module F V]

theorem Pr_le_one_point {α : Type} [Fintype α] {E : α → Prop} (h : ∀ x y, E x → E y → x = y) :
    Pr E ≤ 1 / Fintype.card α :=
  (Pr_le_of_card (n := 1) (card_le_one.2 fun x p y q => h x y (by simpa using p) (by simpa using q))).trans
    (by simp)

/-- A nonzero table stays nonzero through the sum rounds, off one coin a round. -/
theorem rounds_nonzero (lag : Bool) (n : ℕ) : ∀ (h : ℕ) (w : Dual F (Tab h V)) (cl : F) (z v) {T : Tab h F}, T ≠ 0 →
    ((Inner.rounds (τ := 0) lag (2 / Fintype.card F) n h w cl).run 0 z v).RBR fun o => foldAll lag o.y T ≠ 0
  | 0, _, _, _, _, T, hT => fun e => hT (funext fun b => by rw [Subsingleton.elim b ![]]; exact e)
  | h + 1, w, cl, z, v, T, hT => fun s m => by
    have z0 : ∀ y : F, FoldTowerTests.fold lag y (0 : Tab (h + 1) F) = 0 := fun y => by
      funext b; cases lag <;> simp [FoldTowerTests.fold, FoldTowerTests.slope, lo, FoldTowerTests.hi]
    refine ⟨fun y => FoldTowerTests.fold lag y T = 0, (Pr_le_one_point fun y y' a b => by_contra fun e =>
      hT ((TowerResults.one_line_through (lag := lag) e 0 0).unique ⟨a, b⟩ ⟨z0 _, z0 _⟩)).trans (by
        push_cast; rw [add_zero]; gcongr; norm_num), fun y hy => (Proto.rbr_bind _ _).2
      ((rounds_nonzero lag n h _ _ _ _ hy).mono fun o ho => ho)⟩

variable {Dom : Finset F} {M k r t sl R n g As : ℕ} {lv : FoldTowerTests.Level B F}

/-- **The 19 last levels of the seal meet `Tower.OK`**: no premise on a false table or a vanishing fold is left.
The level below has uniform points here; `mod_weight` and `Biased.rbr` pass to numbers modulo `N`. -/
theorem seal_ends_tower (hF : Fintype.card F = 2 ^ 128) (hM : M = 2 ^ 64)
    (hx : (sl, R, n, k, t, g, As, r) ∈ sealRows) (hN : 0 < n * 1024) (ω : Fin (n * 1024) ≃ Dom)
    (hs : Spread lv.pts) {Mg : Merger F (lv.Eqs 0)} (hm : Merge Mg.cf Mg.m)
    (idx : Fin (2 ^ R) × Unit ≃ (Fin R → Bool)) (read : Table F (Fin (2 ^ R) × Unit) k → lv.Row)
    {wt : lv.Side → Dual F (Tab R F[X])}
    (hE : ∀ n (w : Dual F lv.Row) f, wt (n, w) (embed idx f) = w (read f))
    (A : Solver k r Dom (Fin (2 ^ R)) Unit) :
    (Tower.other fun p => (sealLast hN ω M t (.done ()) (fun _ => (p.points 1 Mg 0 0 fun w cl =>
        Inner.rounds (τ := 0) true (2 / Fintype.card F) w.1 R (wt w) cl).run 0 ![] ![])
      (fun o j => ∏ i, if idx j i then o.y i else 1 - o.y i) (fun o => {h | o.w h = o.cl})
      (1 / 2 ^ 129) (1 / 2 ^ (132 - g)) A).bind fun o => .done ⟨(), o.accept, o.extracted.map read⟩).OK := by
  refine fun p => doomed_map (Rel' := fun _ f => p.Valid (read f)) _ _ _ (fun _ e => e) (fun _ _ e => e) fun U => ?_
  have s2 : S2 F ((p.points 1 Mg 0 0 fun w cl =>
      Inner.rounds (τ := 0) true (2 / Fintype.card F) w.1 R (wt w) cl).run 0 ![] ![])
      fun o j => ∏ i, if idx j i then o.y i else 1 - o.y i := by
    refine fun l hl => Proto.rbr_coin_of_forall fun c => (rounds_nonzero true _ R _ _ _ _
      (T := fun b => l (idx.symm b)) fun e => hl (funext fun j => ?_)).mono fun o ho e => ho ?_
    · simpa using congrFun e (idx j)
    · rw [TowerResults.value_formula, ← idx.sum_comp]
      simpa using e
  obtain ⟨bad, b1, b2⟩ := seal_rows hF hM hx hN ω (past := .done ()) (Rel := fun _ f => p.Valid (read f))
    (π := fun _ => _) ⟨TowerResults.last_level_tables hs hm true idx read hE p, s2⟩ A U
  refine .inr (le_trans (Pr_mono fun χ => not_imp_comm.1 fun hb g' => ?_) b1)
  refine doomed_bind (((Proto.rbr_bind _ _).1 (b2 χ hb g')).mono fun o ho h => ?_)
  refine (knowledge_iff_doomed_settled (π := .done ()) (st := fun _ => ()) (ε := fun _ => _) (rest := fun _ => _)
    (ext := fun _ => polys k (A.fracs (fun i _ => U i) (agree (s := 1) (M := Unit) 0 (fun i _ => U i)
      (fun _ => mul χ) fun _ _ => g'))) ?_).1 (ho h)
  exact fun _ _ => ⟨rfl, rfl⟩

/-- The premise of `Biased.coin` for points modulo `N` drawn with merging coins: `γ = (1 + N/M)^t`. -/
theorem mod_weight {Γ : Type} [Fintype Γ] {D : Finset B} {N : ℕ} (hN : 0 < N) (hM : 0 < M) (ω : Fin N ≃ D)
    (c : (Fin t → D) × Γ) :
    Pr (fun a : (Fin t → Fin M) × Γ => (fun j => ω ⟨a.1 j % N, Nat.mod_lt _ hN⟩, a.2) = c) ≤
      (1 + N / M) ^ t / Fintype.card ((Fin t → D) × Γ) := by
  have one : ∀ x, Pr (fun a : Fin M => ω ⟨a % N, Nat.mod_lt _ hN⟩ = x) ≤ 1 / N + 1 / M := fun x => by
    have := points_modulo hN hM ω 1 1 {x} (by simp)
    rw [pow_one, Nat.cast_one, one_mul] at this
    exact (Pr_le_equiv (Equiv.funUnique (Fin 1) (Fin M)).symm fun a h => by
      simpa [Set.range_subset_iff] using h).trans this
  have all : Pr (fun a : Fin t → Fin M => ∀ j, ω ⟨a j % N, Nat.mod_lt _ hN⟩ = c.1 j) ≤ (1 / N + 1 / M) ^ t := by
    refine le_trans (le_of_eq ?_) (show ∏ j, Pr (fun a : Fin M => ω ⟨a % N, Nat.mod_lt _ hN⟩ = c.1 j) ≤ _ by
      rw [← Fin.prod_const]
      gcongr with j
      exacts [fun _ _ => Pr_nonneg _, one _])
    convert Pr_pi (A := fun _ : Fin t => Fin M) fun j a => ω ⟨a % N, Nat.mod_lt _ hN⟩ = c.1 j
  refine (Pr_prod_le (Bad := fun a : Fin t → Fin M => ∀ j, ω ⟨a j % N, Nat.mod_lt _ hN⟩ = c.1 j)
    (p := 1 / Fintype.card Γ) (q := 0) (by positivity) le_rfl (fun a _ => ?_) fun a h => ?_).trans ?_
  · exact Pr_le_one_point fun x y p q => (congrArg Prod.snd p).trans (congrArg Prod.snd q).symm
  · exact (Pr_false fun y e => h (congrFun (congrArg Prod.fst e))).le
  · have a : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [add_zero, Fintype.card_prod, Fintype.card_fun, ← Fintype.card_congr ω, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, ← div_div, ← div_pow, div_eq_mul_one_div (_ ^ t), add_div, div_right_comm,
      div_self a.ne']
    exact mul_le_mul_of_nonneg_right all (by positivity)
end TowerLevels
#print axioms TowerLevels.rounds_nonzero
#print axioms TowerLevels.seal_ends_tower
#print axioms TowerLevels.mod_weight
