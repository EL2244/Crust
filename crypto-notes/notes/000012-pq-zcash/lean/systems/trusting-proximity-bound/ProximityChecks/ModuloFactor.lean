import TowerJoin
import SealLastLevel
import SealUpperLevels
/-! Check: the factor of biased_coin for t numbers below M reduced modulo N, beside any merging coin. -/
open Polynomial Finset Module PolyMultLevels FoldTowerTests
open scoped Classical NNReal
namespace TowerLevels
theorem modulo_factor {B Γ : Type} [Field B] [Fintype Γ] {Dom : Finset B} {N M t : ℕ} (hN : 0 < N) (hM : 0 < M)
    (ω : Fin N ≃ Dom) (c : (Fin t → Dom) × Γ) :
    Pr (fun a : (Fin t → Fin M) × Γ => ((fun j => ω ⟨a.1 j % N, Nat.mod_lt _ hN⟩), a.2) = c) ≤
      (1 + N / M : ℝ) ^ t / Fintype.card ((Fin t → Dom) × Γ) := by
  have one : ∀ x : Dom, Pr (fun a : Fin M => ω ⟨a % N, Nat.mod_lt _ hN⟩ = x) ≤ 1 / N + 1 / M := fun x => by
    have := points_modulo hN hM ω 1 1 {x} (by simp)
    rw [← Pr_equiv (Equiv.funUnique (Fin 1) (Fin M))]
    simpa [Set.range_subset_iff] using this
  have all : Pr (fun a : Fin t → Fin M => (fun j => ω ⟨a j % N, Nat.mod_lt _ hN⟩) = c.1) ≤ (1 / N + 1 / M : ℝ) ^ t := by
    rw [Pr_congr (F := fun a : Fin t → Fin M => ∀ j, ω ⟨a j % N, Nat.mod_lt _ hN⟩ = c.1 j) fun _ => funext_iff]
    refine le_trans (le_of_eq (by
      convert Pr_pi (A := fun _ : Fin t => Fin M) fun j a => ω ⟨a % N, Nat.mod_lt _ hN⟩ = c.1 j))
      ((prod_le_prod₀ (fun _ _ => Pr_nonneg _) fun j _ => one (c.1 j)).trans (by simp))
  have n : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have g : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c.2⟩)
  have e : #{a : (Fin t → Fin M) × Γ | ((fun j => ω ⟨a.1 j % N, Nat.mod_lt _ hN⟩), a.2) = c} ≤
      #{a : Fin t → Fin M | (fun j => ω ⟨a j % N, Nat.mod_lt _ hN⟩) = c.1} :=
    card_le_card_of_injOn Prod.fst (fun a h => by
      simpa using congrArg Prod.fst (mem_filter.1 (mem_coe.1 h)).2) fun a h b h' q => Prod.ext q
        ((congrArg Prod.snd (mem_filter.1 (mem_coe.1 h)).2).trans (congrArg Prod.snd (mem_filter.1 (mem_coe.1 h')).2).symm)
  refine (Pr_le_of_card (by convert e)).trans ?_
  rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, ← div_div, ← div_div]
  refine div_le_div_of_nonneg_right (le_trans (le_of_eq (by rw [Pr]; congr!)) (all.trans (le_of_eq ?_))) g.le
  rw [Fintype.card_fun, ← Fintype.card_congr ω, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, ← div_pow]
  congr 1
  field_simp

variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]
theorem rounds_ne (n : ℕ) {h : ℕ} : ∀ (w : Dual F (Tab h F[X])) cl z v {l : Tab h F}, l ≠ 0 →
    ((Inner.rounds (τ := 0) true (2 / Fintype.card F) n h w cl).run 0 z v).RBR fun o => foldAll true o.y l ≠ 0 := by
  induction h with
  | zero => exact fun _ _ _ _ l hl e => hl (funext fun b => by rw [Subsingleton.elim b ![]]; exact e)
  | succ h ih =>
    intro w cl z v l hl s m
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hl
    obtain ⟨bad, b1, b2⟩ := roots_bad (p := C (lo l (Fin.tail b)) + X * C (FoldTowerTests.hi l (Fin.tail b) - lo l (Fin.tail b)))
      (n := 2) (fun e => hb (by
        have e0 := congrArg (eval 0) e
        have e1 := congrArg (eval 1) e
        simp [lo, FoldTowerTests.hi] at e0 e1
        rw [← Fin.cons_self_tail b]
        cases b 0 <;> simp [e0, e1])) (by compute_degree!)
    refine ⟨(· ∈ bad), by rw [add_zero]; exact_mod_cast Pr_le_of_card (by simpa using b1), fun y hy => (Proto.rbr_bind _ _).2
      ((ih _ _ _ _ (l := FoldTowerTests.fold true y l) fun e => hy (b2 y (by
        simpa [FoldTowerTests.fold, FoldTowerTests.slope] using congrFun e (Fin.tail b)))).mono fun o ho => ho)⟩

/-- The rounds in between: points modulo N at the level below, merging coins, R sum rounds. -/
noncomputable def between {lv : FoldTowerTests.Level B F} {N R : ℕ} (M : ℕ) (hN : 0 < N) (ω : Fin N ≃ lv.Dom) (q : (Fin lv.t → lv.Dom) → lv.Q)
    (Mg : Merger F (lv.Eqs 0)) (wt : lv.Side → Dual F (Tab R F[X])) (p : lv.Hand) : Proto (Out F F[X] 0 R) :=
  .coin ((1 + N / M) ^ lv.t * ptsErr (Fintype.card F) lv.n lv.A lv.t 1 Mg.m) ((Fin lv.t → Fin M) × Mg.Γ) fun a =>
    let x := q fun j => ω ⟨a.1 j % N, Nat.mod_lt _ hN⟩
    let w : lv.Side := (lv.note p.note p.y p.zc 0 x 0 (Mg.cf a.2), fun g => p.w g + ∑ i, Mg.cf a.2 i * p.lhs 0 x g i)
    (Inner.rounds (τ := 0) true (2 / Fintype.card F) w.1 R (wt w) (p.cl + ∑ i, Mg.cf a.2 i * p.rhs 0 x i)).run 0 ![] ![]

/-- Both premises of seal_rows hold for these rounds, with "valid row of the level below" as relation. -/
theorem between_sound {lv : FoldTowerTests.Level B F} {N M R k : ℕ} (hN : 0 < N) (hM : 0 < M) (ω : Fin N ≃ lv.Dom)
    (q : (Fin lv.t → lv.Dom) ≃ lv.Q) (hq : ∀ x, lv.pts (q x) = x) {Mg : Merger F (lv.Eqs 0)} (hm : Merge Mg.cf Mg.m)
    (idx : Fin (2 ^ R) × Unit ≃ (Fin R → Bool)) (read : Table F (Fin (2 ^ R) × Unit) k → lv.Row)
    {wt : lv.Side → Dual F (Tab R F[X])} (hE : ∀ n (w : Dual F lv.Row) f, wt (n, w) (embed idx f) = w (read f)) (p : lv.Hand) :
    let y := fun (o : Out F F[X] 0 R) j => ∏ i, if idx j i then o.y i else if true then 1 - o.y i else 1
    S1 (fun f => p.Valid (read f)) (between M hN ω q Mg wt p) y (fun o => {h | o.w h = o.cl}) ∧
      S2 F (between M hN ω q Mg wt p) y := by
  intro y
  have hs : Spread lv.pts := fun T => by
    rw [← Pr_equiv q]
    simpa only [hq, id] using TowerResults.points_uniform lv.t T
  refine ⟨fun f hf => biased_coin (fun a : (Fin lv.t → Fin M) × Mg.Γ =>
      ((q fun j => ω ⟨a.1 j % N, Nat.mod_lt _ hN⟩, a.2) : lv.Q × Mg.Γ)) (fun c => ?_)
      (TowerResults.last_level_tables hs hm true idx read hE p f hf), fun l hl => Proto.rbr_coin_of_forall fun a =>
    (rounds_ne _ _ _ _ _ (l := fun b => l (idx.symm b)) fun e => hl (funext fun i => by
      simpa using congrFun e (idx i))).mono fun o ho e => ho ?_⟩
  · have := modulo_factor hN hM ω (q.symm c.1, c.2)
    rw [Fintype.card_congr (q.prodCongr (.refl Mg.Γ))] at this
    push_cast
    refine le_trans (le_of_eq (Pr_congr fun a => ?_)) this
    simp [Prod.ext_iff, Equiv.eq_symm_apply]
  · rw [← e, TowerResults.value_formula, ← idx.sum_comp]
    simp [y]

/-- So the 19 last levels extract a valid row of the level below, for any hand. -/
theorem seal_valid (hF : Fintype.card F = 2 ^ 128) {sl R n k t g As r : ℕ} (hx : (sl, R, n, k, t, g, As, r) ∈ sealRows)
    {Dom : Finset F} (hn : 0 < n * 1024) (ω' : Fin (n * 1024) ≃ Dom) {lv : FoldTowerTests.Level B F} {N : ℕ} (hN : 0 < N) (ω : Fin N ≃ lv.Dom)
    (q : (Fin lv.t → lv.Dom) ≃ lv.Q) (hq : ∀ x, lv.pts (q x) = x) {Mg : Merger F (lv.Eqs 0)} (hm : Merge Mg.cf Mg.m)
    (idx : Fin (2 ^ R) × Unit ≃ (Fin R → Bool)) (read : Table F (Fin (2 ^ R) × Unit) k → lv.Row)
    {wt : lv.Side → Dual F (Tab R F[X])} (hE : ∀ n (w : Dual F lv.Row) f, wt (n, w) (embed idx f) = w (read f))
    (A : Solver k r Dom (Fin (2 ^ R)) Unit) :
    (sealLast hn ω' (2 ^ 64) t (.send lv.Hand .done) (between (2 ^ 64) hN ω q Mg wt)
      (fun o j => ∏ i, if idx j i then o.y i else if true then 1 - o.y i else 1) (fun o => {h | o.w h = o.cl})
      (1 / 2 ^ 129) (1 / 2 ^ (132 - g)) A).Knowledge fun p f => p.Valid (read f) :=
  seal_rows hF rfl hx hn ω' (past := .send lv.Hand .done)
    (fun p => between_sound hN (Nat.two_pow_pos _) ω q hq hm idx read hE p) A

/-- What seal_valid asks of the level below. -/
def Below (lv : FoldTowerTests.Level F F) : Prop :=
  (∃ q : (Fin lv.t → lv.Dom) ≃ lv.Q, ∀ y, lv.pts (q y) = y) ∧ (∃ Mg : Merger F (lv.Eqs 0), Mg.m = 1 ∧ Mg.Built true ∧ Merge Mg.cf Mg.m) ∧
    ∀ (R k : ℕ) (idx : Fin (2 ^ R) × Unit ≃ (Fin R → Bool)) (read : Table F (Fin (2 ^ R) × Unit) k →ₗ[F] lv.Row),
      ∃ wt : lv.Side → Dual F (Tab R F[X]), ∀ n (w : Dual F lv.Row) f, wt (n, w) (embed idx f) = w (read f)

theorem below_of {x : FoldTowerTests.Row} (h : x.Holds) (hq : Fintype.card F = x.q) (hn : x.n ≤ x.q) :
    ∃ lv : FoldTowerTests.Level F F, x.Matches lv ∧ lv.Built true false x ∧ lv.OK ∧ Below lv := by
  obtain ⟨lv, a, b, -, c⟩ := level_exists (B := F) (F := F) h hq (hn.trans hq.ge) true false (by simp) fun _ => ⊤
  obtain ⟨Mg, m1, m3, m2⟩ := merger_exists (F := F) (I := lv.Eqs 0) true (m := 1) rfl
  exact ⟨lv, a, b, c, ⟨(Equiv.ofBijective _ b.2.2.2.1).symm, (Equiv.ofBijective _ b.2.2.2.1).apply_symm_apply⟩,
    ⟨Mg, m1, m3, m2⟩, fun _ _ idx read => TowerResults.last_level_weights idx.injective read⟩

theorem upper_q : ∀ x ∈ sealUpper, x.q = 2 ^ 128 ∧ x.n ≤ x.q := by decide +kernel

/-- Such levels exist at all 51 upper sizes, with uniform points and samples. -/
theorem below_exists (hF : Fintype.card F = 2 ^ 128) (x : FoldTowerTests.Row) (hx : x ∈ sealUpper) :
    ∃ lv : FoldTowerTests.Level F F, x.Matches lv ∧ lv.Built true false x ∧ lv.OK ∧ Below lv :=
  below_of (seal_upper.2 x hx) (hF.trans (upper_q x hx).1.symm) (upper_q x hx).2
end TowerLevels
#print axioms TowerLevels.below_exists
#print axioms TowerLevels.seal_valid
#print axioms TowerLevels.between_sound
#print axioms TowerLevels.modulo_factor
