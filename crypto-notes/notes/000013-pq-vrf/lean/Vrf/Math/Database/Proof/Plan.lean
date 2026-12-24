import Vrf.Math.Database.Proof.Weights
import Vrf.Math.Database.Proof.Rel
/-! # The two potentials on weights

won is the weight of the databases that win, and level k adds up the weights of the databases with a load of at least k. -/
noncomputable section
namespace Vrf.Database
open Classical Common Quantum Quantum.Textbook Finset Compressed Common.Walk
open scoped ENNReal
variable {X Y K B σ ι : Type} [Fintype Y] [Nonempty Y] [Fintype ι] {Γ : Game X Y K B σ ι} {N : ℕ} {δ η ε : ℝ} {C : Type} [Fintype C] {e : C ↪ X}
  {ρ ρ' : DB C Y → ℝ} {cost : σ → ℝ≥0∞}

/-- The root of the weight that r queries lift to the level k, where α gives the roots now. -/
def lev (g : ℝ) (α : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => α k
  | _ + 1, 0 => α 0
  | r + 1, k + 1 => lev g α r (k + 1) + g * lev g α r k
section
variable {g : ℝ} {α α' : ℕ → ℝ}
theorem lev_nonneg (hg : 0 ≤ g) (h : ∀ k, 0 ≤ α k) : ∀ r k, 0 ≤ lev g α r k
  | 0, k => h k
  | _ + 1, 0 => h 0
  | r + 1, k + 1 => add_nonneg (lev_nonneg hg h r _) (mul_nonneg hg (lev_nonneg hg h r k))
theorem le_lev (hg : 0 ≤ g) (h : ∀ k, 0 ≤ α k) : ∀ r k, α k ≤ lev g α r k
  | 0, _ => le_rfl
  | _ + 1, 0 => le_rfl
  | r + 1, k + 1 => (le_lev hg h r (k + 1)).trans (le_add_of_nonneg_right (mul_nonneg hg (lev_nonneg hg h r k)))
theorem lev_gain (hg : 0 ≤ g) (h0 : α' 0 ≤ α 0) (h : ∀ k, α' (k + 1) ≤ α (k + 1) + g * α k) : ∀ r k, lev g α' r k ≤ lev g α (r + 1) k
  | 0, 0 => h0
  | 0, k + 1 => h k
  | _ + 1, 0 => h0
  | r + 1, k + 1 => add_le_add (lev_gain hg h0 h r _) (mul_le_mul_of_nonneg_left (lev_gain hg h0 h r k) hg)
theorem lev_start (h : ∀ k, α (k + 1) = 0) : ∀ r k, lev g α r k = r.choose k * g ^ k * α 0
  | 0, 0 => by simp [lev]
  | 0, k + 1 => by simp [lev, h]
  | _ + 1, 0 => by simp [lev]
  | r + 1, k + 1 => by rw [lev, lev_start h, lev_start h, Nat.choose_succ_succ']; push_cast; ring
/-- The squares of a add up to at most the square of A. -/
def Under {O : Type} [Fintype O] (a : O → ℝ) (A : ℝ) : Prop := √(∑ o, a o ^ 2) ≤ A
theorem Under.add {O : Type} [Fintype O] {a b : O → ℝ} {A B : ℝ} (h : Under a A) (h' : Under b B) :
    Under (fun o => a o + b o) (A + B) := (sqrt_sum_add_sq_le _ a b).trans (add_le_add h h')
theorem Under.mul {O : Type} [Fintype O] {a : O → ℝ} {A : ℝ} (hg : 0 ≤ g) (h : Under a A) : Under (fun o => g * a o) (g * A) := by
  unfold Under
  simp only [mul_pow, ← mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg]
  exact mul_le_mul_of_nonneg_left h hg
theorem under_root {O : Type} [Fintype O] {x : O → ℝ} (h : ∀ o, 0 ≤ x o) : Under (fun o => √(x o)) √(∑ o, x o) := by
  simp only [Under, Real.sq_sqrt (h _), le_refl]
theorem under_lev {O : Type} [Fintype O] {a : O → ℕ → ℝ} (hg : 0 ≤ g) (h : ∀ k, Under (a · k) (α k)) :
    ∀ r k, Under (fun o => lev g (a o) r k) (lev g α r k)
  | 0, k => h k
  | _ + 1, 0 => h 0
  | r + 1, k + 1 => (under_lev hg h r (k + 1)).add ((under_lev hg h r k).mul hg)
end

/-- The entries of a database whose cells name points by e. -/
def ent (e : C ↪ X) (D : DB C Y) : Entries X Y := (entries D).image fun a => (e a.1, a.2)
omit [Nonempty Y] in
theorem mem_ent {D : DB C Y} {x : X} {y : Y} : (x, y) ∈ ent e D ↔ ∃ j, e j = x ∧ D j = some y := by
  simp only [ent, mem_image, mem_entries, Prod.mk.injEq]
  exact ⟨fun ⟨a, h, e1, e2⟩ => ⟨a.1, e1, e2 ▸ h⟩, fun ⟨j, h, c⟩ => ⟨(j, y), c, h, rfl⟩⟩
omit [Nonempty Y] in
theorem ent_table (D : DB C Y) : Table (ent e D) := by
  rintro ⟨x, y⟩ ha ⟨x', y'⟩ hb (rfl : x = x')
  obtain ⟨j, rfl, a⟩ := mem_ent.1 ha
  obtain ⟨j', c, b⟩ := mem_ent.1 hb
  cases e.injective c
  rw [Option.some.inj (a.symm.trans b)]
omit [Nonempty Y] in
theorem ent_put {E : DB C Y} {j : C} (h : E j = none) (u : Y) : ent e (E.put j u) = insert (e j, u) (ent e E) := by
  rw [ent, entries_put h, image_insert, ent]
omit [Nonempty Y] in
theorem ent_mono {D D' : DB C Y} (h : D.Within D') : ent e D ⊆ ent e D' := fun ⟨_, _⟩ a =>
  let ⟨j, m, c⟩ := mem_ent.1 a; mem_ent.2 ⟨j, m, h _ _ c⟩
omit [Nonempty Y] in
theorem ent_fresh {E : DB C Y} {j : C} (h : E j = none) {n} (hn : (entries E).card ≤ n) (hN : n < N) : Fresh N (ent e E) (e j) :=
  ⟨ent_table E, (card_image_le.trans hn).trans_lt hN, fun y c => by
    obtain ⟨j', m, a⟩ := mem_ent.1 c; cases e.injective m; simp [h] at a⟩
theorem chance_eq_pr (P : Y → Prop) : (Compressed.chance {u | P u} : ℝ) = pr (unif Y) P := by
  rw [pr, PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Compressed.chance, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  push_cast
  congr!

variable (Γ e) in
def won (s : σ) (ρ : DB C Y → ℝ) : ℝ := wt (fun D => Γ.wins s (ent e D)) ρ
def whole (ρ : DB C Y → ℝ) : ℝ := wt (fun _ => True) ρ
variable (Γ e) in
def level (s : σ) (ρ : DB C Y → ℝ) (k : ℕ) : ℝ := √(∑ i, wt (fun D => k ≤ Γ.load s i (ent e D)) ρ)
omit [Nonempty Y] in
theorem heavy_le (h0 : ∀ D, 0 ≤ ρ D) (s) : √(wt (fun D => Γ.Heavy s (ent e D)) ρ) ≤ level Γ e s ρ Γ.top := by
  refine Real.sqrt_le_sqrt ?_
  unfold wt
  rw [sum_comm]
  refine sum_le_sum fun D _ => ?_
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    refine le_trans ?_ (single_le_sum (fun i _ => by split_ifs; exacts [h0 D, le_rfl]) (mem_univ i))
    exact (if_pos hi).ge
  · exact sum_nonneg fun i _ => by split_ifs; exacts [h0 D, le_rfl]
variable (ok : Γ.Ok N δ η ε) (h0 : ∀ D, 0 ≤ ρ D) (G : Gain ρ ρ') {n : ℕ} (few : Few n ρ) (hn : n < N) (s : σ)
include G few ok h0 hn
theorem won_gain : √(won Γ e s ρ') ≤ √(won Γ e s ρ) + (2 * √δ * √(whole ρ) + level Γ e s ρ Γ.top) := by
  rw [← add_assoc]
  refine (G.root n _ (fun _ => True) (fun D => Γ.Heavy s (ent e D)) δ few fun E j hE c => ?_).trans
    (add_le_add le_rfl (heavy_le h0 s))
  have g (u) := ok.grows s (ent e E) _ (ent_table (E.put j u)) (by rw [ent_put hE]; exact subset_insert _ _)
  by_cases a : Γ.wins s (ent e E)
  · exact .inl ⟨a, fun u => (g u).1 a⟩
  by_cases b : Γ.Heavy s (ent e E)
  · exact .inr (.inl ⟨b, fun u => b.imp fun i hi => hi.trans ((g u).2 i)⟩)
  refine .inr (.inr (.inr ⟨a, trivial, fun _ => trivial, ?_⟩))
  simp only [chance_eq_pr, ent_put hE]
  exact ok.rare s _ _ (ent_fresh hE c hn) a b
theorem level_gain (r k : ℕ) : lev (2 * √η) (level Γ e s ρ') r k ≤ lev (2 * √η) (level Γ e s ρ) (r + 1) k := by
  have key (k k' : ℕ) (g : ℝ) (h : ∀ i, Sorts n (fun D : DB C Y => k ≤ Γ.load s i (ent e D)) (fun D => k' ≤ Γ.load s i (ent e D))
      (fun _ => False) g) : level Γ e s ρ' k ≤ level Γ e s ρ k + 2 * √g * level Γ e s ρ k' := by
    simpa [level] using root_sum (z := fun _ => 0) (c := 2 * √g) (by positivity) (fun i => wt_nonneg h0 _) (fun i => wt_nonneg h0 _)
      (fun _ => le_rfl) fun i => by simpa [wt] using G.root n _ _ _ g few (h i)
  refine lev_gain (by positivity) ?_ (fun k => key (k + 1) k η fun i E j hE c => ?_) r k
  · simpa using key 0 0 0 fun i E j _ _ => .inl ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
  have g (u) := (ok.grows s (ent e E) _ (ent_table (E.put j u)) (by rw [ent_put hE]; exact subset_insert _ _)).2 i
  obtain ⟨up, rare⟩ := ok.slow s _ _ i (ent_fresh hE c hn)
  simp only [← ent_put hE] at up rare
  rcases lt_trichotomy k (Γ.load s i (ent e E)) with a | a | a
  · exact .inl ⟨a, fun u => a.trans_le (g u)⟩
  · subst a
    exact .inr (.inr (.inr ⟨by omega, le_rfl, g, (chance_eq_pr _).trans_le rare⟩))
  · exact .inr (.inr (.inl ⟨by omega, fun u => by have := up u; omega⟩))
omit G h0 hn in
theorem level_step (hN : n ≤ N) (k : K) (b : B) : level Γ e (Γ.next s k b) ρ = level Γ e s ρ := by
  funext c
  refine congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun D _ => ?_)
  by_cases z : ρ D = 0
  · simp [z]
  · simp only [(ok.late s _ k (ent_table D) ((card_image_le.trans (few D z)).trans hN)).1]
    congr
omit G ok hn [Fintype ι] in
theorem won_step (ok : Γ.Priced N δ η cost) (hN : n ≤ N) (k : K) :
    ∑' b, Γ.draw s k b * .ofReal (won Γ e (Γ.next s k b) ρ) + cost s * .ofReal (whole ρ) ≤
      .ofReal (won Γ e s ρ) + ∑' b, Γ.draw s k b * (cost (Γ.next s k b) * .ofReal (whole ρ)) := by
  have q (A : DB C Y → Prop) : ENNReal.ofReal (wt A ρ) = ∑ D, (if A D then 1 else 0) * .ofReal (ρ D) := by
    rw [wt, ENNReal.ofReal_sum_of_nonneg fun D _ => by split_ifs; exacts [h0 D, le_rfl]]
    exact sum_congr rfl fun D _ => by split_ifs <;> simp
  simp only [won, whole, q, if_true, one_mul, ← mul_assoc, mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun D _ => ?_
  by_cases z : ρ D = 0
  · simp [z]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, weigh, ← add_mul, ← add_mul]
  refine mul_le_mul_left ?_ _
  split_ifs with a
  · refine add_le_add ?_ (ok.rises s k)
    rw [← weigh]
    exact (weighted_le _ fun b _ => by split_ifs <;> simp).trans_eq (tsum_const _ 1)
  · rw [zero_add]; exact ok.pays s _ k (ent_table D) ((card_image_le.trans (few D z)).trans hN) a
omit G ok few h0 hn
variable (Γ e N) in
/-- What the walk over a tree reads: t r bounds what r more queries add to the root of the weight that ends in E. -/
structure Plan (E : σ → Entries X Y → Prop) (t : ℕ → σ → (DB C Y → ℝ) → ℝ) : Prop where
  nonneg : ∀ r s ρ, 0 ≤ t r s ρ
  last : ∀ r s (Rc : DB C Y) ρ, (∀ D, 0 ≤ ρ D) → (∀ D, ρ D ≠ 0 → Rc.Within D) → E s (ent e Rc) →
    √(whole ρ) ≤ √(won Γ e s ρ) + t r s ρ
  split : ∀ (O : Type) [Fintype O] r s (ρ : O → DB C Y → ℝ), (∀ o D, 0 ≤ ρ o D) →
    Under (fun o => t r s (ρ o)) (t r s fun D => ∑ o, ρ o D)
  gain : ∀ r s ρ ρ' n, (∀ D, 0 ≤ ρ D) → Gain ρ ρ' → Few n ρ → n < N →
    ∃ d, 0 ≤ d ∧ √(won Γ e s ρ') ≤ √(won Γ e s ρ) + d ∧ t r s ρ' + d ≤ t (r + 1) s ρ
  step : ∀ r s ρ n k b, Few n ρ → n ≤ N → t r (Γ.next s k b) ρ = t r s ρ
omit [Nonempty Y] in
theorem level_nonneg (k) : 0 ≤ level Γ e s ρ k := Real.sqrt_nonneg _
omit [Nonempty Y] in
theorem under_level {O : Type} [Fintype O] {ρ : O → DB C Y → ℝ} (h : ∀ o D, 0 ≤ ρ o D) (r k) :
    Under (fun o => lev (2 * √η) (level Γ e s (ρ o)) r k) (lev (2 * √η) (level Γ e s fun D => ∑ o, ρ o D) r k) :=
  under_lev (by positivity) (fun k => by
    simp only [level, wt_sum]
    rw [sum_comm]
    exact under_root fun o => sum_nonneg fun i _ => wt_nonneg (h o) _) r k
theorem plan_wins (ok : Γ.Ok N δ η ε) : Plan Γ N e Γ.wins fun r s ρ =>
    r * (2 * √δ * √(whole ρ) + lev (2 * √η) (level Γ e s ρ) r Γ.top) := by
  have nn (r s) (ρ : DB C Y → ℝ) := lev_nonneg (g := 2 * √η) (by positivity) (level_nonneg (Γ := Γ) (e := e) (ρ := ρ) s) r Γ.top
  refine ⟨fun r s ρ => by have := nn r s ρ; positivity, fun r s Rc ρ h0 hR hE => ?_, fun O _ r s ρ h0 => ?_,
    fun r s ρ ρ' n h0 G few hn => ⟨_, ?_, won_gain ok h0 G few hn s, ?_⟩, fun r s ρ n k b few hn => by rw [level_step ok few s hn]⟩
  · have := nn r s ρ
    refine le_add_of_le_of_nonneg (Real.sqrt_le_sqrt (wt_mono h0 fun D z _ => ?_)) (by positivity)
    exact (ok.grows s _ _ (ent_table D) (ent_mono (hR D z))).1 hE
  · refine (Under.add (Under.mul (by positivity) ?_) (under_level s h0 r _)).mul (Nat.cast_nonneg r)
    rw [whole, wt_sum]; exact under_root fun o => wt_nonneg (h0 o) _
  · have := level_nonneg (Γ := Γ) (e := e) (ρ := ρ) s Γ.top; positivity
  · have a := level_gain (e := e) ok h0 G few hn s r Γ.top
    have b := le_lev (g := 2 * √η) (by positivity) (level_nonneg (Γ := Γ) (e := e) (ρ := ρ) s) (r + 1) Γ.top
    have c := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg r)
    rw [show whole ρ' = whole ρ from G.same]
    push_cast
    linarith
theorem plan_heavy (ok : Γ.Ok N δ η ε) : Plan Γ.mute N e Γ.Heavy fun r s ρ => lev (2 * √η) (level Γ e s ρ) r Γ.top := by
  refine ⟨fun r s ρ => lev_nonneg (by positivity) (level_nonneg s) _ _, fun r s Rc ρ h0 hR hE => ?_,
    fun O _ r s ρ h0 => under_level s h0 r _, fun r s ρ ρ' n h0 G few hn => ⟨0, le_rfl, by simp [won, wt, Game.mute], ?_⟩,
    fun r s ρ n k b few hn => congrArg (lev _ · r _) (level_step ok few s hn k b)⟩
  · refine le_add_of_nonneg_of_le (Real.sqrt_nonneg _) (((Real.sqrt_le_sqrt (wt_mono h0 fun D z _ => ?_)).trans
      (heavy_le h0 s)).trans (le_lev (by positivity) (level_nonneg s) _ _))
    exact hE.imp fun i hi => hi.trans ((ok.grows s _ _ (ent_table D) (ent_mono (hR D z))).2 i)
  · rw [add_zero]; exact level_gain ok h0 G few hn s r _
end Vrf.Database
