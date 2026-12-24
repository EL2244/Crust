import ShortCollisions.Deletion.Greedy
import ShortCollisions.Deletion.Stems
import ShortCollisions.Runs.Subsets

/-!
# Executing a few runs first

A random fraction `θ` of the runs, the *coalition*, is executed before the others. Its stems are then known while the heads of the
edges that it does not query are still uniform, so a gambler may bet on those edges with foresight. Since few runs share a recent
edge, the coalition sees a fraction `θ / 2` of what there is to see, and the error `z` of the betting lemma grows to `z / θ`.

We average the bets over the coalition *inside* the betting lemma. This gives an inequality between means that holds for most
oracles, and everything after it is about one fixed oracle.
-/

noncomputable section
namespace ShortCollisions.Deletion
open MD Fintype

section
variable {Ω ι : Type} [Finite Ω] [Nonempty Ω] {z k k' : ℝ} {P P' : Ω → Prop}

/-- `P` fails with probability at most `k exp (-z)`. -/
def Usually (z k : ℝ) (P : Ω → Prop) : Prop := (unif Ω).pr (¬P ·) ≤ k * Real.exp (-z)

theorem Usually.mono (h : Usually z k P) (imp : ∀ F, P F → P' F) : Usually z k P' :=
  (Law.pr_mono _ fun F => mt (imp F)).trans h

theorem Usually.and (h : Usually z k P) (h' : Usually z k' P') : Usually z (k + k') fun F => P F ∧ P' F :=
  (Law.pr_le_add _ fun _ => not_and_or.1).trans ((add_le_add h h').trans (add_mul _ _ _).ge)

theorem Usually.all [Fintype ι] {P : ι → Ω → Prop} (h : ∀ i, Usually z 1 (P i)) : Usually z (card ι) fun F => ∀ i, P i F :=
  (Law.pr_mono _ fun _ => not_forall.1).trans (Law.pr_exists_le_card_mul_const _ fun i => le_trans (h i) (one_mul _).le)

theorem usually_le {X : Ω → ℝ} (h : ExpTail X) (z : ℝ) : Usually z 1 (X · ≤ z) :=
  (Law.pr_mono _ fun _ h => (not_le.1 h).le).trans ((h.pr_le z).trans (one_mul _).ge)

end

/-- The weights, the number `ν` of runs that may share a recent vertex, and the error `z` allowed in each use of the betting lemma. -/
structure Scale extends Weights where
  ν : ℝ
  z : ℝ
  one_le_ν : 1 ≤ ν
  z_nonneg : 0 ≤ z

namespace Scale
variable (W : Scale)

/-- The fraction of the runs that is executed first. -/
def θ : ℝ := 1 / (4 * (W.h * W.ν))

/-- Every exceptional set will have a small multiple of `z / θ` edges. -/
def unit : ℝ := 4 * (W.h * W.ν) * W.z

theorem one_le_h : (1 : ℝ) ≤ W.h := Nat.one_le_cast.2 W.h_pos
theorem ν_le : W.ν ≤ W.h * W.ν := le_mul_of_one_le_left (by linarith [W.one_le_ν]) W.one_le_h
theorem θ_pos : 0 < W.θ := one_div_pos.2 (by linarith [W.ν_le, W.one_le_ν])
theorem θ_mul : W.θ * (4 * (W.h * W.ν)) = 1 := one_div_mul_cancel (one_div_pos.1 W.θ_pos).ne'
theorem θ_mul_ν : W.θ * W.ν ≤ 1 / 4 := by nlinarith [W.θ_mul, mul_le_mul_of_nonneg_left W.ν_le W.θ_pos.le]
theorem θ_le_one : W.θ ≤ 1 := by nlinarith [W.θ_mul_ν, mul_le_mul_of_nonneg_left W.one_le_ν W.θ_pos.le]
theorem θ_mul_unit : W.θ * W.unit = W.z := by rw [unit, ← mul_assoc, W.θ_mul, one_mul]
theorem z_le_unit : 4 * W.z ≤ W.unit := mul_le_mul_of_nonneg_right (by linarith [W.ν_le, W.one_le_ν]) W.z_nonneg

/-- The law of the coalition. -/
abbrev coalition (S : ℕ) : Law (Finset (Fin S)) := randomSubset (Fin S) W.θ

theorem pr_mem {S : ℕ} (ρ : Fin S) : ((W.coalition S).ex fun Γ => ind (ρ ∈ Γ)) = W.θ := pr_randomSubset_mem W.θ_pos.le W.θ_le_one ρ

end Scale

variable {V Block α : Type} {S T : ℕ}

/-- The coalition first, and then the other runs. -/
def order (Γ : Finset (Fin S)) (ρ : Fin S) : ℕ := if ρ ∈ Γ then ρ else S + ρ

theorem order_injective (Γ : Finset (Fin S)) : (order Γ).Injective := fun ρ ρ' e => Fin.ext <| by
  have := ρ.2
  have := ρ'.2
  simp only [order] at e
  split_ifs at e <;> omega

theorem order_lt_outside {Γ : Finset (Fin S)} {ρ ρ' : Fin S} (out : ρ ∉ Γ) : order Γ ρ' < order Γ ρ ↔ ρ' ∈ Γ ∨ (ρ' : ℕ) < ρ := by
  have := ρ'.2
  by_cases h : ρ' ∈ Γ <;> simp only [order, out, h, ite_true, ite_false, true_or, false_or, iff_true] <;> omega

namespace Setting
variable (s : Setting V Block α S T)

/-- A recent edge that the coalition does not query. -/
def Free (Γ : Finset (Fin S)) (H : V × Block → V) (p : Pos S T) : Prop := s.Recent H p ∧ ∀ ρ ∈ Γ, ¬s.Asks H ρ p

variable [Fintype V] [Nonempty V] [Finite Block] (W : Scale)

/-- The offline queries, with those of the coalition first. -/
abbrev reordered (Γ : Finset (Fin S)) : Exploration (randomFunction (V × Block) V) (Pos S T) :=
  .inOrder _ s.runs T (order Γ) (order_injective Γ)

/-- The betting lemma for the reordered queries, averaged over the coalition. -/
theorem reordered_bets {bet : Finset (Fin S) → (V × Block → V) → Pos S T → V → ℝ}
    (predictable : ∀ Γ, (s.reordered Γ).Predictable (bet Γ)) (nonneg : ∀ Γ H p v, 0 ≤ bet Γ H p v)
    (le_one : ∀ Γ H p v, bet Γ H p v ≤ 1) : Usually W.z 1 fun H => ((W.coalition S).ex fun Γ => (s.reordered Γ).winnings (bet Γ) H) ≤
      4 * ((W.coalition S).ex fun Γ => ∑ p, (unif V).ex (bet Γ H p)) + W.z := by
  refine (usually_le (ExpTail.average (W.coalition S) fun Γ =>
    (s.reordered Γ).betting (by simp) (predictable Γ) (nonneg Γ) (le_one Γ)) W.z).mono fun H h => ?_
  have : ((W.coalition S).ex fun Γ => (s.reordered Γ).stakes (bet Γ) H) ≤ (W.coalition S).ex fun Γ => ∑ p, (unif V).ex (bet Γ H p) :=
    Law.ex_mono _ fun Γ => Finset.sum_le_sum fun p _ => ind_mul_le _ (Law.ex_nonneg _ _ (nonneg Γ H p))
  simp only [Law.ex_sub, Law.ex_const_mul] at h
  linarith

/-- **Betting with foresight.** The bet on a free edge may depend on all the earlier answers and on the whole of the coalition. -/
theorem foresight {bet : Finset (Fin S) → (V × Block → V) → Pos S T → V → ℝ}
    (known : ∀ Γ H H' (p : Pos S T), s.old ≤ p.1 → s.Until H H' (rank p) →
      (∀ ρ ∈ Γ, (s.runs ρ).view H' T = (s.runs ρ).view H T) → bet Γ H' p = bet Γ H p)
    (nonneg : ∀ Γ H p v, 0 ≤ bet Γ H p v) (le_one : ∀ Γ H p v, bet Γ H p v ≤ 1) :
    Usually W.z 1 fun H => ((W.coalition S).ex fun Γ => ∑ p, ind (s.Free Γ H p) * bet Γ H p (s.head H p)) ≤
      4 * ((W.coalition S).ex fun Γ => ∑ p, (unif V).ex (bet Γ H p)) + W.z := by
  -- Outside the coalition such a bet depends only on what comes earlier in the new order, and a free edge is new in that order.
  refine (s.reordered_bets W (bet := fun Γ H p v => ind (p.1 ∉ Γ ∧ s.old ≤ p.1) * bet Γ H p v) ?_
    (fun _ _ _ _ => mul_nonneg (ind_nonneg _) (nonneg _ _ _ _))
    fun _ _ _ _ => (ind_mul_le _ (nonneg _ _ _ _)).trans (le_one _ _ _ _)).mono fun H h => le_trans ?_ (h.trans ?_)
  · intro Γ H H' p same
    refine funext fun v => ind_mul_congr fun ⟨out, recent⟩ => congrFun (known Γ H H' p recent (fun p' lt => ?_) fun ρ hρ => ?_) v
    · exact same p' (Exploration.inOrder_lt.2 ((rank_lt_iff.1 lt).imp (fun lt => (order_lt_outside out).2 (.inr lt))
        fun h => ⟨Fin.ext h.1, h.2⟩))
    · exact (Exploration.inOrder_sameBefore.1 same).1 ρ ((order_lt_outside out).2 (.inl hρ))
  · refine Law.ex_mono _ fun Γ => Finset.sum_le_sum fun p _ => ?_
    rw [← mul_assoc, ← ind_and]
    refine mul_le_mul_of_nonneg_right (ind_mono fun free => ?_) (nonneg _ _ _ _)
    have out : p.1 ∉ Γ := fun h => free.2 _ h (asks_self p)
    refine ⟨fun p' lt same => ?_, out, free.1.old_le⟩
    have e : s.edge H p = s.edge H p' := (Model.sameEdge_function _ _ _).1 same
    rw [Exploration.inOrder_lt, order_lt_outside out, or_assoc] at lt
    rcases lt with inside | lt
    · exact free.2 _ inside ⟨p'.2, p'.2.2, e.symm⟩
    · exact free.1.1 p' (rank_lt_iff.2 (lt.imp_right fun h => ⟨congrArg _ h.1, h.2⟩)) e
  · exact add_le_add (mul_le_mul_of_nonneg_left (Law.ex_mono _ fun Γ => Finset.sum_le_sum fun p _ =>
      Law.ex_mono _ fun v => ind_mul_le _ (nonneg _ _ _ _)) (by norm_num)) le_rfl

/-- **One gambler for each run.** He knows the past and the whole of his run, and bets that an edge which his run does not query
will land in a set of vertices. Together the gamblers win little more than they stake, if each edge pays at most `ν` of them. -/
theorem lone_gamblers (target : (V × Block → V) → Fin S → Pos S T → V → Prop)
    (known : ∀ H H' ρ (p : Pos S T), s.old ≤ p.1 → s.Until H H' (rank p) → (s.runs ρ).view H' T = (s.runs ρ).view H T →
      target H' ρ p = target H ρ p) :
    Usually W.z 1 fun H => s.Sparse H W.ν → ∀ won : Pos S T → Fin S → Prop,
      (∀ p ρ, won p ρ → s.Recent H p ∧ ¬s.Asks H ρ p ∧ target H ρ p (s.head H p)) → (∀ p, count (won p) ≤ W.ν) →
      ∑ p, count (won p) ≤ 8 * ((∑ ρ, ∑ p, count (target H ρ p)) / card V) + 2 * W.unit := by
  -- The coalition bets on every vertex that one of its members bets on.
  refine (s.foresight W (bet := fun Γ H p v => ind (∃ ρ ∈ Γ, target H ρ p v)) ?_ (fun _ _ _ _ => ind_nonneg _)
    fun _ _ _ _ => ind_le_one _).mono fun H bets sparse won valid few => ?_
  · exact fun Γ H H' p recent past views => funext fun v => ind_congr <| exists_congr fun ρ => and_congr_right fun hρ => by
      rw [known H H' ρ p recent past (views ρ hρ)]
  -- It collects a gambler's win if he is a member, and no other member wins there or visits that vertex.
  have winnings : W.θ / 2 * ∑ p, count (won p) ≤
      (W.coalition S).ex fun Γ => ∑ p, ind (s.Free Γ H p) * ind (∃ ρ ∈ Γ, target H ρ p (s.head H p)) := by
    rw [Law.ex_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    calc W.θ / 2 * count (won p) ≤ (W.coalition S).ex fun Γ => count fun ρ =>
          won p ρ ∧ ρ ∈ Γ ∧ ∀ ρ' ∈ Γ, won p ρ' ∨ Visits s.runs T H ρ' (s.head H p) → ρ' = ρ := by
          rw [ex_count, count, Finset.mul_sum]
          refine Finset.sum_le_sum fun ρ _ => ?_
          by_cases h : won p ρ
          · have rivals := (count_le_add fun _ h => h).trans (add_le_add (few p) (sparse _ (valid p ρ h).1.2))
            rw [ind_of h, mul_one]
            refine (pr_isolates W.θ_pos.le W.θ_le_one ρ ?_).trans (Law.pr_mono _ fun _ alone => ⟨h, alone⟩)
            linarith [mul_le_mul_of_nonneg_left rivals W.θ_pos.le, W.θ_mul_ν]
          · rw [ind_of_not h, mul_zero]; exact Law.pr_nonneg _ _
      _ ≤ _ := Law.ex_mono _ fun Γ => by
          rw [← ind_and]
          refine count_le_ind (fun ρ ρ' h h' => h'.2.2 ρ h.2.1 (.inl h.1)) fun ρ ⟨h, hρ, alone⟩ => ?_
          obtain ⟨recent, foreign, hit⟩ := valid p ρ h
          exact ⟨⟨recent, fun ρ' hρ' asks => foreign (alone ρ' hρ' (.inr asks.visits) ▸ asks)⟩, ρ, hρ, hit⟩
  -- It pays at most a fraction `θ` of all the stakes.
  have stakes : ((W.coalition S).ex fun Γ => ∑ p, (unif V).ex fun v => ind (∃ ρ ∈ Γ, target H ρ p v)) ≤
      W.θ * ((∑ ρ, ∑ p, count (target H ρ p)) / card V) := by
    simp only [Finset.sum_div, ← pr_unif_eq_count]
    rw [← ex_sum_mem W.θ_pos.le W.θ_le_one]
    exact Law.ex_mono _ fun Γ => (Finset.sum_le_sum fun p _ => (unif V).pr_exists_mem_le Γ (target H · p)).trans Finset.sum_comm.le
  exact le_of_mul_le_mul_left (by linarith [W.θ_mul_unit]) W.θ_pos

/-- Few recent edges are accidents within a run. Here the coalition bets on its own queries. -/
theorem few_ownAccidents : Usually W.z 1 fun H => s.Sparse H W.ν →
    count (s.OwnAccident H) ≤ 16 * (S * T ^ 2 / card V) + 2 * W.unit := by
  refine (s.reordered_bets W (bet := fun Γ H p v => ind (p.1 ∈ Γ ∧ s.SeenInRun H p v)) ?_ (fun _ _ _ _ => ind_nonneg _)
    fun _ _ _ _ => ind_le_one _).mono fun H bets sparse => ?_
  · intro Γ H H' p same
    have view : (s.runs p.1).view H' p.2 = (s.runs p.1).view H p.2 := (Exploration.inOrder_sameBefore.1 same).2
    refine funext fun v => ind_congr (and_congr_right fun _ => exists_congr fun i => and_congr_right fun le => ?_)
    exact or_congr (by rw [Strategy.query_eq view le]) (and_congr_right fun lt => by rw [Strategy.answer_eq view lt])
  -- Name each accident by its position in a run in which it is one.
  let accident (p : Pos S T) : Prop :=
    ¬s.Old H (s.head H p) ∧ ¬(s.runs p.1).Asks H p.2 (s.edge H p) ∧ s.SeenInRun H p (s.head H p)
  have named : count (s.OwnAccident H) ≤ count accident * 1 :=
    count_le_mul (r := fun p d => s.First H d ∧ s.edge H p = s.edge H d)
      (fun d ⟨recent, p, e, h⟩ => ⟨p, ⟨by rw [head, e]; exact recent.2, h⟩, recent.1, e⟩)
      fun p _ => count_le_one fun d d' h h' => h.1.eq h'.1 (h.2.symm.trans h'.2)
  -- The coalition wins there if that run is its only member to visit the vertex, for then the edge is new.
  have winnings : W.θ / 2 * count accident ≤
      (W.coalition S).ex fun Γ => (s.reordered Γ).winnings (fun H p v => ind (p.1 ∈ Γ ∧ s.SeenInRun H p v)) H := by
    simp only [Exploration.winnings, Law.ex_sum, count, Finset.mul_sum, ← ind_and, ex_ind]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases h : accident p
    · rw [ind_of h, mul_one]
      refine (pr_isolates W.θ_pos.le W.θ_le_one p.1 (rival := fun ρ => Visits s.runs T H ρ (s.head H p))
        (by linarith [mul_le_mul_of_nonneg_left (sparse _ h.1) W.θ_pos.le, W.θ_mul_ν])).trans
        (Law.pr_mono _ fun Γ ⟨inside, alone⟩ => ⟨fun p' lt same => ?_, inside, h.2.2⟩)
      have e : s.edge H p = s.edge H p' := (Model.sameEdge_function _ _ _).1 same
      rcases Exploration.inOrder_lt.1 lt with lt | ⟨run, lt⟩
      · by_cases inside' : p'.1 ∈ Γ
        · rw [alone _ inside' (Asks.visits ⟨p'.2, p'.2.2, e.symm⟩)] at lt
          exact lt_irrefl _ lt
        · have := p.1.2
          simp only [order, inside, inside', ite_true, ite_false] at lt
          omega
      · exact h.2.1 ⟨p'.2, lt, by rw [← run]; exact e.symm⟩
    · rw [ind_of_not h, mul_zero]; exact Law.pr_nonneg _ _
  -- Each of its `θ S T` queries bets on at most `2 T` vertices.
  have stakes : ((W.coalition S).ex fun Γ => ∑ p : Pos S T, (unif V).ex fun v => ind (p.1 ∈ Γ ∧ s.SeenInRun H p v)) ≤
      W.θ * (2 * (S * T ^ 2 / card V)) := by
    simp only [ind_and, Law.ex_const_mul, Law.ex_sum, Law.ex_mul_const, W.pr_mem]
    refine (Finset.sum_le_sum (g := fun _ => W.θ * (2 * T / card V)) fun p _ => ?_).trans (le_of_eq (by simp; ring))
    rw [ex_ind, pr_unif_eq_count]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) W.θ_pos.le
    exact (count_mono fun v ⟨i, le, seen⟩ => ⟨_, ⟨i, le.trans_lt p.2.2, rfl⟩, seen.imp_right (·.2)⟩).trans (s.count_visits H p.1)
  exact named.trans (le_of_mul_le_mul_left (by linarith [W.θ_mul_unit]) W.θ_pos)

end Setting
end ShortCollisions.Deletion
