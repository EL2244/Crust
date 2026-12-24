import ShortCollisions.Runs.Model
import ShortCollisions.Runs.Strategy
import ShortCollisions.Runs.Tails

/-!
# Sequences of queries, and bets on their answers

An exploration is an adaptive sequence of queries, such as several runs executed in some order. A gambler who bets on each new
answer, knowing only the earlier ones, wins little more than he stakes. This martingale form of Chernoff's bound is the source of
every count of accidents in the paper.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype

variable {Ω Q R V I J α : Type} [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V]

/-- One query at each position in `I`. They are made in the order of `rank`, and each depends only on earlier answers. -/
structure Exploration (M : Model Ω Q R V) (I : Type) where
  rank : I → ℕ
  rank_injective : rank.Injective
  query : Ω → I → Q
  adapted : ∀ F F' i, (∀ j, rank j < rank i → M.answer F' (query F j) = M.answer F (query F j)) → query F' i = query F i

namespace Exploration
variable {M : Model Ω Q R V} (E : Exploration M I)

/-- The answer at a position. -/
def answer (F : Ω) (i : I) : R := M.answer F (E.query F i)

/-- The two oracles give the same answers before position `i`. -/
def SameBefore (i : I) (F F' : Ω) : Prop := ∀ j, E.rank j < E.rank i → M.answer F' (E.query F j) = M.answer F (E.query F j)

/-- The two oracles give the same transcript. -/
def Same (F F' : Ω) : Prop := ∀ j, M.answer F' (E.query F j) = M.answer F (E.query F j)

/-- `f` is a function of the transcript. -/
def Determines {β : Sort*} (f : Ω → β) : Prop := ∀ F F', E.Same F F' → f F' = f F

/-- `f F i` is a function of the answers before position `i`. -/
def Predictable {β : Sort*} (f : Ω → I → β) : Prop := ∀ F F' i, E.SameBefore i F F' → f F' i = f F i

/-- The edge at position `i` has not been queried earlier. -/
def New (F : Ω) (i : I) : Prop := ∀ j, E.rank j < E.rank i → ¬M.SameEdge F (E.query F j) (E.query F i)

/-- The edge of `q` is queried at some position. -/
def Reveals (F : Ω) (q : Q) : Prop := ∃ i, M.SameEdge F (E.query F i) q

/-- `v` is the answer vertex of the first query to some edge. The other vertices are the roots. -/
def IsAnswer (F : Ω) (v : V) : Prop := ∃ i, E.New F i ∧ M.vertex (E.answer F i) = v

section
variable {E} {F F' F'' : Ω} {i j : I}

theorem SameBefore.mono (h : E.SameBefore i F F') (le : E.rank j ≤ E.rank i) : E.SameBefore j F F' :=
  fun k lt => h k (lt.trans_le le)

theorem SameBefore.query_eq (h : E.SameBefore i F F') (le : E.rank j ≤ E.rank i) : E.query F' j = E.query F j :=
  E.adapted F F' j (h.mono le)

theorem SameBefore.answer_eq (h : E.SameBefore i F F') (lt : E.rank j < E.rank i) : E.answer F' j = E.answer F j := by
  rw [answer, h.query_eq lt.le]; exact h j lt

theorem SameBefore.new_iff (h : E.SameBefore i F F') (le : E.rank j ≤ E.rank i) : E.New F' j ↔ E.New F j :=
  forall₂_congr fun k lt => by
    rw [h.query_eq le, h.query_eq (lt.le.trans le), Model.sameEdge_congr (h k (lt.trans_le le))]

theorem Same.before (h : E.Same F F') (i : I) : E.SameBefore i F F' := fun j _ => h j
theorem Same.query_eq (h : E.Same F F') (i : I) : E.query F' i = E.query F i := (h.before i).query_eq le_rfl
theorem Same.answer_eq (h : E.Same F F') (i : I) : E.answer F' i = E.answer F i := by rw [answer, h.query_eq]; exact h i
theorem Same.new_iff (h : E.Same F F') (i : I) : E.New F' i ↔ E.New F i := (h.before i).new_iff le_rfl

theorem Same.reveals_iff (h : E.Same F F') (q : Q) : E.Reveals F' q ↔ E.Reveals F q :=
  exists_congr fun i => by rw [h.query_eq, Model.sameEdge_congr (h i)]

theorem Same.of_reveals (h : E.Same F F') {q : Q} (known : E.Reveals F q) : M.answer F' q = M.answer F q :=
  known.elim fun i same => same.answer_eq (h i)

theorem same_equivalence (E : Exploration M I) : Equivalence E.Same where
  refl _ _ := rfl
  symm h i := by rw [h.query_eq, h i]
  trans h h' i := by rw [← h i, ← h.query_eq, h' i]

/-- An edge that is queried is queried for a first time. -/
theorem exists_new (E : Exploration M I) (F : Ω) (i : I) :
    ∃ j, E.rank j ≤ E.rank i ∧ E.New F j ∧ M.SameEdge F (E.query F j) (E.query F i) := by
  obtain ⟨j, first⟩ :=
    exists_minimalFor_of_wellFoundedLT (fun j => M.SameEdge F (E.query F j) (E.query F i)) E.rank ⟨i, .refl _ _⟩
  exact ⟨j, first.le (.refl _ _), fun _ lt same => first.not_lt (same.trans first.prop) lt, first.prop⟩

end

/-! ## Building explorations -/

theorem position_lt_iff {T a b : ℕ} (s t : Fin T) : a * T + s < b * T + t ↔ a < b ∨ a = b ∧ (s : ℕ) < t := by
  have hs := s.2
  have ht := t.2
  rcases lt_trichotomy a b with h | rfl | h
  · have := Nat.mul_le_mul_right T (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega
  · omega
  · have := Nat.mul_le_mul_right T (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega

variable (M) in
/-- Stateless runs of `T` queries each **can be executed in any order**. -/
def inOrder (runs : J → Strategy Q R α) (T : ℕ) (order : J → ℕ) (inj : order.Injective) : Exploration M (J × Fin T) where
  rank p := order p.1 * T + p.2
  rank_injective p p' e := by
    have h := (position_lt_iff (a := order p.1) (b := order p'.1) p.2 p'.2).not.1 (Nat.not_lt.2 e.ge)
    have h' := (position_lt_iff (a := order p'.1) (b := order p.1) p'.2 p.2).not.1 (Nat.not_lt.2 e.le)
    exact Prod.ext (inj (by omega)) (Fin.ext (by omega))
  query F p := (runs p.1).query (M.answer F) p.2
  adapted _ _ p h := Strategy.query_eq
    (Strategy.view_eq_iff.2 fun t lt => h (p.1, ⟨t, lt.trans p.2.2⟩) (Nat.add_lt_add_left lt _)) le_rfl

variable (M) in
/-- The runs in their natural order. -/
abbrev ofRuns {S : ℕ} (runs : Fin S → Strategy Q R α) (T : ℕ) : Exploration M (Fin S × Fin T) :=
  inOrder M runs T Fin.val Fin.val_injective

section
variable {runs : J → Strategy Q R α} {T : ℕ} {order : J → ℕ} {inj : order.Injective} {F F' : Ω} {p p' : J × Fin T}

@[simp] theorem inOrder_query : (inOrder M runs T order inj).query F p = (runs p.1).query (M.answer F) p.2 := rfl

theorem inOrder_lt : (inOrder M runs T order inj).rank p < (inOrder M runs T order inj).rank p' ↔
    order p.1 < order p'.1 ∨ p.1 = p'.1 ∧ (p.2 : ℕ) < p'.2 := by
  rw [← inj.eq_iff]; exact position_lt_iff _ _

theorem inOrder_same : (inOrder M runs T order inj).Same F F' ↔
    ∀ ρ, (runs ρ).view (M.answer F') T = (runs ρ).view (M.answer F) T := by
  simp only [Strategy.view_eq_iff]
  exact ⟨fun h ρ t lt => h (ρ, ⟨t, lt⟩), fun h p => h p.1 p.2 p.2.2⟩

theorem inOrder_sameBefore : (inOrder M runs T order inj).SameBefore p F F' ↔
    (∀ ρ, order ρ < order p.1 → (runs ρ).view (M.answer F') T = (runs ρ).view (M.answer F) T) ∧
      (runs p.1).view (M.answer F') p.2 = (runs p.1).view (M.answer F) p.2 := by
  simp only [Strategy.view_eq_iff, SameBefore, inOrder_lt, inOrder_query]
  refine ⟨fun h => ⟨fun ρ lt t ht => h (ρ, ⟨t, ht⟩) (.inl lt), fun t lt => h (p.1, ⟨t, lt.trans p.2.2⟩) (.inr ⟨rfl, lt⟩)⟩, ?_⟩
  rintro ⟨earlier, own⟩ j (lt | ⟨e, lt⟩)
  · exact earlier j.1 lt j.2 j.2.2
  · rw [e]; exact own j.2 lt

end

variable [Fintype I]

theorem rank_lt_sum (i : I) : E.rank i < ∑ j, E.rank j + 1 :=
  Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- One exploration, and then another that does not remember it. -/
def append (E' : Exploration M J) : Exploration M (I ⊕ J) where
  rank := Sum.elim E.rank fun j => (∑ i, E.rank i + 1) + E'.rank j
  rank_injective := by
    rintro (i | i) (j | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · rw [E.rank_injective e]
    · have := E.rank_lt_sum i; omega
    · have := E.rank_lt_sum j; omega
    · rw [E'.rank_injective (Nat.add_left_cancel e)]
  query F := Sum.elim (E.query F) (E'.query F)
  adapted := by
    rintro F F' (i | i) h
    · exact E.adapted F F' i fun j lt => h (.inl j) lt
    · exact E'.adapted F F' i fun j lt => h (.inr j) (Nat.add_lt_add_left lt _)

theorem append_lt (E' : Exploration M J) (i : I) (j : J) : (E.append E').rank (.inl i) < (E.append E').rank (.inr j) :=
  (E.rank_lt_sum i).trans_le (Nat.le_add_right _ _)

/-! ## Bets -/

/-- Lazy sampling at one position. -/
theorem ex_new_le (few : 2 * (M.excluded * card I) ≤ card R) (i : I) (g : Ω → R → ℝ) (nonneg : ∀ F r, 0 ≤ g F r)
    (known : ∀ F F', E.SameBefore i F F' → g F' = g F) :
    ((unif Ω).ex fun F => ind (E.New F i) * g F (E.answer F i)) ≤
      2 * (unif Ω).ex fun F => ind (E.New F i) * (unif R).ex (g F) := by
  classical
  simp only [← Law.ex_const_mul (unif R)]
  refine M.ex_fresh_le (fun F => (Finset.univ.filter fun j => E.rank j < E.rank i).image (E.query F)) (E.query · i)
    (fun F r => ind (E.New F i) * g F r) few (fun F => Finset.card_image_le.trans (Finset.card_le_univ _))
    (fun F r => mul_nonneg (ind_nonneg _) (nonneg F r)) (fun F F' h => ?_) ?_
  · have same : E.SameBefore i F F' := fun j lt => h _ (Finset.mem_image_of_mem _ (by simpa using lt))
    exact ⟨Finset.image_congr fun j hj => same.query_eq (le_of_lt (by simpa using hj)), same.query_eq le_rfl,
      by simp only [same.new_iff le_rfl, known F F' same]⟩
  · intro F r k hk same
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    rw [ind_of_not fun new : E.New F i => new j (by simpa using hj) same, zero_mul]

/-- The gambler wins `bet F i r` if the query at position `i` is new and its answer is `r`. -/
def winnings (bet : Ω → I → R → ℝ) (F : Ω) : ℝ := ∑ i, ind (E.New F i) * bet F i (E.answer F i)

/-- The fair price of those bets. -/
def stakes (bet : Ω → I → R → ℝ) (F : Ω) : ℝ := ∑ i, ind (E.New F i) * (unif R).ex (bet F i)

/-- **The betting lemma.** Winnings exceed four times the stakes by `z` with probability at most `exp (-z)`. -/
theorem betting (few : 2 * (M.excluded * card I) ≤ card R) {bet : Ω → I → R → ℝ} (predictable : E.Predictable bet)
    (nonneg : ∀ F i r, 0 ≤ bet F i r) (le_one : ∀ F i r, bet F i r ≤ 1) :
    ExpTail fun F => E.winnings bet F - 4 * E.stakes bet F := by
  classical
  let stake (F : Ω) (i : I) : ℝ := ind (E.New F i) * (unif R).ex (bet F i)
  let gain (F : Ω) (i : I) : ℝ := ind (E.New F i) * bet F i (E.answer F i) - 4 * stake F i
  suffices h : ∀ s : Finset I, ExpTail fun F => ∑ i ∈ s, gain F i from
    (h Finset.univ).mono fun F => by simp only [gain, Finset.sum_sub_distrib, ← Finset.mul_sum]; exact le_rfl
  intro s
  induction s using Finset.induction_on_max_value E.rank with
  | empty => simp [ExpTail]
  | insert i s fresh last ih =>
    have earlier (j) (hj : j ∈ s) : E.rank j < E.rank i := (last j hj).lt_of_ne fun e => fresh (E.rank_injective e ▸ hj)
    -- The capital after the last stake has been paid is known before the last answer.
    let capital (F : Ω) : ℝ := exp (∑ j ∈ s, gain F j - 4 * stake F i)
    have known (F F') (h : E.SameBefore i F F') : capital F' = capital F := by
      have same (j) (le : E.rank j ≤ E.rank i) : stake F' j = stake F j := by
        simp only [stake, h.new_iff le, predictable F F' j (h.mono le)]
      have : ∑ j ∈ s, gain F' j = ∑ j ∈ s, gain F j := Finset.sum_congr rfl fun j hj => by
        have lt := earlier j hj
        simp only [gain, same j lt.le, h.new_iff lt.le, predictable F F' j (h.mono lt.le), h.answer_eq lt]
      simp only [capital, this, same i le_rfl]
    have lazy := E.ex_new_le few i (fun F r => capital F * bet F i r) (fun F r => mul_nonneg (exp_pos _).le (nonneg F i r))
      fun F F' h => by simp only [known F F' h, predictable F F' i h]
    calc ((unif Ω).ex fun F => exp (∑ j ∈ insert i s, gain F j))
        ≤ (unif Ω).ex fun F => capital F + 2 * (ind (E.New F i) * (capital F * bet F i (E.answer F i))) :=
          Law.ex_mono _ fun F => by
            have h := exp_le_one_add_two_mul (mul_nonneg (ind_nonneg (E.New F i)) (nonneg F i (E.answer F i)))
              ((ind_mul_le _ (nonneg _ _ _)).trans (le_one _ _ _))
            have e : exp (∑ j ∈ insert i s, gain F j) = capital F * exp (ind (E.New F i) * bet F i (E.answer F i)) := by
              rw [Finset.sum_insert fresh, ← exp_add]; congr 1; simp only [gain]; ring
            rw [e]
            exact (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans (le_of_eq (by ring))
      _ ≤ (unif Ω).ex fun F => capital F + 4 * (ind (E.New F i) * (unif R).ex fun r => capital F * bet F i r) := by
          rw [Law.ex_add, Law.ex_add, Law.ex_const_mul, Law.ex_const_mul]; linarith
      _ ≤ (unif Ω).ex fun F => capital F * exp (4 * stake F i) := Law.ex_mono _ fun F =>
          le_trans (le_of_eq (by rw [Law.ex_const_mul]; simp only [stake]; ring))
            (mul_le_mul_of_nonneg_left (add_one_le_exp (4 * stake F i)) (exp_pos _).le)
      _ ≤ 1 := by simpa only [capital, ← exp_add, sub_add_cancel, ExpTail] using ih

theorem stakes_le {bet : Ω → I → R → ℝ} {F : Ω} {p : ℝ} (nonneg : ∀ i r, 0 ≤ bet F i r) (h : ∀ i, (unif R).ex (bet F i) ≤ p) :
    E.stakes bet F ≤ card I * p :=
  (Finset.sum_le_sum fun i _ => (ind_mul_le _ (Law.ex_nonneg _ _ (nonneg i))).trans (h i)).trans (by simp)

/-- Bets on sets: the number of new answers that land in a predictable set of density at most `p`. -/
theorem hits (few : 2 * (M.excluded * card I) ≤ card R) {target : Ω → I → R → Prop} (predictable : E.Predictable target) {p : ℝ}
    (rare : ∀ F i, (unif R).pr (target F i) ≤ p) :
    ExpTail fun F => (count fun i => E.New F i ∧ target F i (E.answer F i)) - 4 * (card I * p) := by
  refine (E.betting few (bet := fun F i r => ind (target F i r)) (fun F F' i h => by simp only [predictable F F' i h])
    (fun _ _ _ => ind_nonneg _) fun _ _ _ => ind_le_one _).mono fun F => ?_
  have := E.stakes_le (bet := fun F i r => ind (target F i r)) (fun _ _ => ind_nonneg _) (rare F)
  simp only [count, winnings, ind_and]
  linarith

end Exploration
end ShortCollisions
