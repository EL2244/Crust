import Shared.Probability.Basic
import Shared.Probability.Independence

/-! # The forest bound (Lemma 9.3)

A collision is an equation `f u - f u' = c` on one table `f`, and we draw it as an edge from `u` to `u'`. The equations of a forest
are independent, so each of them costs a factor `q`, the number of words. The edges may depend on tables that are revealed earlier. -/

noncomputable section
namespace FeistelBeyondBirthday
open Finset Function

variable {κ ι U G : Type}

/-- Equations on the tables of a key, with names in `κ`. The equation `e` says that in the table `round e`, the entries `src` and `tgt`
differ by `rhs`. -/
structure Equations (κ ι U G : Type) where
  round : κ → ι
  src : (ι → U → G) → κ → U
  tgt : (ι → U → G) → κ → U
  rhs : (ι → U → G) → κ → G

namespace Equations
variable (Q : Equations κ ι U G) (key : ι → U → G)

def Holds [Sub G] (e : κ) : Prop := key (Q.round e) (Q.src key e) - key (Q.round e) (Q.tgt key e) = Q.rhs key e

/-- The edges in `F` can be listed so that each begins at a new vertex. -/
def IsForest (F : Finset κ) : Prop :=
  ∃ order : κ → ℕ, ∀ e ∈ F, ∀ e' ∈ F, Q.round e' = Q.round e → order e' ≤ order e →
    Q.tgt key e' ≠ Q.src key e ∧ (Q.src key e' = Q.src key e → e' = e)

/-- The graphs of `E` have total rank at least `ρ`. -/
def HasRank (E : Finset κ) (ρ : ℕ) : Prop := ∃ F ⊆ E, Q.IsForest key F ∧ ρ ≤ #F

/-- If table `i` is revealed at `time i`, the equation `e` is known before its own table. The tables of time 0 are known from the
start. -/
def Adapted (time : ι → ℕ) (e : κ) : Prop :=
  0 < time (Q.round e) ∧ DependsOn (fun key => (Q.src key e, Q.tgt key e, Q.rhs key e)) {i | time i < time (Q.round e)}

/-- Each graph of `E` has at most `D` vertices. -/
def Narrow (E : Finset κ) (D : ℕ) : Prop :=
  ∀ key i, ∃ S : Finset U, #S ≤ D ∧ ∀ e ∈ E, Q.round e = i → Q.src key e ∈ S ∧ Q.tgt key e ∈ S

variable {Q key} {E : Finset κ}

theorem HasRank.mono {E' : Finset κ} {ρ ρ' : ℕ} (h : Q.HasRank key E ρ) (hE : E ⊆ E') (hρ : ρ' ≤ ρ) : Q.HasRank key E' ρ' :=
  let ⟨F, hF, forest, large⟩ := h
  ⟨F, hF.trans hE, forest, hρ.trans large⟩

/-- Let the edges in `E` have distinct sources and no loops. Only an edge whose source is also a target can lie on a cycle. If `C`
contains all such edges, then leaving out half of `C` breaks every cycle. -/
theorem hasRank_of_distinct_sources [Finite U] (C : Finset κ) (noLoop : ∀ e ∈ E, Q.tgt key e ≠ Q.src key e)
    (distinct : ∀ e ∈ E, ∀ e' ∈ E, Q.round e' = Q.round e → Q.src key e' = Q.src key e → e' = e)
    (hC : ∀ e ∈ E, ∀ e' ∈ E, Q.round e' = Q.round e → Q.tgt key e' = Q.src key e → e ∈ C) :
    Q.HasRank key E (#E - #C / 2) := by
  classical
  have := Fintype.ofFinite U
  -- Number the vertices, and leave out the edges of `C` that go up. Either this numbering or its reverse leaves out at most half.
  let up (height : U ≃ Fin (Fintype.card U)) := {e ∈ C | height (Q.src key e) < height (Q.tgt key e)}
  have forest (height) : Q.HasRank key E (#E - #(up height)) := by
    refine ⟨E \ up height, sdiff_subset, ⟨fun e => if e ∈ C then height (Q.src key e) else Fintype.card U, ?_⟩,
      le_card_sdiff _ _⟩
    intro e he e' he' same le
    rw [mem_sdiff] at he he'
    refine ⟨fun eq => ?_, distinct e he.1 e' he'.1 same⟩
    have ne := height.injective.ne (noLoop e' he'.1)
    have down := he'.2
    simp only [hC e he.1 e' he'.1 same eq, ite_true, ← eq, up, mem_filter] at le down
    split_ifs at le with h
    · exact down ⟨h, lt_of_le_of_ne le ne.symm⟩
    · exact (Fin.is_lt _).not_ge le
  let height := Fintype.equivFin U
  have half : #(up height) + #(up (height.trans Fin.revPerm)) ≤ #C := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun e _ h => by simpa using h.le)]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  rcases le_total #(up height) #(up (height.trans Fin.revPerm)) with h | h
  · exact (forest height).mono subset_rfl (by omega)
  · exact (forest (height.trans Fin.revPerm)).mono subset_rfl (by omega)

/-! ## One table -/

variable [Fintype U] [AddCommGroup G] [Fintype G]

/-- A uniform table satisfies the equations of a forest with probability `q⁻¹` each. -/
theorem IsForest.pr_le {F : Finset κ} (forest : Q.IsForest key F) {i : ι} (hi : ∀ e ∈ F, Q.round e = i) :
    ((unif (U → G)).pr fun f => ∀ e ∈ F, f (Q.src key e) - f (Q.tgt key e) = Q.rhs key e) ≤
      1 / (Fintype.card G : ℝ) ^ #F := by
  classical
  obtain ⟨order, new⟩ := forest
  induction F using Finset.induction_on_max_value order with
  | empty => simp
  | insert a F ha last ih =>
    have ih := ih (fun e he => hi e (mem_insert_of_mem he))
      fun e he e' he' => new e (mem_insert_of_mem he) e' (mem_insert_of_mem he')
    have self := mem_insert_self a F
    have unread (e) (he : e ∈ F) : Q.tgt key e ≠ Q.src key a ∧ Q.src key e ≠ Q.src key a :=
      (new a self e (mem_insert_of_mem he) ((hi e (mem_insert_of_mem he)).trans (hi a self).symm) (last e he)).imp_right
        fun h => mt h (ne_of_mem_of_not_mem he ha)
    rw [card_insert_of_notMem ha, pow_succ, ← div_div]
    refine le_trans ?_ (div_le_div_of_nonneg_right ih (by positivity))
    rw [unif_fun, Law.pr_pi_update _ (Q.src key a), Law.pr_eq, ← Law.ex_div_const]
    refine Law.ex_mono _ fun f => ?_
    have split (y : G) (h : ∀ e ∈ insert a F,
        update f (Q.src key a) y (Q.src key e) - update f (Q.src key a) y (Q.tgt key e) = Q.rhs key e) :
        y = Q.rhs key a + f (Q.tgt key a) ∧ ∀ e ∈ F, f (Q.src key e) - f (Q.tgt key e) = Q.rhs key e :=
      ⟨by simpa [(new a self a self rfl le_rfl).1, sub_eq_iff_eq_add] using h a self,
        fun e he => by simpa [unread e he] using h e (mem_insert_of_mem he)⟩
    split_ifs with h
    · exact (Law.pr_mono _ fun y hy => (split y hy).1).trans (pr_unif_eq _).le
    · rw [Law.pr_eq_zero _ fun y hy => h (split y hy).2, zero_div]

variable (Q key)

open Classical in
/-- The rank of the graph of `E` at round `i`. -/
def rankAt (E : Finset κ) (i : ι) : ℕ := Nat.findGreatest (Q.HasRank key {e ∈ E | Q.round e = i}) #E

open Classical in
/-- The payout of a fair bet that table `i` satisfies its equations in `E`. -/
def payout (E : Finset κ) (i : ι) : ℝ :=
  if ∀ e ∈ E, Q.round e = i → Q.Holds key e then (Fintype.card G : ℝ) ^ Q.rankAt key E i else 0

variable {Q key} {time : ι → ℕ} {key' : ι → U → G} {i : ι}

omit [Fintype U] in
theorem payout_nonneg : 0 ≤ Q.payout key E i := by unfold payout; split_ifs <;> positivity

omit [Fintype U] [AddCommGroup G] [Fintype G] in
theorem rankAt_congr (adapted : ∀ e ∈ E, Q.Adapted time e) (same : ∀ j, time j < time i → key j = key' j) :
    Q.rankAt key E i = Q.rankAt key' E i := by
  classical
  refine congrArg (fun P => @Nat.findGreatest P (Classical.decPred P) #E) (funext fun ρ => propext ?_)
  refine exists_congr fun F => and_congr_right fun hF => and_congr_left' (exists_congr fun order => ?_)
  have eq (e) (he : e ∈ F) := (adapted e (mem_filter.1 (hF he)).1).2 (x := key) (y := key') ((mem_filter.1 (hF he)).2 ▸ same)
  simp only [Prod.mk.injEq] at eq
  exact forall₂_congr fun e he => forall₂_congr fun e' he' => by rw [(eq e he).1, (eq e' he').1, (eq e' he').2.1]

omit [Fintype U] in
theorem payout_congr (adapted : ∀ e ∈ E, Q.Adapted time e) (same : ∀ j, time j < time i → key' j = key j)
    [Decidable (∀ e ∈ E, Q.round e = i → key' i (Q.src key e) - key' i (Q.tgt key e) = Q.rhs key e)] :
    Q.payout key' E i = if ∀ e ∈ E, Q.round e = i → key' i (Q.src key e) - key' i (Q.tgt key e) = Q.rhs key e
      then (Fintype.card G : ℝ) ^ Q.rankAt key E i else 0 := by
  rw [payout, rankAt_congr adapted same]
  congr! 4 with e he hi
  have eq := (adapted e he).2 (x := key') (y := key) (hi ▸ same)
  simp only [Prod.mk.injEq] at eq
  simp only [Holds, eq, hi]

theorem ex_payout_le [DecidableEq ι] {table : Law (U → G)} {D : ℕ} (indep : table.KWiseUniform D)
    (adapted : ∀ e ∈ E, Q.Adapted time e) (narrow : Q.Narrow E D) : (table.ex fun f => Q.payout (update key i f) E i) ≤ 1 := by
  obtain ⟨S, hS, inS⟩ := narrow key i
  obtain ⟨F, hF, forest, large⟩ : ∃ F : Finset κ, (∀ e ∈ F, e ∈ E ∧ Q.round e = i) ∧ Q.IsForest key F ∧ Q.rankAt key E i ≤ #F := by
    obtain ⟨F, hF, h⟩ := @Nat.findGreatest_spec 0 (Q.HasRank key (@Finset.filter _ (Q.round · = i) (Classical.decPred _) E))
      (Classical.decPred _) #E (Nat.zero_le _) ⟨∅, empty_subset _, ⟨0, by simp⟩, le_rfl⟩
    exact ⟨F, fun e he => by simpa using hF he, h⟩
  classical
  have uniform := congrArg (Law.pr · id) (indep.map_eq_law hS
    (f := fun f => ∀ e ∈ F, f (Q.src key e) - f (Q.tgt key e) = Q.rhs key e) fun f f' h =>
      propext (forall₂_congr fun e he => by
        have := inS e (hF e he).1 (hF e he).2
        rw [h _ this.1, h _ this.2]))
  rw [table.ex_congr fun f => payout_congr adapted (key := key) fun j hj => update_of_ne (by rintro rfl; omega) f key,
    Law.ex_ite, mul_zero, add_zero]
  calc _ ≤ 1 / (Fintype.card G : ℝ) ^ #F * (Fintype.card G : ℝ) ^ #F :=
        mul_le_mul ((table.pr_mono fun f h e he => by simpa using h e (hF e he).1 (hF e he).2).trans
          (uniform.le.trans (forest.pr_le fun e he => (hF e he).2)))
          (pow_le_pow_right₀ (Nat.one_le_cast.2 Fintype.card_pos) large) (by positivity) (by positivity)
    _ = 1 := by simp

/-! ## All the tables -/

variable [Fintype ι] {tables : ι → Law (U → G)} {D ρ : ℕ}

/-- Betting on each table in turn does not increase the expected stake. -/
theorem ex_prod_payout_le (indep : ∀ i, (tables i).KWiseUniform D) (adapted : ∀ e ∈ E, Q.Adapted time e) (narrow : Q.Narrow E D)
    {stake : (ι → U → G) → ℝ} (nonneg : ∀ key, 0 ≤ stake key) (known : DependsOn stake {i | time i = 0})
    (I : Finset ι) (hI : ∀ i ∈ I, 0 < time i) :
    ((Law.pi tables).ex fun key => stake key * ∏ i ∈ I, Q.payout key E i) ≤ (Law.pi tables).ex stake := by
  classical
  induction I using Finset.induction_on_max_value time with
  | empty => simp
  | insert a I ha last ih =>
    refine le_trans ?_ (ih fun i hi => hI i (mem_insert_of_mem hi))
    rw [Law.ex_pi_update _ a]
    refine Law.ex_mono _ fun key => ?_
    have pos := hI a (mem_insert_self a I)
    have split (f) : stake (update key a f) * ∏ i ∈ insert a I, Q.payout (update key a f) E i =
        (stake key * ∏ i ∈ I, Q.payout key E i) * Q.payout (update key a f) E a := by
      rw [prod_insert ha, known (y := key) fun i (hi : time i = 0) => update_of_ne (by rintro rfl; omega) .., mul_assoc, mul_comm (Q.payout _ E a)]
      congr 2
      refine prod_congr rfl fun i hi => ?_
      have := last i hi
      rw [payout_congr adapted (key := key) fun j hj => update_of_ne (by rintro rfl; omega) ..,
        payout_congr adapted (key := key) fun _ _ => rfl, update_of_ne (ne_of_mem_of_not_mem hi ha)]
    simp only [split, Law.ex_const_mul]
    exact mul_le_of_le_one_right (mul_nonneg (nonneg key) (prod_nonneg fun _ _ => payout_nonneg))
      (ex_payout_le (indep a) adapted narrow)

omit [Fintype U] [Fintype ι] in
theorem pow_le_prod_payout [DecidableEq ι] (holds : ∀ e ∈ E, Q.Holds key e) (rank : Q.HasRank key E ρ) :
    (Fintype.card G : ℝ) ^ ρ ≤ ∏ i ∈ E.image Q.round, Q.payout key E i := by
  obtain ⟨F, hF, ⟨order, new⟩, large⟩ := rank
  have wins (i) : Q.payout key E i = (Fintype.card G : ℝ) ^ Q.rankAt key E i := ite_eq_left fun e he _ => holds e he
  simp only [wins, prod_pow_eq_pow_sum]
  refine pow_le_pow_right₀ (Nat.one_le_cast.2 Fintype.card_pos) (large.trans ?_)
  rw [card_eq_sum_card_fiberwise (f := Q.round) (t := E.image Q.round) fun e he => mem_image_of_mem _ (hF he)]
  refine sum_le_sum fun i _ => @Nat.le_findGreatest _ _ (Classical.decPred _) _ (card_le_card ((filter_subset _ _).trans hF)) ?_
  exact ⟨{e ∈ F | Q.round e = i}, fun e he => by simpa using (mem_filter.1 he).imp_left (hF ·),
    ⟨order, fun e he e' he' => new e (mem_filter.1 he).1 e' (mem_filter.1 he').1⟩, le_rfl⟩

variable (Q time) (families : (ι → U → G) → Finset (Finset κ)) {M : ℝ}

/-- **The forest bound.** Let the tables that are known from the start determine at most `M` families of equations. The probability
that one of these families holds and has rank `ρ` is at most `M / q ^ ρ`. -/
theorem forest_bound (indep : ∀ i, (tables i).KWiseUniform D) (known : DependsOn families {i | time i = 0})
    (adapted : ∀ key, ∀ E ∈ families key, ∀ e ∈ E, Q.Adapted time e) (narrow : ∀ key, ∀ E ∈ families key, Q.Narrow E D)
    (few : ∀ key, #(families key) ≤ M) :
    ((Law.pi tables).pr fun key => ∃ E ∈ families key, (∀ e ∈ E, Q.Holds key e) ∧ Q.HasRank key E ρ) ≤
      M / (Fintype.card G : ℝ) ^ ρ := by
  classical
  have pos : 0 < (Fintype.card G : ℝ) ^ ρ := pow_pos (Nat.cast_pos.2 Fintype.card_pos) ρ
  have one (E) (hE : E ∈ univ.biUnion families) :
      ((Law.pi tables).pr fun key => E ∈ families key ∧ (∀ e ∈ E, Q.Holds key e) ∧ Q.HasRank key E ρ) ≤
        ((Law.pi tables).pr fun key => E ∈ families key) / (Fintype.card G : ℝ) ^ ρ := by
    obtain ⟨key₀, -, h₀⟩ := mem_biUnion.1 hE
    rw [le_div_iff₀ pos, Law.pr_eq, Law.pr_eq, ← Law.ex_mul_const]
    refine le_trans (Law.ex_mono _ fun key => ?_) (ex_prod_payout_le indep (adapted _ _ h₀) (narrow _ _ h₀)
      (fun _ => by split_ifs <;> norm_num) (fun key key' h => by simp only [known h]) (E.image Q.round)
      (forall_mem_image.2 fun e he => (adapted _ _ h₀ e he).1))
    by_cases h : E ∈ families key ∧ (∀ e ∈ E, Q.Holds key e) ∧ Q.HasRank key E ρ
    · rw [ite_eq_left h, ite_eq_left h.1, one_mul, one_mul]
      exact pow_le_prod_payout h.2.1 h.2.2
    · rw [ite_eq_right h, zero_mul]
      exact mul_nonneg (by split_ifs <;> norm_num) (prod_nonneg fun _ _ => payout_nonneg)
  refine le_trans (Law.pr_mono _ fun key ⟨E, h⟩ => ⟨E, mem_biUnion.2 ⟨key, mem_univ _, h.1⟩, h⟩)
    ((Law.pr_exists_mem_le _ _ _).trans ((sum_le_sum one).trans ?_))
  rw [← sum_div, ← Law.ex_card_filter]
  gcongr
  exact Law.ex_le_const _ fun key => (Nat.cast_le.2 (card_le_card fun E hE => (mem_filter.1 hE).2)).trans (few key)

end Equations

end FeistelBeyondBirthday
