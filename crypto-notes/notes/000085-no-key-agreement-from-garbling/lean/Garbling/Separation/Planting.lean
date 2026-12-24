import Garbling.Definitions.Attack
import Garbling.Definitions.BlackBox
import Garbling.Separation.Locality
import Garbling.Separation.Repetition
import Garbling.Separation.Sampling

/-!
# From an attack on average to an attack on most tables

The attacks compare Eve with Alice only on average over the table. We apply them to a repeated protocol in which Bob
also estimates how often the keys agree. On every table Alice's list of keys hardly falls short of this estimate, so
Eve's falls short on few tables. To attack one transcript, she plants it among others of her own.

The paper's advice is Eve's best coins for the table. Here it is their position in a short list that is fixed in
advance, so that the secrets of the parties may have any length.
-/

noncomputable section
namespace Garbling.Separation
open Cryptography Classical

variable {A B M K X : Type} {t w : ℕ}

theorem frequency_mem (E : Fin t → Prop) : 0 ≤ frequency E ∧ frequency E ≤ 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) t.cast_nonneg,
    div_le_one_of_le₀ ?_ t.cast_nonneg⟩
  exact (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num).trans (by simp)

/-- From `w²` samples, a probability is estimated with a mean error of at most `1 / w`. -/
theorem ex_abs_frequency_le (pos : 0 < w) (μ : Law X) (E : X → Prop) :
    ((μ.iid (Fin (w * w))).ex fun x => |frequency (fun i => E (x i)) - μ.pr E|) ≤ 1 / w :=
  ex_abs_mean_le pos μ (f := fun a => if E a then 1 else 0) fun _ => by split_ifs <;> norm_num

theorem ex_frequency (μ : Law X) (E : X → Fin t → Prop) :
    (μ.ex fun x => frequency (E x)) = (∑ i, μ.pr (E · i)) / t := by
  simp only [frequency]; rw [Law.ex_div_const, Law.ex_sum]; rfl

/-- By how much a list of keys agrees with Bob's less often than he expects. -/
def shortfall (k kB : (Fin t → K) × ℝ) : ℝ := min 1 (max 0 (kB.2 - frequency fun i => k.1 i = kB.1 i))

theorem shortfall_nonneg (k kB : (Fin t → K) × ℝ) : 0 ≤ shortfall k kB := le_min zero_le_one (le_max_left _ _)

variable {Q R : Type} (P : OracleProtocol Q R A B M K) (O : Q → R)

/-- On every table, Alice's list is accurate. -/
theorem alice_accurate (pos : 0 < w) :
    ((execution (repeated P (w * w)) O).ex fun o => shortfall o.2.1 o.2.2) ≤ 2 / w := by
  rw [ex_execution_repeated (Nat.mul_pos pos pos)]
  generalize execution P O = μ
  have close := ex_abs_frequency_le pos μ fun o => o.2.1 = o.2.2
  let off (runs : Fin (w * w) → List M × K × K) :=
    |frequency (fun i => (runs i).2.1 = (runs i).2.2) - μ.pr fun o => o.2.1 = o.2.2|
  calc _ ≤ (μ.iid _).ex fun runs => (μ.iid _).ex fun own => off own + off runs := by
        refine Law.ex_mono _ fun runs => Law.ex_mono _ fun own => (min_le_right _ _).trans (max_le (by positivity) ?_)
        exact le_trans (le_of_eq (by simp [combine])) (add_le_add (le_abs_self _) (neg_le_abs _))
    _ ≤ 1 / w + 1 / w := by simp only [Law.ex_add, Law.ex_const]; exact add_le_add close close
    _ = _ := by ring

/-- To attack one transcript, put it at position `i` among transcripts of one's own, and use an attack on the repeated
protocol. -/
def plant (eve : List (Fin t → M) → (Fin t → K) × ℝ) (i : Fin t) (others : Fin t → List M × K × K) (tr : List M) : K :=
  (eve (merge (Function.update (fun j => (others j).1) i tr))).1 i

/-- The planted attack finds the key as often as Alice does, up to the shortfall of the attack on the repeated
protocol. -/
theorem plant_success [NeZero t] (eve : List (Fin t → M) → (Fin t → K) × ℝ) :
    ((execution P O).pr fun o => o.2.1 = o.2.2) - (execution (repeated P t) O).ex (fun o => shortfall (eve o.1) o.2.2) ≤
      (unif (Fin t)).ex fun i => ((execution P O).iid _).ex fun others =>
        (execution P O).pr fun o => plant eve i others o.1 = o.2.2 := by
  have pos := NeZero.pos t
  rw [ex_execution_repeated pos]
  generalize execution P O = μ
  let found (runs : Fin t → List M × K × K) (i) : Prop := (eve (merge fun j => (runs j).1)).1 i = (runs i).2.2
  have planted : ((unif (Fin t)).ex fun i => (μ.iid _).ex fun others => μ.pr fun o => plant eve i others o.1 = o.2.2) =
      (μ.iid _).ex fun runs => frequency (found runs) := by
    rw [ex_frequency, ex_unif, Fintype.card_fin]
    refine congrArg (· / (t : ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Law.iid, Law.pr_pi_update _ i]
    refine Law.ex_congr _ fun others => μ.pr_congr fun o => ?_
    have : (fun j => (Function.update others i o j).1) = Function.update (fun j => (others j).1) i o.1 :=
      Function.comp_update Prod.fst others i o
    simp only [found, this, plant, Function.update_self]
  have estimate : (μ.pr fun o => o.2.1 = o.2.2) =
      (μ.iid (Fin t)).ex fun own => frequency fun i => (own i).2.1 = (own i).2.2 := by
    rw [ex_frequency, Finset.sum_congr rfl fun i _ => Law.pr_pi_apply (fun _ => μ) i fun o => o.2.1 = o.2.2]
    simp [pos.ne']
  have : ((μ.iid _).ex fun runs => (μ.iid (Fin t)).ex fun own =>
      (frequency fun i => (own i).2.1 = (own i).2.2) - frequency (found runs)) ≤
      (μ.iid _).ex fun runs => (μ.iid _).ex fun own => shortfall (eve (combine runs own).1) (combine runs own).2.2 :=
    Law.ex_mono _ fun runs => Law.ex_mono _ fun own =>
      le_min ((sub_le_self _ (frequency_mem _).1).trans (frequency_mem _).2) (le_max_right _ _)
  simp only [Law.ex_sub, Law.ex_const] at this
  rw [planted, estimate]
  linarith

/-- Eve can run any algorithm of the parties. -/
def asEve (alg : QueryAlg Query Answer X) : QueryAlg EveQuery Answer X := alg.subst fun q => .query (.ask q)

@[simp] theorem run_asEve (F : Format) (H : Table) (alg : QueryAlg Query Answer X) :
    (asEve alg).run (eveOracle F H) = alg.run (oracle F H) := QueryAlg.run_subst _ _

theorem asEve_cost {alg : QueryAlg Query Answer X} {n : ℕ} (h : alg.CostsAtMost Query.length n) :
    (asEve alg).CostsAtMost EveQuery.length n := h.subst fun _ => QueryAlg.costsAtMost_query.2 le_rfl

/-- Planting costs `t` runs of the protocol and one attack. -/
theorem exists_planting {P : OracleProtocol Query Answer A B M K} {n cost : ℕ} (cheap : Cheap P Query.length n)
    {alg : List (Fin t → M) → QueryAlg EveQuery Answer ((Fin t → K) × ℝ)}
    (algCost : ∀ tr, (alg tr).CostsAtMost EveQuery.length cost) (i : Fin t) {s : Fin t → A × B}
    (possible : ∀ j, s j ∈ (secrets P).support) (tr : List M) :
    ∃ planted : QueryAlg EveQuery Answer K, planted.CostsAtMost EveQuery.length (t * n + cost) ∧
      ∀ F H, planted.run (eveOracle F H) =
        plant (fun tr => (alg tr).run (eveOracle F H)) i (fun j => (play P (s j)).run (oracle F H)) tr := by
  have : Nonempty Answer := ⟨.error⟩
  choose run runCost same using fun j => exists_remembering (cheap _ (possible j))
  exact ⟨(asEve (tuple run)).bind fun others =>
    (alg (merge (Function.update (fun j => (others j).1) i tr))).map (·.1 i),
    (asEve_cost (costsAtMost_tuple runCost)).bind fun _ => (algCost _).map _, fun F H => by simp [plant, same]⟩

/-- An attack on the repeated protocol gives `w²` deterministic eavesdroppers for the protocol itself, and on most
tables one of them finds the key. -/
theorem exists_eavesdroppers {F : Format} {P : OracleProtocol Query Answer A B M K} {n cost : ℕ} {T : Law Table} {E}
    (pos : 0 < w) (cheap : Cheap P Query.length n) (eveCost : EveCost E cost)
    (close : Close (1 / w) (T.bind fun H => execution (repeated P (w * w)) (oracle F H))
      (T.bind (eavesdropping F (repeated P (w * w)) E))) :
    ∃ eve : Fin (w * w) → List M → QueryAlg EveQuery Answer K,
      (∀ j tr, (eve j tr).CostsAtMost EveQuery.length (w * w * n + cost)) ∧ ∀ gap > 0,
        (T.pr fun H => ∀ j, ¬FindsKey (execution P (oracle F H)) (fun tr => (eve j tr).run (eveOracle F H)) gap) ≤
          4 / w / gap := by
  have tpos := Nat.mul_pos pos pos
  have : NeZero (w * w) := ⟨tpos.ne'⟩
  let runs (H : Table) := execution (repeated P (w * w)) (oracle F H)
  -- Eve's list is accurate on average, also with her coins fixed.
  obtain ⟨alg, mem, fixed⟩ := exists_best_coins (T.bind fun H => (runs H).map (H, ·)) (·.2.1) E
    fun p alg => shortfall (alg.run (eveOracle F p.1)) p.2.2.2
  let short (H : Table) := (runs H).ex fun o => shortfall ((alg o.1).run (eveOracle F H)) o.2.2
  have accurate : T.ex short ≤ 3 / w := by
    have near := (abs_le.1 (close.abs_ex_sub_le (φ := fun o => shortfall o.2.1 o.2.2) (fun _ => shortfall_nonneg _ _)
      fun _ => min_le_left _ _)).1
    have alice := T.ex_le_const fun H => alice_accurate P (oracle F H) pos
    rw [Law.ex_bind] at near
    refine le_trans (b := (T.bind (eavesdropping F (repeated P (w * w)) E)).ex fun o => shortfall o.2.1 o.2.2) fixed ?_
    linarith [show 3 / (w : ℝ) = 2 / w + 1 / w by ring]
  -- The remaining coins are the position and the secrets of the other runs.
  let eve (c : Fin (w * w) × (Fin (w * w) → A × B)) (H : Table) :=
    plant (fun tr => (alg tr).run (eveOracle F H)) c.1 fun j => (play P (c.2 j)).run (oracle F H)
  let coins := (unif (Fin (w * w))).prod ((secrets P).iid (Fin (w * w)))
  let success (H c) := (execution P (oracle F H)).pr fun o => eve c H o.1 = o.2.2
  obtain ⟨list, possible, typical⟩ := exists_coin_list pos T coins (f := success)
    fun _ _ => ⟨Law.pr_nonneg _ _, Law.pr_le_one _ _⟩
  choose planted plantedCost same using fun j => exists_planting cheap (fun tr => eveCost tr _ (mem tr)) (list j).1
    (Law.mem_support_pi.1 (Law.mem_support_prod.1 (possible j)).2)
  refine ⟨planted, plantedCost, fun gap gpos => ?_⟩
  simp only [same]
  let off (H : Table) := |(∑ j, success H (list j)) / (w * w : ℕ) - coins.ex (success H)|
  calc _ ≤ T.pr fun H => gap ≤ short H + off H := T.pr_mono fun H fails => by
        have good : ((execution P (oracle F H)).pr fun o => o.2.1 = o.2.2) - short H ≤ coins.ex (success H) := by
          refine (plant_success P _ fun tr => (alg tr).run (eveOracle F H)).trans
            (le_of_eq (Law.ex_congr _ fun i => ?_))
          conv_lhs => arg 1; rw [execution_eq, Law.iid, Law.pi_map]
          rfl
        have bad : (∑ j, success H (list j)) / (w * w : ℕ) ≤
            ((execution P (oracle F H)).pr fun o => o.2.1 = o.2.2) - gap := by
          rw [div_le_iff₀' (by exact_mod_cast tpos)]
          exact (Finset.sum_le_sum (g := fun _ => ((execution P (oracle F H)).pr fun o => o.2.1 = o.2.2) - gap)
            fun j _ => (not_le.1 (fails j)).le).trans (by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        have : _ ≤ off H := neg_le_abs _
        linarith
    _ ≤ (T.ex fun H => short H + off H) / gap :=
        T.pr_ge_le (fun H => add_nonneg (Law.ex_nonneg _ _ fun _ => shortfall_nonneg _ _) (abs_nonneg _)) gpos
    _ ≤ _ := div_le_div_of_nonneg_right
        (by rw [Law.ex_add]; exact (add_le_add accurate typical).trans (le_of_eq (by ring))) gpos.le

end Garbling.Separation
