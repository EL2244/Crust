import OneKey.ThreeRounds.Compression
import OneKey.ThreeRounds.Survival
import OneKey.ThreeRounds.Regime
import OneKey.Words

/-!
# Chains of length three with bounded degrees

Sample both ends of the chains, so thinly that a middle entry is seldom left with two. A query is a hit if the entry that it
reveals joins two sampled ends. Two sampled ends and a query determine a key, and with it one answer, so there are few
predictions. Compression then shows that there were few chains.
-/

noncomputable section
namespace OneKey.ThreeRounds
open Cryptography Equiv Finset Real

variable {ι K X α : Type} [DecidableEq ι] [DecidableEq X]

/-- The distinguisher `D` makes at most `q` queries to each permutation of a set with `2 ^ n` elements. -/
structure Setting [Fintype X] (n q : ℕ) (D : QueryAlg (ι × Bool × X) X α) : Prop extends Regime n q where
  card : Fintype.card X = 2 ^ n
  within : Within D fun _ => q

/-- In a family of chains `k ∈ F`, the number that share the entry `e k` with chain `k`. -/
def degree (F : Finset K) (e : K → X × X) (k : K) : ℕ := #{k' ∈ F | e k' = e k}

theorem degree_mono {F F' : Finset K} (sub : F ⊆ F') (e : K → X × X) (k : K) : (degree F e k : ℝ) ≤ degree F' e k :=
  Nat.cast_le.2 (card_le_card (filter_subset_filter _ sub))

/-- One query reveals one entry, so it completes no more chains than a degree allows. -/
theorem card_revealed_le {F G : Finset K} {e : K → X × X} {d : ℝ} {s : Step ι X} {σ : Letter ι} (hd : 0 ≤ d)
    (bounded : ∀ k ∈ F, degree F e k ≤ d) (sub : G ⊆ F) (new : ∀ k ∈ G, e k ∈ table [s] σ) : #G ≤ d := by
  obtain rfl | ⟨k, hk⟩ := G.eq_empty_or_nonempty
  · simpa using hd
  · exact le_trans (Nat.cast_le.2 (card_le_card fun k' hk' =>
      mem_filter.2 ⟨sub hk', eq_of_mem_table_single (new k' hk') (new k hk)⟩)) (bounded k (sub hk))

omit [DecidableEq ι] [DecidableEq X] in
/-- If every step is a hit with probability `c` for each chain that it completes, then the hits count the chains. -/
theorem le_ex_hits [DecidableEq K] {Z : Type} (μ : Law Z) (Y : Z → Rule ι X) {c : ℝ} (hc : 0 ≤ c)
    (complete : History ι X → Finset K) (start : complete [] = ∅) (h : History ι X)
    (step : ∀ s past, s :: past ⊆ h → c * #(complete (s :: past) \ complete past) ≤ μ.pr fun z => Y z past s) :
    c * #(complete h) ≤ μ.ex fun z => hits (Y z) h := by
  induction h with
  | nil => simp [start, hits, sumAlong]
  | cons s past ih =>
    rw [ex_hits_cons]
    refine le_trans ?_ (add_le_add (step s past (List.Subset.refl _))
      (ih fun s' past' sub => step s' past' (List.subset_cons_of_subset _ sub)))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card_sdiff_add_card) hc

theorem Regime.cost_le {n q : ℕ} (R : Regime n q) {p a : ℝ} (hp : 0 ≤ p) (ha : a ≤ q) :
    cost (2 ^ n) p (log (2 ^ n / q)) a ≤ p * (q * entryCost n q) := by
  have pos : (0 : ℝ) < q := by linarith [R.le_q]
  have large := R.le_entryCost
  rw [entryCost] at large ⊢
  rw [cost, exp_neg, exp_log (by positivity), inv_div, mul_div_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hp

variable [Fintype K] {ψ ψ' : K → Perm X}

/-- With multiplicity 1, one link determines the key. -/
theorem key_eq (hψ : Multiplicity ψ 1) {k k' : K} {x : X} (h : ψ k x = ψ k' x) : k = k' :=
  card_le_one.1 (hψ x (ψ k' x)) k (by simpa using h) k' (by simp)

theorem card_le_card_mul_card (hψ : Multiplicity ψ 1) (χ : K → Perm X) {x : X} {S T Y : Finset X}
    (h : ∀ y ∈ Y, ∃ k, ψ k x ∈ S ∧ χ k y ∈ T) : #Y ≤ #S * #T :=
  calc #Y ≤ #(({k | ψ k x ∈ S} : Finset K) ×ˢ T) :=
        card_le_card_of_surjOn (fun a => (χ a.1).symm a.2) fun y hy => (h y hy).elim fun k hk =>
          ⟨(k, χ k y), by simpa using hk, by simp⟩
    _ ≤ _ := (card_product _ _).trans_le (Nat.mul_le_mul_right _
        (card_le_card_of_injOn (ψ · x) (fun k hk => by simpa using hk) fun _ _ _ _ => key_eq hψ))

/-- The step reveals an entry of `σ` that joins the two samples under some key. -/
def Joins (σ : Letter ι) (ψ ψ' : K → Perm X) (z : Finset X × Finset X) : Rule ι X := fun _ s =>
  ∃ k, ∃ e ∈ table [s] σ, (ψ k).symm e.1 ∈ z.1 ∧ ψ' k e.2 ∈ z.2

variable [Fintype X] {σ : Letter ι}

theorem predictions_joins_le (hψ : Multiplicity ψ 1) (hψ' : Multiplicity ψ' 1) (z : Finset X × Finset X) (h : History ι X) :
    predictions (Joins σ ψ ψ' z) h ≤ used h σ.1 * (#z.1 * #z.2) := by
  induction h with
  | nil => simp [predictions, sumAlong, used]
  | cons s past ih =>
    have each : #(predicted (Joins σ ψ ψ' z) past s) ≤ (if s.letter.1 = σ.1 then 1 else 0) * (#z.1 * #z.2) := by
      split_ifs with same
      · rw [one_mul]
        obtain eq | eq := Letter.fst_eq_iff.1 same
        · refine card_le_card_mul_card hψ.symm ψ' (x := s.query) fun y hy => ?_
          simpa [mem_predicted, Joins, mem_table_single, eq, σ.inv_ne.symm] using hy
        · refine (card_le_card_mul_card hψ' (fun k => (ψ k).symm) (x := s.query) fun y hy => ?_).trans_eq (mul_comm _ _)
          simpa [mem_predicted, Joins, mem_table_single, eq, σ.inv_ne, and_comm (a := _ ∈ z.1)] using hy
      · rw [zero_mul, Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
        intro y hy
        obtain ⟨-, e, he, -⟩ := mem_predicted.1 hy
        exact same (fst_eq_of_mem_table_single he :)
    rw [used_cons, Nat.cast_add, add_mul, add_comm]
    exact add_le_add ((Nat.cast_le.2 each).trans_eq (by simp)) ih

variable [DecidableEq K]

/-- Sampling at rates `p p' = 1 / 6d` leaves five sixths of the expected hits, if the degrees are at most `2d`. -/
theorem le_ex_hits_joins (hψ : Multiplicity ψ 1) (hψ' : Multiplicity ψ' 1) {p p' d : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (h0' : 0 ≤ p') (h1' : p' ≤ 1) (hd : 0 ≤ d) (rate : 6 * d * (p * p') = 1) {h : History ι X} {V U : Finset X}
    {F : Finset K} {e : K → X × X} (chain : ∀ k ∈ F, e k ∈ table h σ ∧ (ψ k).symm (e k).1 ∈ V ∧ ψ' k (e k).2 ∈ U)
    (bounded : ∀ k ∈ F, degree F e k ≤ 2 * d) :
    5 / 6 * (p * p') * #F ≤ ((sample p V).prod (sample p' U)).ex fun z => hits (Joins σ ψ ψ' z) h := by
  rw [← filter_true_of_mem fun k hk => (chain k hk).1]
  refine le_ex_hits _ _ (by positivity) (fun h => {k ∈ F | e k ∈ table h σ}) (by simp) h fun s past _ => ?_
  set G := {k ∈ F | e k ∈ table (s :: past) σ} \ {k ∈ F | e k ∈ table past σ}
  have sub : G ⊆ F := sdiff_subset.trans (filter_subset _ _)
  have new (k : K) (hk : k ∈ G) : e k ∈ table [s] σ := by
    simp only [G, mem_sdiff, mem_filter, mem_table_cons (past := past)] at hk
    tauto
  have same {k k' : K} (hk : k ∈ G) (hk' : k' ∈ G) : e k = e k' := eq_of_mem_table_single (new k hk) (new k' hk')
  have few := mul_le_mul_of_nonneg_right (card_revealed_le (by linarith) bounded sub new) (mul_nonneg h0 h0')
  have survives := pr_some_survives h0 h1 h0' h1' (G := G) (c := 0) (fun k hk => (chain k (sub hk)).2.1)
    (fun k hk => (chain k (sub hk)).2.2) (fun k hk k' hk' eq => key_eq hψ.symm (eq.trans (by rw [same hk hk'])))
    fun k hk => card_le_one.2 fun a ha b hb => by
      rw [mem_filter] at ha hb
      exact key_eq hψ' (ha.2.trans (by rw [← hb.2, same ha.1 hb.1]))
  refine le_trans ?_ (survives.trans (Law.pr_mono _ fun z ⟨k, hk, ends⟩ => ⟨k, e k, new k hk, ends⟩))
  have nonneg : 0 ≤ #G * (p * p') := by positivity
  rw [Nat.cast_zero]
  nlinarith

variable [Fintype ι]

/-- **Chains of length three.** The chains `k ∈ F` lead from `V` through the known entry `e k` of `σ` to `U`, and at most
`2d` of them share an entry. All of this may be chosen with hindsight. Then `F` is not much larger than `d |U|`. -/
theorem few_triples {n q : ℕ} {D : QueryAlg (ι × Bool × X) X α} (S : Setting n q D) (hψ : Multiplicity ψ 1)
    (hψ' : Multiplicity ψ' 1) {p d t κ : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (hd : 0 < d) (dense : 1 ≤ 6 * d * p) (ht : 0 ≤ t)
    (hκ : 21 / 5 * n * p * d + (exp t - 1) * (1001 / 1000 * q ^ 2 / 2 ^ n) ≤ κ * d)
    {V U : World ι X → Finset X} (hV : ∀ ω, #(V ω) ≤ q) {F : World ι X → Finset K} {e : World ι X → K → X × X}
    (chain : ∀ ω, ∀ k ∈ F ω, e ω k ∈ table (history D ω) σ ∧ (ψ k).symm (e ω k).1 ∈ V ω ∧ ψ' k (e ω k).2 ∈ U ω)
    (bounded : ∀ ω, ∀ k ∈ F ω, degree (F ω) (e ω) k ≤ 2 * d) :
    5 / 6 * t * ((unif (World ι X)).ex fun ω => #(F ω)) ≤
      q * entryCost n q / p + 6 * d * p + κ * (d * (unif (World ι X)).ex fun ω => #(U ω)) := by
  have h0' : 0 ≤ 1 / (6 * d * p) := by positivity
  have h1' : 1 / (6 * d * p) ≤ 1 := div_le_one_of_le₀ dense (by positivity)
  have hN : (Fintype.card X : ℝ) = 2 ^ n := by exact_mod_cast S.card
  have main := compression S.within (N' := 2 ^ n / (1001 / 1000)) (by positivity) (by linarith [S.ratio, S.le_q]) ht h0' h1'
    h0.le h1 (log (2 ^ n / q)) (n * (7 / 10)) (Joins σ ψ ψ') V U (few := fun ω => q * (1 / (6 * d * p) * q * (p * #(U ω))))
    (fun ω => le_ex_hits_joins hψ hψ' h0' h1' h0.le h1 hd.le (by field_simp) (chain ω) (bounded ω)) fun ω => by
      refine (Law.ex_mono _ fun z => predictions_joins_le hψ hψ' z _).trans ?_
      rw [Law.ex_const_mul, Law.ex_prod_mul _ _ (fun S : Finset X => (#S : ℝ)) fun T : Finset X => (#T : ℝ),
        ex_card_sample h0' h1', ex_card_sample h0.le h1]
      gcongr
      exacts [S.within.used_le ω _, hV ω]
  simp only [Law.ex_const_mul, hN] at main
  set u := (unif (World ι X)).ex fun ω => #(U ω)
  have first := S.cost_le h0' ((unif (World ι X)).ex_le_const fun ω => Nat.cast_le.2 (hV ω))
  have second : cost (2 ^ n) p (n * (7 / 10)) u ≤ p * (n * (7 / 10) * u + 1) := by
    rw [cost, exp_neg, ← div_eq_mul_inv]
    gcongr
    exact div_le_one_of_le₀ (two_pow_le_exp n) (exp_pos _).le
  have total := mul_le_mul_of_nonneg_left (main.trans (add_le_add (add_le_add first second) le_rfl))
    (by positivity : 0 ≤ 6 * d)
  have weight := mul_le_mul_of_nonneg_right hκ (Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _ : 0 ≤ u)
  calc _ ≤ q * entryCost n q / p + 6 * d * p + (21 / 5 * n * p * d + (exp t - 1) * (1001 / 1000 * q ^ 2 / 2 ^ n)) * u := by
        refine le_trans (le_of_eq ?_) (total.trans_eq ?_) <;> field_simp
        ring
    _ ≤ _ := by linarith

end OneKey.ThreeRounds
