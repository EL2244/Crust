import CostOfPrivacy.ThreeParties.Delta
import CostOfPrivacy.ThreeParties.Graph
import CostOfPrivacy.Sampling.Covering

/-!
# Triangles must be scarce (Proposition 9.4)

If Δ were often below `2 n - 18 log n`, then a sampled graph with about `N² / n⁶` edges would have triangles on about
`N² / n⁴` different inputs, and would compress `f`.
-/

noncomputable section

namespace CostOfPrivacy.ThreeParties

open Finset Real Filter

/-- The graph will have about `2 ^ K` edges. -/
def K (n : ℕ) : ℝ := 2 * n - 6 * logb 2 n

/-- The threshold for Δ, which is `3 K - 4 n`. -/
def Δ₀ (n : ℕ) : ℝ := 2 * n - 18 * logb 2 n

/-- A sample of `μ` is seldom `c` times as likely under `ν`. -/
theorem pr_likelier_le {α : Type} (μ ν : Law α) (c : ℝ) : c * (μ.pr fun a => c * μ.mass a ≤ ν.mass a) ≤ 1 := by
  classical
  rw [Law.pr_eq_sum_support, mul_sum]
  exact (sum_le_sum fun a ha => (mem_filter.1 ha).2).trans ((ν.pr_mem _).ge.trans (ν.pr_le_one _))

/-- Entries of two different lists are independent. -/
theorem pr_lists_pair {ι V : Type} [Fintype ι] (Q : ι → Law V) {t : ι → ℕ} {i j : ι} (ne : i ≠ j) (p : Fin (t i))
    (q : Fin (t j)) (E : V × V → Prop) : ((lists Q t).pr fun L => E (L i p, L j q)) = ((Q i).prod (Q j)).pr E := by
  classical
  rw [lists, Law.pr_pi_update _ j, Law.pr_prod]
  simp only [Function.update_self, Function.update_of_ne ne,
    fun a => Law.pr_pi_apply (fun _ => Q j) q fun b => E (a, b)]
  rw [Law.ex_pi_apply (fun j => (Q j).iid (Fin (t j))) i fun L => (Q j).pr fun b => E (L p, b)]
  exact Law.ex_pi_apply (fun _ => Q i) p fun a => (Q j).pr fun b => E (a, b)

namespace System

variable {n : ℕ} {V : Type} {f : Fn 2 n} (S : System f V) {s : Fin 3 → ℝ}

/-! ## Steps 1 and 2: the lengths of the lists -/

/-- The execution has a small Δ, and lists of lengths `2 ^ s j` would have about `2 ^ K` edges like each of its
three. This is the paper's set `G`. -/
def Suits (s : Fin 3 → ℝ) (ω : Outcome n V) : Prop :=
  S.Δ ω ≤ Δ₀ n ∧ ∀ i, s (i + 1) + s (i + 2) - K n ≤ S.info i ω ∧ S.info i ω ≤ s (i + 1) + s (i + 2) - K n + 1

/-- With probability `1 - 6 / n`, none of the six densities is below `-log n`. By the chain rule, a small Δ then
bounds them from above as well. -/
theorem pr_small_le (pos : 0 < n) : S.P.pr (S.Δ · ≤ Δ₀ n) ≤
    (S.P.pr fun ω => S.Δ ω ≤ Δ₀ n ∧ ∀ i, -logb 2 n ≤ S.info i ω ∧ S.info i ω ≤ Δ₀ n + 2 * logb 2 n) + 6 / n := by
  have rare (i) : (S.P.pr fun ω => S.info i ω < -logb 2 n ∨ S.condInfo i ω < -logb 2 n) ≤ 1 / n + 1 / n :=
    have tail (I J) := pr_density_lt_le S.P Prod.snd I J (Nat.cast_pos.2 pos)
    (S.P.pr_or_le _ _).trans (add_le_add (tail _ _) (tail _ _))
  have any : _ ≤ 6 / (n : ℝ) :=
    (S.P.pr_exists_le_card_mul_const rare).trans_eq (by rw [Fintype.card_fin]; push_cast; ring)
  refine (S.P.pr_le_add fun ω small => or_iff_not_imp_right.2 fun none => ?_).trans (add_le_add le_rfl any)
  simp only [not_exists, not_or, not_lt] at none
  exact ⟨small, fun i => ⟨(none i).1, by linarith [S.Δ_eq_chain i ω, (none (i + 1)).2, (none (i + 2)).2]⟩⟩

/-- The logarithms of the lengths that suit the densities `m i - log n`. -/
def lengths (m : Fin 3 → Fin (2 * n)) (j : Fin 3) : ℝ := (K n - logb 2 n + m (j + 1) + m (j + 2) - m j) / 2

/-- Round the three densities of such an execution, and solve for the lengths. -/
theorem exists_rounding (large : 1 ≤ logb 2 n) {ω : Outcome n V} (small : S.Δ ω ≤ Δ₀ n)
    (range : ∀ i, -logb 2 n ≤ S.info i ω ∧ S.info i ω ≤ Δ₀ n + 2 * logb 2 n) :
    ∃ m : Fin 3 → Fin (2 * n), (∀ j, 0 ≤ lengths m j ∧ lengths m j ≤ 4 * n) ∧ S.Suits (lengths m) ω := by
  have round (i) : ∃ m : Fin (2 * n), m ≤ S.info i ω + logb 2 n ∧ S.info i ω + logb 2 n < m + 1 := by
    have nonneg : 0 ≤ S.info i ω + logb 2 n := by linarith [(range i).1]
    refine ⟨⟨_, (Nat.floor_lt nonneg).2 ?_⟩, Nat.floor_le nonneg, Nat.lt_floor_add_one _⟩
    push_cast; linarith [(range i).2, show Δ₀ n = 2 * n - 18 * logb 2 n from rfl]
  choose m below above using round
  have nonneg (i) : (0 : ℝ) ≤ m i := Nat.cast_nonneg _
  have le (i) : (m i : ℝ) ≤ 2 * n - 15 * logb 2 n := by
    linarith [below i, (range i).2, show Δ₀ n = 2 * n - 18 * logb 2 n from rfl]
  refine ⟨m, fun j => ?_, small, fun i => ?_⟩
  · simp only [lengths, K]
    constructor <;> linarith [nonneg j, nonneg (j + 1), nonneg (j + 2), le j, le (j + 1), le (j + 2)]
  · have cycle : ∀ i : Fin 3, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by decide
    simp only [lengths, cycle i]
    constructor <;> linarith [below i, above i]

/-- There are only `8 n³` roundings, so one of them is likely. -/
theorem exists_lengths (large : 1 ≤ logb 2 n) (often : 7 / n < S.P.pr (S.Δ · ≤ Δ₀ n)) :
    ∃ s : Fin 3 → ℝ, (∀ j, 0 ≤ s j ∧ s j ≤ 4 * n) ∧ 1 / (8 * n ^ 4) < S.P.pr (S.Suits s) := by
  have pos : 0 < n := Nat.pos_of_ne_zero fun h => by norm_num [h] at large
  by_contra! none
  have each (m : Fin 3 → Fin (2 * n)) :
      (S.P.pr fun ω => (∀ j, 0 ≤ lengths m j ∧ lengths m j ≤ 4 * n) ∧ S.Suits (lengths m) ω) ≤ 1 / (8 * n ^ 4) := by
    by_cases range : ∀ j, 0 ≤ lengths m j ∧ lengths m j ≤ 4 * n
    · exact (S.P.pr_mono fun ω h => h.2).trans (none _ range)
    · rw [S.P.pr_eq_zero fun ω h => range h.1]; positivity
  have any : _ ≤ 1 / (n : ℝ) := (S.P.pr_exists_le_card_mul_const each).trans_eq <| by
    have : (0 : ℝ) < n := Nat.cast_pos.2 pos
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; field_simp; ring
  refine often.not_ge <| (S.pr_small_le pos).trans <| (add_le_add (le_trans ?_ any) le_rfl).trans_eq (by ring)
  exact S.P.pr_mono fun ω h => S.exists_rounding large h.1 h.2

/-! ## Step 3: sampling -/

/-- The distribution of one transcript. -/
def Q (j : Fin 3) : Law V := S.P.map fun ω => ω.2 j

/-- Three lists of independent transcripts, of lengths about `2 ^ s j`. -/
abbrev sample (s : Fin 3 → ℝ) := lists S.Q fun j => ⌈(2 : ℝ) ^ s j⌉₊

theorem mass_Q {ω : Outcome n V} (hω : ω ∈ S.P.support) (j : Fin 3) : (S.Q j).mass (ω.2 j) = 2 ^ (-S.h {j} ω) := by
  rw [two_rpow_neg_surprise _ hω, Q, Law.mass_map]
  exact S.P.pr_congr fun _ => by simp

/-- The executions that suit the lengths cover their share of the table. -/
theorem many_covered (hb : Balanced f) (large : n ≤ K n) (nonneg : ∀ j, 0 ≤ s j) :
    2 ^ (2 * n - 3 : ℝ) * S.P.pr (S.Suits s) ≤
      8 * (S.sample s).ex fun L => #(covered S.P (S.Suits s) Prod.snd Prod.fst L) := by
  refine (covering_prod (Q := S.Q) (t := fun j => ⌈(2 : ℝ) ^ s j⌉₊) (θ := fun j => 2 ^ s j) (v := Prod.snd)
    (z := Prod.fst) (by positivity) (fun j => by positivity) (fun j => Nat.ceil_pos.2 (by positivity))
    fun ω hω suits I => ?_).trans
    (mul_le_mul_of_nonneg_right ?_ (Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _))
  · -- The paper's table, in logarithms: the transcripts in `I` leave `a` bits of the input hidden.
    suffices ∃ a : ℝ, (S.P.pr fun ω' => (∀ j ∈ I, ω'.2 j = ω.2 j) ∧ ω'.1 = ω.1) ≤ 2 ^ (-S.h I ω - a) ∧
        2 * n - 3 + (-S.h I ω - a) ≤ ∑ j ∈ I, (s j + -S.h {j} ω) by
      obtain ⟨a, hidden, enough⟩ := this
      simp only [S.mass_Q hω, ← rpow_add two_pos, ← rpow_sum_of_pos two_pos]
      refine (mul_le_mul_of_nonneg_left hidden (by positivity)).trans ?_
      rw [← rpow_add two_pos]; exact rpow_le_rpow_of_exponent_le one_le_two enough
    have cases : ∀ I : Finset (Fin 3), I = ∅ ∨ (∃ j, I = {j}) ∨ (∃ i, I = {i}ᶜ) ∨ I = univ := by decide
    obtain rfl | ⟨j, rfl⟩ | ⟨i, rfl⟩ | rfl := cases I
    · refine ⟨_, S.pr_and_input_le hω (S.spread_channel hb (empty_subset {0})), ?_⟩
      rw [sum_empty, h, surprise_empty]; linarith
    · refine ⟨_, S.pr_and_input_le hω (S.spread_channel hb subset_rfl), ?_⟩
      rw [sum_singleton]; linarith [nonneg j]
    · refine ⟨_, S.pr_and_input_le hω (S.spread_edge hb i), ?_⟩
      conv_rhs => rw [compl_singleton_eq_pair, sum_pair (by omega)]
      linarith [(suits.2 i).2, S.info_eq i ω]
    · refine ⟨0, by rw [sub_zero, two_rpow_neg_surprise _ hω]; exact S.P.pr_mono fun _ h => h.1, ?_⟩
      have identity := S.Δ_add_sum_info ω
      have bound := sum_le_sum (s := univ) fun i _ => (suits.2 i).2
      simp only [Fin.sum_univ_three, Fin.reduceAdd, K] at identity bound ⊢
      linarith [suits.1, show Δ₀ n = 2 * n - 18 * logb 2 n from rfl]
  · calc _ ≤ ∏ _j : Fin 3, (1 + 1 : ℝ) := Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ =>
          add_le_add (div_le_one_of_le₀ (Nat.le_ceil _) (Nat.cast_nonneg _)) le_rfl
      _ = 8 := by rw [Fin.prod_univ_three]; norm_num

/-! ## Step 4: the description -/

/-- Two transcripts are joined if they occur together much more often than independent ones would. -/
def Joined (s : Fin 3 → ℝ) (i : Fin 3) (e : V × V) : Prop :=
  2 ^ (s (i + 1) + s (i + 2) - K n) * ((S.Q (i + 1)).prod (S.Q (i + 2))).mass e ≤ (S.P.map fun ω => edge i ω.2).mass e

open Classical in
/-- The edges of party `i` between positions of the lists. -/
def edges (s : Fin 3 → ℝ) {t : Fin 3 → ℕ} (L : ∀ j, Fin (t j) → V) (i : Fin 3) :
    Finset (Fin (t (i + 1)) × Fin (t (i + 2))) := {q | S.Joined s i (L _ q.1, L _ q.2)}

theorem joined_of_suits {ω : Outcome n V} (hω : ω ∈ S.P.support) (suits : S.Suits s ω) (i : Fin 3) :
    S.Joined s i (edge i ω.2) := by
  have together : (S.P.map fun ω => edge i ω.2).mass (edge i ω.2) = 2 ^ (-S.h {i}ᶜ ω) := by
    rw [two_rpow_neg_surprise _ hω, Law.mass_map]; exact S.P.pr_congr fun _ => edge_eq_iff
  rw [Joined, together, Law.mass_prod]
  simp only [edge, S.mass_Q hω, ← rpow_add two_pos]
  exact rpow_le_rpow_of_exponent_le one_le_two (by linarith [(suits.2 i).1, S.info_eq i ω])

/-- Each party has about `2 ^ K` edges. -/
theorem few_edges (nonneg : ∀ j, 0 ≤ s j) (i : Fin 3) : ((S.sample s).ex fun L => #(S.edges s L i)) ≤ 4 * 2 ^ K n := by
  classical
  have length (j) : (⌈(2 : ℝ) ^ s j⌉₊ : ℝ) ≤ 2 * 2 ^ s j :=
    Nat.ceil_le_two_mul (by linarith [one_le_rpow one_le_two (nonneg j)])
  let p := ((S.Q (i + 1)).prod (S.Q (i + 2))).pr (S.Joined s i)
  calc _ = (⌈(2 : ℝ) ^ s (i + 1)⌉₊ : ℝ) * ⌈(2 : ℝ) ^ s (i + 2)⌉₊ * p := by
        simp only [edges, Law.ex_card_filter, pr_lists_pair S.Q (by omega : i + 1 ≠ i + 2), sum_const, card_univ,
          Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, p]
    _ ≤ 2 * 2 ^ s (i + 1) * (2 * 2 ^ s (i + 2)) * p :=
        mul_le_mul_of_nonneg_right (mul_le_mul (length _) (length _) (Nat.cast_nonneg _) (by positivity))
          (Law.pr_nonneg _ _)
    _ = 4 * 2 ^ K n * (2 ^ (s (i + 1) + s (i + 2) - K n) * p) := by
        have : (0 : ℝ) < 2 ^ K n := by positivity
        rw [rpow_sub two_pos, rpow_add two_pos]; field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pr_likelier_le _ _ _)

/-- If Δ is often small, some graph gives `n` more entries of the table than it has bits. -/
theorem exists_short_graph : ∀ᶠ n : ℕ in atTop, ∀ (f : Fn 2 n) (V : Type) (S : System f V),
    Nondegenerate f → Balanced f → 7 / n < S.P.pr (S.Δ · ≤ Δ₀ n) →
      ∃ g : Graph n, (∀ x b, triangles g x b → b = f x) ∧
        (1 + #g * (10 * n + 4) : ℝ) + n ≤ #(filled (triangles g)) := by
  have large : ∀ᶠ n : ℕ in atTop, 1 ≤ logb 2 n ∧ 6 * logb 2 n ≤ n ∧
      12 * (10 * n + 4) / (n : ℝ) ^ 6 ≤ 1 / (1024 * n ^ 4) ∧ (1 + n : ℝ) * (1024 * n ^ 4) ≤ 2 ^ (2 * n : ℝ) := by growth
  filter_upwards [large, eventually_gt_atTop 0] with n ⟨log_ge, log_le, cheap, big⟩ pos f V S hf hb often
  replace pos : (0 : ℝ) < n := Nat.cast_pos.2 pos
  obtain ⟨s, range, likely⟩ := S.exists_lengths log_ge often
  -- On average the triangles give `2 surplus` entries, and the edges cost at most `surplus` bits.
  obtain ⟨surplus, def_surplus⟩ : ∃ x : ℝ, x = 2 ^ (2 * n : ℝ) * (1 / (1024 * n ^ 4)) := ⟨_, rfl⟩
  have gain : 2 * surplus ≤ (S.sample s).ex fun L => #(covered S.P (S.Suits s) Prod.snd Prod.fst L) := by
    have many := (mul_le_mul_of_nonneg_left likely.le (by positivity)).trans
      (S.many_covered hb (by rw [K]; linarith) fun j => (range j).1)
    have : (2 : ℝ) ^ (2 * n - 3 : ℝ) * (1 / (8 * n ^ 4)) = 16 * surplus := by
      rw [def_surplus, rpow_sub two_pos, show (2 : ℝ) ^ (3 : ℝ) = 2 ^ 3 from mod_cast rfl]; field_simp; ring
    linarith only [many, this]
  have cost : ((S.sample s).ex fun L => (∑ i, (#(S.edges s L i) : ℝ)) * (10 * n + 4)) ≤ surplus :=
    calc _ ≤ (∑ _i : Fin 3, 4 * (2 : ℝ) ^ K n) * (10 * n + 4) := by
          rw [Law.ex_mul_const, Law.ex_sum]
          exact mul_le_mul_of_nonneg_right (sum_le_sum fun i _ => S.few_edges (fun j => (range j).1) i) (by positivity)
      _ = 2 ^ (2 * n : ℝ) * (12 * (10 * n + 4) / (n : ℝ) ^ 6) := by
          rw [Fin.sum_univ_three, K, rpow_sub two_pos, two_rpow_mul_logb pos,
            show (n : ℝ) ^ (6 : ℝ) = (n : ℝ) ^ 6 from mod_cast rfl]; ring
      _ ≤ surplus := def_surplus ▸ mul_le_mul_of_nonneg_left cheap (by positivity)
  have enough : 1 + n ≤ surplus := by rwa [def_surplus, mul_one_div, le_div_iff₀ (by positivity)]
  obtain ⟨L, best⟩ := (S.sample s).exists_ex_le fun L =>
    #(covered S.P (S.Suits s) Prod.snd Prod.fst L) - (∑ i, (#(S.edges s L i) : ℝ)) * (10 * n + 4)
  rw [Law.ex_sub] at best
  have short (j) : ⌈(2 : ℝ) ^ s j⌉₊ ≤ 2 ^ (4 * n) :=
    Nat.ceil_le.2 ((rpow_le_rpow_of_exponent_le one_le_two (range j).2).trans (mod_cast le_rfl))
  obtain ⟨g, size, right, finds⟩ := S.exists_graph hf short L (S.edges s L)
  have found : covered S.P (S.Suits s) Prod.snd Prod.fst L ⊆ filled (triangles g) := fun x hx => by
    obtain ⟨ω, hω, suits, rfl, listed⟩ := mem_covered.1 hx
    choose p hp using listed
    refine finds _ p (funext hp ▸ S.mem_support_run hω) fun i => ?_
    simpa only [edges, mem_filter, mem_univ, true_and, hp, edge] using S.joined_of_suits hω suits i
  have size : (#g : ℝ) * (10 * n + 4) ≤ (∑ i, (#(S.edges s L i) : ℝ)) * (10 * n + 4) :=
    mul_le_mul_of_nonneg_right (mod_cast size) (by positivity)
  exact ⟨g, right, by linarith only [gain, cost, enough, best, size, (Nat.cast_le (α := ℝ)).2 (card_le_card found)]⟩

end System

/-- **Proposition 9.4.** For almost all functions, Δ is seldom below `2 n - 18 log n`. -/
theorem triangles_are_scarce : AlmostAll₂ fun n f => Nondegenerate f → Balanced f →
    ∀ (V : Type) (S : System f V), S.P.pr (S.Δ · ≤ Δ₀ n) ≤ 7 / n := by
  refine .of_le (bound := fun n => 2 ^ (-n : ℝ)) (by growth) (System.exists_short_graph.mono fun n short => ?_)
  refine (fraction_mono fun f h => ?_).trans (incompressible (isCode_graph n) triangles n)
  simp only [not_forall, not_le] at h
  obtain ⟨hf, hb, V, S, often⟩ := h
  exact short f V S hf hb often

end CostOfPrivacy.ThreeParties
