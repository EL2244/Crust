import Majority.ParityShrinkage.Mass
import Majority.DecisionLists.TinyTests
import Majority.DecisionLists.Live

/-!
# A formula with little slack restricts to the class 𝒦

Lemma 13.5 and the count of defects in Lemma 13.6. Put l₀ = γ²/p² and s₀ = γ¹⁰/p². There are three ways for the
restriction of a formula to end up outside 𝒦:

* a subformula of size at most l₀ keeps three variables;
* on a path above l₀, a tiny member, of size at most s₀, stays live;
* one of the other gates above l₀ has its inputs in 𝒦 and its output outside.

The first two are rare in every formula, and the third is rare unless the gates above l₀ have much slack.
-/

namespace Majority
open Complexity

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p γ : ℝ}

/-- The probability that the restriction of `f` is not in 𝒦. -/
noncomputable def failure (p : ℝ) (f : BoolFn ι) : ℝ := (ℛ ι p).pr fun ρ => ¬Simple (f ↾ ρ)

theorem failure_nonneg (f : BoolFn ι) : 0 ≤ failure p f := Law.pr_nonneg _ _

/-- Node defects. -/
theorem failure_le_of_small (h0 : 0 < p) (h1 : p ≤ 1) (hγ : 0 ≤ γ) {H : DeMorganFormula ι} (small : p ^ 2 * H.size ≤ γ ^ 2) :
    failure p H.eval ≤ C₀ * γ * p ^ 2 * H.size := by
  have hC := one_le_C₀
  have root : √(p ^ 2 * H.size) ^ 2 = p ^ 2 * H.size := Real.sq_sqrt (by positivity)
  calc failure p H.eval ≤ (ℛ ι p).pr fun ρ => 3 ≤ (relevant (H.eval ↾ ρ)).card :=
        Law.pr_mono _ fun ρ h => not_le.1 (mt simple_of_card_relevant_le h)
    _ ≤ C₀ * √(p ^ 2 * H.size) ^ 3 :=
        pr_three_relevant_le h0 h1 (Real.sqrt_nonneg _) (by rw [root]; gcongr; exact L_le_size H)
    _ ≤ C₀ * (p ^ 2 * H.size * γ) := by rw [pow_succ _ 2, root]; gcongr; exact Real.sqrt_le_iff.2 ⟨hγ, small⟩
    _ = _ := by ring

/-- Gate defects: Lemma 10.10, made linear in the slack. -/
theorem pr_gate_defect_le_linear (h0 : 0 ≤ p) (h1 : p ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (c : Bool) (f g : BoolFn ι) :
    ((ℛ ι p).pr fun ρ => Simple (f ↾ ρ) ∧ Simple (g ↾ ρ) ∧ ¬Simple (gate c f g ↾ ρ)) ≤
      δ + 65536 / δ * p ^ 2 * slack c f g := by
  refine (pr_gate_defect_le h0 h1 c f g).trans (le_of_mul_le_mul_left ?_ hδ)
  have nonneg : 0 ≤ slack c f g := sub_nonneg.2 (isMeasure_Φ.gate_le c f g)
  have root : (p * √(2 * slack c f g)) ^ 2 = 2 * (p ^ 2 * slack c f g) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [show δ * (δ + 65536 / δ * p ^ 2 * slack c f g) = δ ^ 2 + 65536 * (p ^ 2 * slack c f g) by field_simp]
  have h : 0 ≤ p ^ 2 * slack c f g := by positivity
  linarith [sq_nonneg (δ - 128 * (p * √(2 * slack c f g))), mul_le_mul_of_nonneg_right hδ' h]

section
variable {δ K : ℝ}
  (defect : ∀ (c : Bool) (f g : BoolFn ι),
    ((ℛ ι p).pr fun ρ => Simple (f ↾ ρ) ∧ Simple (g ↾ ρ) ∧ ¬Simple (gate c f g ↾ ρ)) ≤ δ + K * slack c f g)
include defect

/-- The slack of a gate bounds its defects, so the sum of the failure probability and K Φ is nearly subadditive. -/
theorem failure_gate_le (c : Bool) (f g : BoolFn ι) :
    failure p (gate c f g) + K * Φ (gate c f g) ≤ (failure p f + K * Φ f) + (failure p g + K * Φ g) + δ := by
  have inputs := (ℛ ι p).pr_or_le (fun ρ => ¬Simple (f ↾ ρ)) fun ρ => ¬Simple (g ↾ ρ)
  have output := (ℛ ι p).pr_le_add (E := fun ρ => ¬Simple (gate c f g ↾ ρ)) (F := fun ρ => ¬Simple (f ↾ ρ) ∨ ¬Simple (g ↾ ρ))
    (G := fun ρ => Simple (f ↾ ρ) ∧ Simple (g ↾ ρ) ∧ ¬Simple (gate c f g ↾ ρ)) (by tauto)
  have gate := defect c f g
  unfold failure slack at *
  linarith

/-- **Lemma 13.5,** along a path. If no tiny member is live, then each of their gates is constant or passes its other
input on, so only the other gates can have defects. -/
theorem failure_path_le (hK : 0 ≤ K) (tiny : Member ι → Prop) [DecidablePred tiny] (ms : List (Member ι)) (f : BoolFn ι) :
    ((ℛ ι p).pr fun ρ => ¬Simple (path ms f ↾ ρ) ∧ live (fun m => Member.test m ↾ ρ) (ms.filter tiny) = 0) + K * Φ (path ms f) ≤
      failure p f + K * Φ f + ∑ₗ m ∈ ms, (failure p m.formula.eval + K * Φ m.formula.eval + if tiny m then 0 else δ) := by
  induction ms with
  | nil => simp [decisionList, live, liveOn, failure]
  | cons m ms ih =>
    rw [List.map_cons, List.sum_cons]
    split_ifs with h
    · have passes : ((ℛ ι p).pr fun ρ =>
            ¬Simple (path (m :: ms) f ↾ ρ) ∧ live (fun m => Member.test m ↾ ρ) (m :: ms.filter tiny) = 0) ≤
          (ℛ ι p).pr fun ρ => ¬Simple (path ms f ↾ ρ) ∧ live (fun m => Member.test m ↾ ρ) (ms.filter tiny) = 0 := by
        refine Law.pr_mono _ fun ρ ⟨bad, dead⟩ => ?_
        rw [path, decisionList_restrict] at bad ⊢
        obtain always | ⟨never, dead⟩ := of_live_cons_eq_zero dead
        · exact (bad (by simpa only [decisionList, always, ite_true] using Simple.const _)).elim
        · exact ⟨by simpa [decisionList, never] using bad, dead⟩
      have sub := mul_le_mul_of_nonneg_left (isMeasure_Φ.gate_le m.label m.formula.eval (path ms f)) hK
      rw [← path_cons] at sub
      rw [List.filter_cons_of_pos (by simpa using h)]
      linarith [failure_nonneg (p := p) m.formula.eval]
    · rw [List.filter_cons_of_neg (by simpa using h), path_cons]
      generalize m.formula.eval = t, path ms f = u, m.label = c, ms.filter tiny = tinies at *
      have inputs := (ℛ ι p).pr_or_le (fun ρ => ¬Simple (t ↾ ρ))
        fun ρ => ¬Simple (u ↾ ρ) ∧ live (fun m => Member.test m ↾ ρ) tinies = 0
      have output := (ℛ ι p).pr_le_add (E := fun ρ => ¬Simple (gate c t u ↾ ρ) ∧ live (fun m => Member.test m ↾ ρ) tinies = 0)
        (F := fun ρ => ¬Simple (t ↾ ρ) ∨ ¬Simple (u ↾ ρ) ∧ live (fun m => Member.test m ↾ ρ) tinies = 0)
        (G := fun ρ => Simple (t ↾ ρ) ∧ Simple (u ↾ ρ) ∧ ¬Simple (gate c t u ↾ ρ)) (by tauto)
      have gate := defect c t u
      rw [slack] at gate
      rw [← failure] at inputs
      linarith

end

/-- The probability of leaving 𝒦 is a small multiple of p² times the size, plus a large multiple of p² times the slack
of the gates above l₀. -/
theorem failure_le (h0 : 0 < p) (hp : p ≤ γ) (hγ : C₀ * γ ≤ 1) (F : DeMorganFormula ι) :
    failure p F.eval ≤ 26 * C₀ * γ * p ^ 2 * F.size + 65536 / γ ^ 11 * p ^ 2 * (mass (γ ^ 2 / p ^ 2) F - Φ F.eval) := by
  have hC := one_le_C₀
  have γ0 : 0 < γ := h0.trans_le hp
  have γ1 : γ ≤ 1 := by nlinarith
  have h1 := hp.trans γ1
  have p2 : 0 < p ^ 2 := by positivity
  have defect := pr_gate_defect_le_linear (ι := ι) h0.le h1 (pow_pos γ0 11) (pow_le_one₀ γ0.le γ1)
  have hK : 0 ≤ 65536 / γ ^ 11 * p ^ 2 := by positivity
  generalize 65536 / γ ^ 11 * p ^ 2 = K at *
  rcases le_or_gt (F.size : ℝ) (γ ^ 2 / p ^ 2) with small | large
  · rw [mass, sumMaximal_of_size_le small]
    linarith [failure_le_of_small h0 h1 γ0.le ((le_div_iff₀' p2).1 small), failure_nonneg (p := p) F.eval]
  have total := le_of_segments (G := fun f => failure p f + K * Φ f) (w := fun H => K * Φ H.eval + 2 * C₀ * γ * p ^ 2 * H.size)
    (B := 3 * C₀ * γ ^ 3) ((one_le_div p2).2 (by gcongr)) ?zero ?branch ?segment large
  case zero => simp [isMeasure_Φ.const, failure, show ∀ ρ, Simple ((fun _ => false : BoolFn ι) ↾ ρ) from fun _ => .const false]
  case branch =>
    refine fun c f g => (failure_gate_le defect c f g).trans (add_le_add le_rfl ?_)
    exact (pow_le_pow_of_le_one γ0.le γ1 (by norm_num : 3 ≤ 11)).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  case segment =>
    intro ms f members size
    let tiny (m : Member ι) := p ^ 2 * m.formula.size ≤ γ ^ 10
    -- Sublist defects.
    have sublist : ((ℛ ι p).pr fun ρ => live (fun m => Member.test m ↾ ρ) (ms.filter tiny) ≠ 0) ≤ 3 * C₀ * γ ^ 3 :=
      calc _ ≤ (ℛ ι p).ex fun ρ => live (fun m => Member.test m ↾ ρ) (ms.filter tiny) :=
            Law.pr_le_ex _ (fun _ => Nat.cast_nonneg _) fun _ h => Nat.one_le_cast.2 (Nat.pos_of_ne_zero h)
        _ ≤ C₀ * (γ ^ 3 + γ * p ^ 2 * ∑ₗ m ∈ ms.filter tiny, L m.test) := ex_live_le h0 h1 γ0 hγ _ _ fun m hm =>
            (mul_le_mul_of_nonneg_left m.L_test_le p2.le).trans (of_decide_eq_true (List.mem_filter.1 hm).2)
        _ ≤ C₀ * (γ ^ 3 + γ * p ^ 2 * (2 * (γ ^ 2 / p ^ 2))) := by
            gcongr
            exact ((List.filter_sublist.map _).sum_le_sum (by simp)).trans
              ((List.sum_le_sum fun m _ => Member.L_test_le m).trans size)
        _ = _ := by field_simp; ring
    -- Node defects and gate defects.
    have others := (failure_path_le defect hK tiny ms f).trans <| add_le_add le_rfl <|
      List.sum_le_sum (g := fun m => K * Φ m.formula.eval + 2 * C₀ * γ * p ^ 2 * m.formula.size) fun m hm => by
        have node := failure_le_of_small h0 h1 γ0.le ((le_div_iff₀' p2).1 (members m hm))
        have scale : 0 ≤ γ * (p ^ 2 * m.formula.size) := by positivity
        have more := le_mul_of_one_le_left scale hC
        split_ifs with h
        · linarith
        · linarith [mul_le_mul_of_nonneg_left (not_le.1 h).le γ0.le]
    have either : failure p (path ms f) ≤ _ := (ℛ ι p).pr_le_add
      (F := fun ρ => ¬Simple (path ms f ↾ ρ) ∧ live (fun m => Member.test m ↾ ρ) (ms.filter tiny) = 0)
      (G := fun ρ => live (fun m => Member.test m ↾ ρ) (ms.filter tiny) ≠ 0) (by tauto)
    linarith
  rw [sumMaximal_add, sumMaximal_const_mul, sumMaximal_const_mul, sumMaximal_size, ← mass,
    show 3 * C₀ * γ ^ 3 / (γ ^ 2 / p ^ 2) = 3 * C₀ * γ * p ^ 2 by field_simp] at total
  linarith

end Majority
