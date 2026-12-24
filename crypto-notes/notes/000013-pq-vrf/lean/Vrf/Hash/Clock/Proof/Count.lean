import Vrf.Hash.Clock.Proof.Passes
import Vrf.Hash.Clock.Proof.Honest
import Vrf.Hash.Proof.Digits
import Common.Tools.Law
/-! The chance that no counter fits. -/
noncomputable section
namespace Vrf.Hash.Clock.Runs
open Classical Common Function Finset Vrf.Ahead Common.Subgaussian
open scoped ENNReal

theorem mean_not {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) [DecidablePred P] :
    (mean (U α) fun a => ind (¬ P a)) = (Fintype.card α - #{a | P a} : ℕ) / (Fintype.card α : ℕ) := by
  rw [← card_univ, ← card_filter_add_card_filter_not (s := univ) P, Nat.add_sub_cancel_left, card_filter_add_card_filter_not,
    U_eq, mean, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, ← mul_sum, ind, sum_boole, card_univ]
  rw [mul_comm, div_eq_mul_inv, card_filter]; push_cast; congr; funext a; congr
theorem card_str (n k : ℕ) : Fintype.card (Fin n → Fin k) = k ^ n := by simp
/-- The number of 16-byte strings that fit. -/
def fits : ℕ := 454918678781617793203528879683071744
theorem mean_str (n k : ℕ) [NeZero k] (P : (Fin n → Fin k) → Prop) [DecidablePred P] {c : ℕ} (h : #(univ.filter P) = c) :
    (mean (U (Fin n → Fin k)) fun d => ind (¬ P d)) = (k ^ n - c : ℕ) / (k ^ n : ℕ) := by rw [mean_not, h, card_str]
/-- The chance that one digest does not fit. -/
def miss (c : Chains) : ℝ≥0∞ := (c.L ^ c.v - #{d | c.Fits d} : ℕ) / (c.L ^ c.v : ℕ)
theorem miss_fin (s : Shape) : miss s.c ^ s.tries ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by simp))
theorem mean_miss (c : Chains) : (mean (U Node) fun v => ind (¬ c.Fits (c.read v))) = miss c := by
  rw [c.mean_read fun d => ind (¬ c.Fits d)]; exact mean_str _ _ c.Fits rfl
theorem mean_none (s : Shape) : (mean (U (Fin s.tries → Node)) fun row => ind (pick row = none)) = miss s.c ^ s.tries := by
  have e : ∀ row : Fin s.tries → Node, ind (pick row = none) = ∏ c, ind (¬ s.c.Fits (s.c.read (row c))) := fun row => by
    rw [pick_none]
    by_cases c : ∀ c, ¬ s.c.Fits (s.c.read (row c))
    · rw [ind_pos c, prod_eq_one fun i _ => ind_pos (c i)]
    · obtain ⟨i, n⟩ := not_forall.1 c
      rw [ind_neg c]; exact (prod_eq_zero (mem_univ i) (ind_neg n)).symm
  rw [U_pi, mean]
  simp only [e, pi_apply, ← prod_mul_distrib]
  rw [tsum_pi fun _ v => U Node v * ind (¬ s.c.Fits (s.c.read v)), prod_const, card_univ, Fintype.card_fin]
  exact congrArg (· ^ _) (mean_miss _)
theorem power_lt {a b n j k : ℕ} (hj : j ≠ 0) (hb : 0 < b) (h : a ^ (n * j) * 2 ^ k < b ^ (n * j)) :
    ((a : ℝ) / b) ^ n < 2 ^ (-(k / j) : ℝ) := by
  refine lt_of_pow_lt_pow_left₀ j (by positivity) ?_
  rw [← pow_mul, ← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul two_pos.le, neg_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hj),
    Real.rpow_neg two_pos.le, Real.rpow_natCast, div_pow, div_lt_iff₀ (by positivity), lt_inv_mul_iff₀ (by positivity), mul_comm]
  exact_mod_cast h
theorem lt_power {a b n j k : ℕ} (hj : j ≠ 0) (hb : 0 < b) (h : b ^ (n * j) < a ^ (n * j) * 2 ^ k) :
    2 ^ (-(k / j) : ℝ) < ((a : ℝ) / b) ^ n := by
  refine lt_of_pow_lt_pow_left₀ j (by positivity) ?_
  rw [← pow_mul, ← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul two_pos.le, neg_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hj),
    Real.rpow_neg two_pos.le, Real.rpow_natCast, div_pow, lt_div_iff₀ (by positivity), inv_mul_lt_iff₀ (by positivity), mul_comm (2 ^ k)]
  exact_mod_cast h
theorem count_fits (c : Chains) (B : ℕ) (h : c.L ^ c.v < B) (h' : 2 ≤ B) :
    #{d | c.Fits d} = ((B ^ c.L - 1) / (B - 1)) ^ c.v / B ^ c.sum % B := count_sum _ _ _ B h h' c.Fits fun _ => .rfl
theorem miss_toReal {c : Chains} {k N : ℕ} (h : #{d | c.Fits d} = k) (e : c.L ^ c.v = N) (n : ℕ) :
    (miss c ^ n).toReal = (((N - k : ℕ) : ℝ) / (N : ℕ)) ^ n := by
  rw [ENNReal.toReal_pow, miss, h, e, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
theorem miss_real (n : ℕ) : (miss .bytes ^ n).toReal = (((2 ^ 128 - fits : ℕ) : ℝ) / (2 ^ 128 : ℕ)) ^ n :=
  miss_toReal ((count_fits .bytes (2 ^ 129) (by decide) (by decide)).trans (by decide +kernel)) (by decide) n
theorem miss_13 : 2 ^ (-15.85 : ℝ) < (miss .bytes ^ 2 ^ 13).toReal ∧ (miss .bytes ^ 2 ^ 13).toReal < 2 ^ (-15.8 : ℝ) := by
  rw [miss_real, show (-15.85 : ℝ) = -((317 : ℕ) / (20 : ℕ)) by norm_num, show (-15.8 : ℝ) = -((79 : ℕ) / (5 : ℕ)) by norm_num]
  exact ⟨lt_power (by decide) (by decide) (by decide +kernel), power_lt (by decide) (by decide) (by decide +kernel)⟩
theorem miss_16 : (miss .bytes ^ 2 ^ 16).toReal < 2 ^ (-126 : ℝ) := by
  rw [miss_real, show (-126 : ℝ) = -((126 : ℕ) / (1 : ℕ)) by norm_num]
  exact power_lt (by decide) (by decide) (by decide +kernel)

variable {X Z α : Type} [Finite Z]
/-- A program that keeps to finitely many points meets a table drawn whole. -/
theorem lazy_table (ι : Z ↪ X) {o : X → Bool} (ho : ∀ x, o x = false → x ∈ Set.range ι) (p : Calls X α) (hp : p.Calls o 0) (φ : α → ℝ≥0∞) (T : X → Option Node) :
    mean (lazy (fun _ => unif Node) p T) φ = mean (U (Z → Node)) fun G => mean (fixed (fun x => (T x).getD (extend ι G 0 x)) p) φ := by
  induction p generalizing T with
  | ret a => simp [lazy, fixed]
  | draw p k ih => simp only [lazy, fixed, mean_bind, fun b => ih b (hp b)]; exact mean_comm ..
  | ask x k ih =>
    have ih := fun v => ih v (by simpa using hp.2 v)
    obtain ⟨z, rfl⟩ : x ∈ Set.range ι := ho x (by simpa using hp.1)
    cases e : T (ι z) with
    | some v => simp only [lazy, fixed, e, ih, Option.getD_some]
    | none =>
      rw [← U_update z, mean_comm, U_eq Node]
      simp only [lazy, fixed, e, ih, mean_bind, Option.getD_none, ι.injective.extend_apply, update_self]
      refine mean_congr _ fun v _ => mean_congr _ fun G _ => ?_
      congr 3; funext x
      by_cases c : x = ι z
      · subst c; simp [e, ι.injective.extend_apply]
      · rw [update_of_ne c]; congr 1
        by_cases d : ∃ z', ι z' = x
        · obtain ⟨z', rfl⟩ := d
          rw [ι.injective.extend_apply, ι.injective.extend_apply, update_of_ne fun n => c (congrArg ι n)]
        · rw [extend_apply' _ _ _ d, extend_apply' _ _ _ d]
theorem pr_table (ι : Z ↪ X) {o : X → Bool} (ho : ∀ x, o x = false → x ∈ Set.range ι) (p : Calls X Prop) (hp : p.Calls o 0) :
    (rom X).Pr p = (mean (U (Z → Node)) fun G => mean (fixed (extend ι G 0) p) ind).toReal := by
  rw [Env.Pr, rom, Env.law_random, ← mean_ind_true, lazy_table ι ho p hp]; rfl
end Vrf.Hash.Clock.Runs
namespace Vrf.Hash.Clock
open Classical Common Runs Function in
theorem least_none (s : Shape) (X Msg : Type) (e : Point s Msg ↪ X) (k r t m) :
    (rom X).Pr ((· = none) <$> least (oracle e) k r t m) = (miss s.c ^ s.tries).toReal := by
  let ι : Fin s.tries ↪ X := ⟨fun c => e (.digest k r (.ofNat _ t) m c), fun c c' h => by cases e.injective h; rfl⟩
  let H : Point s Msg → Calls X Node := fun | .digest _ _ _ _ c => call (ι c) | _ => pure 0
  have a : least (oracle e) k r t m = least H k r t m := rfl
  rw [a, pr_table ι (o := (· ∉ Set.range ι)) (by simp), ← mean_none]
  · refine congrArg _ (mean_congr _ fun G _ => ?_)
    have := sim_least (Sim.fixed (extend ι G 0)) (H := H) (H' := fun | .digest _ _ _ _ c => G c | _ => 0)
      (fun x => by cases x <;> first | rfl | exact congrArg PMF.pure (ι.injective.extend_apply ..)) k r t m
    rw [← bind_pure_comp, fixed_bind, show fixed _ _ = _ from this, PMF.pure_bind]
    exact mean_pure ..
  · refine Prog.Calls.map ?_
    have := cost_least (Cost.all _ (· ∉ Set.range ι)) (H := H) (a := 0)
      (fun x => by cases x <;> first | trivial | exact Prog.Calls.call_zero (R := fun _ => Node) (by simp) 0) k r t m
    rwa [zero_mul] at this
open Runs in
theorem fails : Fails := fun s X Msg e k r t m c => by
  rw [least_none]
  exact ⟨fun h => by rw [Shape.tries, h, c]; exact miss_13, fun h => by rw [Shape.tries, h, c]; exact miss_16⟩
end Vrf.Hash.Clock
