import Forrelation.Oracle.Classes
import Shared.Complexity.Classes.Amplification
import Shared.LinearAlgebra.Estimates

/-!
# Random coins are shallow too

The introduction recalls that for `p = 2` the hierarchy is Toda's class `BPP ^ ⊕P`. In place of proving that the two are
equal, we let the diagonalization defeat the randomized machines as well. They are shallow, because constant depth is enough
to tell a set of density 2/3 from one of density 1/3. The argument is Lautemann's: a few shifts of a power of the set cover
everything in the first case, and cannot in the second.
-/

noncomputable section
namespace Forrelation
open Complexity Finset Shared

variable {p m t K : ℕ} {A : (Fin m → Bool) → Bool}

/-- Some `K` shifts of `Aᵗ` cover all the `t`-tuples of strings. Bits are added modulo 2. -/
abbrev ShiftsCover (t K : ℕ) (A : (Fin m → Bool) → Bool) : Prop :=
  ∃ u : Fin K → Fin t → Fin m → Bool, ∀ r : Fin t → Fin m → Bool, ∃ κ, ∀ i, A (u κ i + r i) = true

theorem pr_shift (A : (Fin m → Bool) → Bool) (r : Fin t → Fin m → Bool) :
    ((unif (Fin t → Fin m → Bool)).pr fun u => ∀ i, A (u i + r i) = true) = (unif _).pr (A · = true) ^ t := by
  rw [unif_fun, Law.pr_pi_forall _ fun i (u : Fin m → Bool) => A (u + r i) = true, ← Fin.prod_const]
  exact prod_congr rfl fun i _ => pr_unif_comp (law_add_right (r i)) (A · = true)

/-- Too few shifts of a small set do not cover. -/
theorem not_shiftsCover (small : K * (unif _).pr (A · = true) ^ t < 1) : ¬ShiftsCover t K A := by
  rintro ⟨u, cover⟩
  refine small.not_ge ((Law.pr_eq_one (unif _) cover).ge.trans ?_)
  refine (Law.pr_exists_le_card_mul_const _ fun κ => le_trans ?_ (pr_shift A (u κ)).le).trans (by simp)
  simp only [add_comm (u κ _), le_rfl]

/-- Enough random shifts of a large set do. -/
theorem shiftsCover (large : m * t < K * (unif _).pr (A · = true) ^ t) : ShiftsCover t K A := by
  have missed (r : Fin t → Fin m → Bool) :
      (((unif (Fin t → Fin m → Bool)).iid (Fin K)).pr fun u => ∀ κ, ¬∀ i, A (u κ i + r i) = true) ≤
        Real.exp (-(K * (unif _).pr (A · = true) ^ t)) := by
    rw [Law.pr_iid_forall _ fun u : Fin t → Fin m → Bool => ¬∀ i, A (u i + r i) = true, Law.pr_not, pr_shift,
      Fintype.card_fin]
    exact Real.one_sub_pow_le_exp_neg_mul (pow_le_one₀ (Law.pr_nonneg _ _) (Law.pr_le_one _ _)) K
  have few : (Fintype.card (Fin t → Fin m → Bool) : ℝ) < Real.exp (K * (unif _).pr (A · = true) ^ t) := calc
    _ = (2 : ℝ) ^ (m * t) := by simp [pow_mul]
    _ ≤ Real.exp 1 ^ (m * t) := pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le _
    _ < _ := by rwa [← Real.exp_nat_mul, Real.exp_lt_exp, mul_one, Nat.cast_mul]
  by_contra never
  refine ((Law.pr_exists_le_card_mul_const _ missed).trans_lt ?_).ne (Law.pr_eq_one _ fun u => ?_)
  · rwa [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  · simpa using not_exists.1 never u

/-- With `t = 5 j` and `K = 2 ^ t`, where `j` is about `log m`, the test tells the density 2/3 from 1/3. -/
theorem shiftsCover_gap {j : ℕ} (enough : 5 * m + 1 < 2 ^ j) (A : (Fin m → Bool) → Bool) :
    (2 / 3 ≤ (unif _).pr (A · = true) → ShiftsCover (5 * j) (2 ^ (5 * j)) A) ∧
      ((unif _).pr (A · = true) ≤ 1 / 3 → ¬ShiftsCover (5 * j) (2 ^ (5 * j)) A) := by
  refine ⟨fun dense => shiftsCover ?_, fun sparse => not_shiftsCover ?_⟩ <;> rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  · have count : m * (5 * j) < 2 ^ j * 2 ^ j :=
      (mul_assoc m 5 j).ge.trans_lt (Nat.mul_lt_mul'' (by omega) Nat.lt_two_pow_self)
    calc _ < (2 * 2 : ℝ) ^ j := by rw [mul_pow]; exact_mod_cast count
      _ ≤ ((2 * (2 / 3)) ^ 5 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      _ ≤ _ := by rw [← pow_mul]; gcongr
  · exact pow_lt_one₀ (mul_nonneg zero_le_two (Law.pr_nonneg _ _)) (by linarith) (by rintro h; simp_all)

/-- Approximate majority is in AC⁰, with quasi-polynomial size. -/
theorem exists_approximate_majority : ∃ s, PolyBounded s ∧ ∀ m, ∃ f : ((Fin m → Bool) → Bool) → Bool,
    InSizeDepth .andOr f (2 ^ s m) 4 ∧ ∀ A b, 2 / 3 ≤ (unif _).pr (A · = b) → f A = b := by
  obtain ⟨j, poly, poly', enough⟩ :
      ∃ j, PolyBounded j ∧ (PolyBounded fun m => 2 ^ (5 * j m)) ∧ ∀ m, 5 * m + 1 < 2 ^ j m := by
    refine ⟨fun m => Nat.log 2 (5 * m + 1) + 1, by fun_prop,
      .mono (g := fun m => ((5 * m + 1) * 2) ^ 5) (by fun_prop) fun m => ?_, fun m => Nat.lt_pow_succ_log_self one_lt_two _⟩
    rw [pow_mul', pow_succ 2]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (by omega))) 5
  -- Each of the four quantifiers of the test is a level of gates.
  have circuit (m t K : ℕ) : InSizeDepth .andOr (fun A => decide (ShiftsCover (m := m) t K A))
      (2 ^ (m * t * K + (m * t + (K + (t + 1) + 1) + 1) + 1)) 4 :=
    (inSizeDepth_any_two_pow (by simp [pow_mul]) fun u : Fin K → Fin t → Fin m → Bool =>
      inSizeDepth_all_two_pow (by simp [pow_mul]) fun r : Fin t → Fin m → Bool =>
      inSizeDepth_any_two_pow (by simpa using Nat.lt_two_pow_self.le) fun κ : Fin K =>
      inSizeDepth_all_two_pow (b := t) (s := 0) (by simpa using Nat.lt_two_pow_self.le) fun i : Fin t =>
      .input (u κ i + r i)).congr fun A => by simp only [decide_eq_true_eq]
  refine ⟨_, ?_, fun m => ⟨_, circuit m (5 * j m) (2 ^ (5 * j m)), ?_⟩⟩
  · fun_prop
  · rintro A (_ | _) likely
    · simp only [← Bool.not_eq_true, Law.pr_not] at likely
      exact decide_eq_false ((shiftsCover_gap (enough m) A).2 (by linarith))
    · exact decide_eq_true ((shiftsCover_gap (enough m) A).1 likely)

theorem shallowClass_BPP : ShallowClass p BPPWith := by
  classical
  obtain ⟨s, bounded, majority⟩ := exists_approximate_majority
  choose f small correct using majority
  refine ShallowClass.comp
    (C := fun V => {L | ∃ c, ∀ x, 2 / 3 ≤ coinProb (poly c x.length) fun r => encode (x, r) ∈ V ↔ x ∈ L})
    ⟨ℕ, inferInstance, fun c V => {x | f (poly c x.length) (fun r => decide (encode (x, List.ofFn r) ∈ V)) = true},
      fun c => ?_, ?_⟩ shallowClass_P
  · exact shallow_of_quantifier (m := poly c) (by unfold poly; fun_prop) bounded
      (fun m => (small m).mono_gates fun _ => GateSet.andOr.andOrMod) fun _ _ => Iff.rfl
  · rintro V L ⟨c, likely⟩
    refine ⟨c, Set.ext fun x => ?_⟩
    rw [Set.mem_ofPred_eq, correct _ _ (decide (x ∈ L)) (by simpa only [coinProb_eq_pr, decide_eq_decide] using likely x),
      decide_eq_true_eq]

end Forrelation
