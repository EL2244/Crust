import QuantumEvenMansour.Dependent.CycleTies
import QuantumEvenMansour.Dependent.Expansion
import QuantumEvenMansour.Cycle

/-! # The cyclic case with dependent round keys (Section 13.2)

The transcript, which is the paper's round 0, is kept as the last table of the database, so the bad keys take it into
account. It is not expanded. -/

noncomputable section
namespace QuantumEvenMansour.Dependent
open Finset Equiv Ties Cycle
open Fintype (card)
open scoped BigOperators
variable {X Key ι κ : Type} [Fintype X] [DecidableEq X] [Fintype Key] [Nonempty Key] {r w t : ℕ} {η : ℝ}

/-- The component of a state with the transcript `τ`. -/
def slice {β : Type} (h : Database (Fin (r + 1)) X → β) (τ : Table X) : Database (Fin r) X → β := fun I => h (Fin.snoc I τ)

omit [DecidableEq X] in
theorem sum_slice (F : Database (Fin (r + 1)) X → ℝ) : ∑ τ, ∑ I, slice F τ I = ∑ J, F J :=
  (Fintype.sum_prod_type _).symm.trans ((Fin.snocEquiv fun _ => Table X).sum_comp F)

theorem bounded_slice [Fintype ι] {h : Database (Fin (r + 1)) X → ι → ℝ} (reach : Reachable t h) (τ : Table X) (i : ι)
    (I : Database (Fin r) X) (ne : slice h τ I i ≠ 0) : Bounded t I :=
  fun c => by simpa using reach.bounded i _ ne c.castSucc

/-- Points of the cipher's rounds, seen as points of the cycle. -/
def inCycle (x : ι → Point (Fin r) X) : ι → Point (Fin (r + 1)) X := fun i => ((x i).1.castSucc, (x i).2)

theorem slice_compressedQuery [Fintype ι] (x : ι → Point (Fin r) X) (φ : ι → X → ℝ) (h : Database (Fin (r + 1)) X → ι → ℝ)
    (τ : Table X) : compressedQuery x φ (slice h τ) = slice (compressedQuery (inCycle x) φ h) τ := by
  funext I i
  simp only [slice, inCycle, compressedQuery_apply, compress, Fin.snoc_update, Fin.snoc_castSucc, Function.update_self]

theorem expandState_classicalAt (x : κ → Bool × X) (h : Database (Fin (r + 1)) X → ι ⊕ κ → ℝ) (τ : Table X)
    (P : Fin r → Perm X) :
    classicalQuery x (fun τ => expandState (slice h τ) P) τ = expandState (slice (classicalAt (Fin.last r) x h) τ) P := by
  funext j
  obtain i | ⟨i, y⟩ := j <;> simp only [classicalQuery, expandState, slice, classicalAt, Fin.update_snoc_last, Fin.snoc_last]
  split_ifs
  · simp only [expand, sum_div, div_mul_eq_mul_div]
  · simp [expand]

theorem expandState_slice_start (v : ι → ℝ) (τ : Table X) (P : Fin r → Perm X) :
    expandState (slice (fun J => if J = fun _ => ∅ then v else 0) τ) P = if τ = ∅ then v else 0 := by
  refine Eq.trans (congrArg (expandState · P) (funext fun I => ?_)) (expandState_start _ P)
  have empty : (Fin.snoc I τ : Database (Fin (r + 1)) X) = (fun _ => ∅) ↔ I = (fun _ => ∅) ∧ τ = ∅ := by
    simp only [funext_iff, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
  simp only [slice, empty, ite_and]

/-- The state W† Good_K h of the paper. -/
def approximant (good : Key → Database (Fin (r + 1)) X → Prop) (h : Database (Fin (r + 1)) X → ι → ℝ) : Family Key X r ι :=
  fun K τ => expandState (slice (keep (good K) h) τ)

variable [AddCommGroup X]

/-- The bad keys are those of all the intervals of `w` rounds around the cycle. -/
abbrev CycleSetting (r w : ℕ) (k : Key → ℕ → X) :=
  Setting w (fun (a : Fin (r + 1)) i => Fin.ofNat (r + 1) (a + i)) fun a K i => k K ((a + i) % (r + 1))

/-- The risk of a tie at `x` for the amplitude `g`, summed over transcripts and databases. -/
def totalRisk (w : ℕ) (k : ℕ → X) (x : Bool × X) (g : Database (Fin (r + 1)) X → ℝ) : ℝ :=
  ∑ τ, ∑ I, slice g τ I ^ 2 * risk 0 w (fun _ => True) k x τ I

omit [DecidableEq X] in
theorem totalRisk_nonneg (k : ℕ → X) (x : Bool × X) (g : Database (Fin (r + 1)) X → ℝ) : 0 ≤ totalRisk w k x g :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) risk_nonneg

variable [Fintype ι] [Fintype κ] {s q : ℕ} {k : Key → ℕ → X} {R : Finset (Fin r)}
  {good : Key → Database (Fin (r + 1)) X → Prop} {h : Database (Fin (r + 1)) X → ι → ℝ} {φ : ι → X → ℝ}

/-! ## The approximants follow the attacker -/

/-- **Lemma 13.2** for a permutation query. -/
theorem cycle_follows_quantum (setting : CycleSetting r w k t η good) (reach : Reachable s h) (le : s + 2 ≤ t)
    (x : ι → Point (Fin r) X) (hφ : ∀ i y, |φ i y| ≤ 1) :
    len (approximant good (compressedQuery (inCycle x) φ h) - fun K τ => query x φ (approximant good h K τ)) ≤
      √(224 * 8 ^ r * η) := by
  have errors := mul_le_mul_of_nonneg_left (setting.expect_errors_le reach (by omega) (inCycle x) hφ)
    (show (0 : ℝ) ≤ 2 * 8 ^ r by positivity)
  rw [mul_expect] at errors
  refine Real.sqrt_le_sqrt (le_trans (expect_le_expect fun K _ => ?_) (errors.trans_eq (by ring)))
  have each (τ : Table X) := expandState_query (setting.few.mono le) (bounded_slice (reachable_keep (good K) reach) τ)
    (bounded_slice (reachable_keep (good K) (reachable_compressedQuery (inCycle x) hφ reach)) τ) x hφ
  rw [expect_sum_comm]
  refine (sum_le_sum fun τ _ => each τ).trans_eq ?_
  simp only [← mul_sum, sum_add_distrib, slice_compressedQuery, Fintype.card_fin]
  rw [sqDist, ← sum_slice (r := r), ← sum_slice (r := r)]
  rfl

/-- **Lemma 13.2** for a classical query. The transcript is not expanded, so only the bad keys cause an error. -/
theorem cycle_follows_classical {h : Database (Fin (r + 1)) X → ι ⊕ κ → ℝ} (setting : CycleSetting r w k t η good)
    (reach : Reachable s h) (lt : s < t) (x : κ → Bool × X) :
    len (approximant good (classicalAt (Fin.last r) x h) - fun K τ P => classicalQuery x (approximant good h K · P) τ) ≤
      √(8 ^ r * η) := by
  have error := mul_le_mul_of_nonneg_left (commutes_classicalAt setting.rule (reach.mono lt.le) (Fin.last r) x)
    (show (0 : ℝ) ≤ 8 ^ card (Fin r) by positivity)
  rw [mul_expect] at error
  refine Real.sqrt_le_sqrt (le_trans (expect_le_expect fun K _ => ?_) (error.trans_eq (by rw [Fintype.card_fin])))
  simp only [Pi.sub_apply, approximant, expandState_classicalAt]
  rw [expect_sum_comm, sqDist, ← sum_slice, mul_sum]
  exact sum_le_sum fun τ _ => expandState_lipschitz (setting.few.mono lt)
    (bounded_slice (reachable_keep (good K) (reachable_classicalAt _ x reach)) τ)
    (bounded_slice (reachable_classicalAt _ x (reachable_keep (good K) reach)) τ)

/-! ## On the approximants a query seldom upsets a vote -/

/-- Two paths, joined by the transcript, inherit the setting. -/
theorem safe_cycle (setting : CycleSetting r w k t η good) {I : Database (Fin r) X} {τ : Table X}
    (bounded : Bounded t (Fin.snoc I τ : Database (Fin (r + 1)) X)) :
    Safe w t η (fun _ => True) (unroll I τ) (fun K => unrollKeys r (k K)) (good · (Fin.snoc I τ)) := by
  have hw := setting.three_le
  refine ⟨setting.one_le, setting.few.sq_le, setting.inv_le, fun _ => bounded _, fun _ _ _ => trivial, fun i _ _ v => ?_,
    fun a _ x => ?_⟩
  · simpa only [Fin.val_ofNat, Nat.mod_add_mod, unrollKeys] using setting.unlikely (Fin.ofNat _ i) 1 one_pos (by omega) v
  · refine le_trans (Law.pr_mono _ fun K h => ⟨h.1, long_congr h.2 fun i _ => ?_⟩)
      (setting.rule.few_long _ bounded (Fin.ofNat _ a) x)
    have same : (a + i) % (r + 1) = (a % (r + 1) + i) % (r + 1) := (Nat.mod_add_mod _ _ _).symm
    exact ⟨congrArg (Fin.snoc (α := fun _ => Table X) I τ) (Fin.ext same), congrArg (k K) same⟩

/-- **Proposition 12.4** for the cycle. Once the bad keys are discarded, the risk of a tie is O(η / N). -/
theorem cycle_risk (setting : CycleSetting r w k t η good) (reach : Reachable t h) (x : ι → Bool × X) :
    𝔼 K : Key, ∑ i, card X * totalRisk w (k K) (x i) (keep (good K) h · i) ≤ riskFactor 0 r * η := by
  have hN : (0 : ℝ) < card X := Nat.cast_pos.2 Fintype.card_pos
  rw [expect_sum_comm]
  refine le_trans (b := ∑ i, sqLen (h · i) * (riskFactor 0 r * η)) (sum_le_sum fun i _ => ?_) ?_
  · have := draw_key_last (g := fun p : Table X × Database (Fin r) X => h (Fin.snoc p.2 p.1) i)
      fun p ne => expect_risk_le 0 (x i) setting.pos (safe_cycle setting (reach.bounded i _ ne))
    simp only [sqLen, Fintype.sum_prod_type] at this
    rw [← mul_expect, ← le_div_iff₀' hN, mul_div_assoc, sqLen, ← sum_slice]
    simpa only [totalRisk, slice, keep_apply] using this
  · rw [← sum_mul]
    exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) setting.nonneg) (sum_comm.trans_le reach.sum_sqLen_le)

/-- **Lemma 13.4**, combined with Proposition 12.4. The majorities commute with a permutation query up to an error of
O(√η). -/
theorem cycle_queryError (setting : CycleSetting r w k t η good) (centered : Centered w R) (reach : Reachable t h)
    (x : ι → Point (Fin r) X) (hφ : ∀ i y, |φ i y| ≤ 1) :
    (size fun K i => queryError (k K) R (x i) (φ i) (amplitude k (approximant good h) K i)) ≤
      √(4 * walkFactor r * (riskFactor 0 r * η)) := by
  have hN : (0 : ℝ) < card X := Nat.cast_pos.2 Fintype.card_pos
  have rare := mul_le_mul_of_nonneg_left (cycle_risk setting reach fun i => (x i).2)
    (show (0 : ℝ) ≤ 4 * walkFactor r by positivity)
  rw [mul_expect] at rare
  refine Real.sqrt_le_sqrt (le_trans (expect_le_expect fun K _ => ?_) rare)
  rw [mul_sum]
  refine sum_le_sum fun i _ => (total_queryError_le centered.odd (hφ i)
    (fun e τ => upset (k K) R (x i) e (slice (keep (good K) h) τ · i))
    (B := walkFactor r / card X * totalRisk w (k K) (x i).2 (keep (good K) h · i))
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hN.le) (totalRisk_nonneg _ _ _))
    (fun e τ => commutator_eq_upset centered.three _ _ _ e _) fun e ne => ?_).trans_eq (by field_simp)
  rw [totalRisk, mul_sum]
  exact sum_le_sum fun τ _ => expect_upset_sq_le _ _ τ setting.few centered ne
    (bounded_slice (reachable_keep (good K) reach) τ i)

/-- **Lemma 13.3**, combined with Proposition 12.4. The majority of the pair that a classical query adds moves the state by
O(√η). -/
theorem cycle_classicalError {h : Database (Fin (r + 1)) X → ι ⊕ κ → ℝ} (setting : CycleSetting r w k t η good)
    (centered : Centered w R) (reach : Reachable t h) (x : κ → Bool × X) :
    (size fun K (p : κ × X) => classicalError (k K) R (x p.1) p.2 (amplitude k (approximant good h) K (.inr p.1))) ≤
      √(4 * walkFactor r * (riskFactor 0 r * η)) := by
  have factor : (0 : ℝ) ≤ 4 * walkFactor r := by positivity
  have rare := mul_le_mul_of_nonneg_left (cycle_risk setting reach (Sum.elim (fun _ => (false, 0)) x)) factor
  rw [mul_expect] at rare
  refine Real.sqrt_le_sqrt (le_trans (expect_le_expect fun K _ => ?_) rare)
  have each (i : κ) : ∑ y, total (classicalError (k K) R (x i) y (amplitude k (approximant good h) K (.inr i))) ≤
      card X * (4 * walkFactor r * totalRisk w (k K) (x i) (keep (good K) h · (.inr i))) := by
    refine total_classicalError_le centered.odd (mul_nonneg factor (totalRisk_nonneg _ _ _)) fun e ne => ?_
    rw [totalRisk, mul_sum]
    exact sum_le_sum fun τ _ => expect_moved_sq_le (k K) (x i) τ setting.few centered ne
      (bounded_slice (reachable_keep (good K) reach) τ (.inr i))
  rw [mul_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
  exact le_add_of_nonneg_of_le
    (sum_nonneg fun _ _ => mul_nonneg factor (mul_nonneg (Nat.cast_nonneg _) (totalRisk_nonneg _ _ _)))
    (sum_le_sum fun i _ => (each i).trans (mul_left_comm _ _ _).le)

/-! ## The hybrid argument applies -/

/-- A constant that is at least each of the four above. -/
def cycleFactor (r : ℕ) : ℝ := max (224 * 8 ^ r) (4 * walkFactor r * riskFactor 0 r)

/-- The approximants of all the states of compressed oracle experiments. -/
def cycleTracking (setting : CycleSetting r w k (2 * q) η good) (centered : Centered w R) :
    Tracking k R q √(cycleFactor r * η) :=
  have weaken {C : ℝ} (le : C ≤ cycleFactor r) : √(C * η) ≤ √(cycleFactor r * η) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right le setting.nonneg)
  have votes : √(4 * walkFactor r * (riskFactor 0 r * η)) ≤ √(cycleFactor r * η) := by
    rw [← mul_assoc]; exact weaken (le_max_right _ _)
  { Mem := fun t ι _ f => ∃ h, Reachable (2 * t) h ∧ f = approximant good h
    start := fun t ι _ v hv =>
      ⟨_, .start _ v hv, by funext K τ P; rw [approximant, keep_start (setting.rule.empty K), expandState_slice_start]⟩
    map := by
      rintro t ι κ _ _ f M hM ⟨h, reach, rfl⟩
      refine ⟨_, reachable_control (M := fun J => M (J (Fin.last r))) (fun _ => hM _) reach, ?_⟩
      funext K τ P
      rw [approximant, approximant, keep_control, ← expandState_control]
      exact congrArg (expandState · P) (funext fun I => by simp only [slice, control, Fin.snoc_last])
    quantumStep := by
      rintro t ι _ f x φ lt hφ ⟨h, reach, rfl⟩
      exact ⟨⟨_, ⟨_, reachable_compressedQuery (inCycle x) hφ reach, rfl⟩,
          (cycle_follows_quantum setting reach (by omega) x hφ).trans (weaken (le_max_left _ _))⟩,
        (cycle_queryError setting centered (reach.mono (by omega)) x hφ).trans votes⟩
    classicalStep := by
      rintro t ι κ _ _ f x lt ⟨h, reach, rfl⟩
      have smaller : (8 : ℝ) ^ r ≤ cycleFactor r := le_max_of_le_left (le_mul_of_one_le_left (by positivity) (by norm_num))
      exact ⟨⟨_, ⟨_, (reachable_classicalAt (Fin.last r) x reach).mono (by omega), rfl⟩,
          (cycle_follows_classical setting reach (by omega) x).trans (weaken smaller)⟩,
        (cycle_classicalError setting centered (reach.mono (by omega)) x).trans votes⟩ }

/-- The error of one query to a cycle, in units of √η. -/
def cycleCost (r : ℕ) : ℝ := 6 * √(cycleFactor r) + 2

/-- With three swap rounds in the middle and a rule for the bad keys, each query costs O(√η). -/
theorem cycle_secure (setting : CycleSetting r w k (2 * q) η good) (centered : Centered w R) :
    CycleSecure k r q (cycleCost r * q * √η) := by
  have hN : (0 : ℝ) < card X := Nat.cast_pos.2 Fintype.card_pos
  have small : 4 * q ^ 2 ≤ card X := le_of_eq_of_le (by ring) setting.few.sq_le
  have collisions : (q : ℝ) / card X ≤ √η := by
    have : (q : ℝ) ^ 2 / card X ≤ 1 := (div_le_one hN).2 (by exact_mod_cast (by omega : q ^ 2 ≤ card X))
    exact Real.le_sqrt_of_sq_le
      (le_of_eq_of_le (by ring) ((mul_le_of_le_one_left (one_div_pos.2 hN).le this).trans setting.inv_le))
  refine ((cycleTracking setting centered).secure centered.odd (Real.sqrt_nonneg _) small).weaken ?_
  rw [Real.sqrt_mul' _ setting.nonneg, cycleCost, show (2 * q ^ 2 / card X : ℝ) = 2 * (q * (q / card X)) by ring]
  linarith [mul_le_mul_of_nonneg_left collisions (Nat.cast_nonneg (α := ℝ) q)]

end QuantumEvenMansour.Dependent
