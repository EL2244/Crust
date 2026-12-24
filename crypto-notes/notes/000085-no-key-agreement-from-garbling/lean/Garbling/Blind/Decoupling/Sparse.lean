import Garbling.Blind.Decoupling.Indicators
import Garbling.Blind.Decoupling.Symmetry

/-!
# A sparse crowd

If each view holds each query with a probability far below one over the number of seats, then the crowd misses any small
set that was chosen without looking at it, and no query is held by many views. So after the learning no weight is much
above one over the number of seats.
-/

noncomputable section
namespace Garbling.Blind
open Classical

/-- Some query of `A` is in `X`. -/
def Meets (A : Finset Query) (X : Query → Prop) : Prop := ∃ q ∈ A, X q

theorem Meets.mono {A A' : Finset Query} {X X' : Query → Prop} (h : Meets A X) (sub : A ⊆ A') (imp : ∀ q, X q → X' q) :
    Meets A' X' := h.imp fun _ h => ⟨sub h.1, imp _ h.2⟩

/-- A set of `n` queries is unlikely to meet a random set of light ones. This is (4) of the paper. -/
theorem pr_meets_le {α : Type} {μ : Law α} {X : α → Query → Prop} {ε : ℝ} (light : ∀ q, μ.pr (X · q) ≤ ε)
    {A : Finset Query} {n : ℕ} (small : A.card ≤ n) : (μ.pr fun a => Meets A (X a)) ≤ n * ε :=
  (μ.pr_exists_mem_le_card_mul A fun q _ => light q).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 small) ((μ.pr_nonneg _).trans (light (.hash []))))

namespace Crowd
variable (K : Crowd) (X : K.View → Query → Prop)

/-- The number of seats. -/
def size : ℕ := 2 * (K.d + K.G + K.M)

/-- A view has each query in its set `X` with probability at most `ε`. -/
def Sparse (ε : ℝ) : Prop := ∀ p q, (K.law p).pr (X · q) ≤ ε

/-- More than `m` views have a query in common. -/
def Crowded (m : ℕ) (v : K.Seat → K.View) : Prop := ∃ q, m < (Finset.univ.filter fun k => X (v k) q).card

variable {K X} {ε ρ : ℝ} {n m : ℕ}

theorem card_seat : Fintype.card K.Seat = K.size := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, size, Nat.add_assoc]
  rfl

theorem Sparse.nonneg (h : K.Sparse X ε) : 0 ≤ ε := (Law.pr_nonneg _ _).trans (h .alice (.hash []))

/-- A view is unlikely to meet a small set that does not depend on it, whatever else is known about the other views. -/
theorem Sparse.pr_and_meets_le (h : K.Sparse X ε) (l : K.Seat) {E : (K.Seat → K.View) → Prop}
    {A : (K.Seat → K.View) → Finset Query} (small : ∀ v, (A v).card ≤ n) (hE : ∀ v w, E (Function.update v l w) ↔ E v)
    (hA : ∀ v w, E v → A (Function.update v l w) = A v) :
    (K.views.pr fun v => E v ∧ Meets (A v) (X (v l))) ≤ K.views.pr E * (n * ε) := by
  rw [Law.pr_pi_update _ l, Law.pr_eq _ E, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun v => ?_
  by_cases e : E v
  · simpa only [hE, hA v _ e, e, true_and, Function.update_self, ite_true, one_mul] using pr_meets_le (h l.1) (small v)
  · simp [hE, e]

/-- The seats in `S` are unlikely to meet a small set that does not depend on them. -/
theorem Sparse.pr_exists_meets_le (h : K.Sparse X ε) (S : Finset K.Seat) {A : (K.Seat → K.View) → Finset Query}
    (small : ∀ v, (A v).card ≤ n) (indep : ∀ l ∈ S, ∀ v w, A (Function.update v l w) = A v) :
    (K.views.pr fun v => ∃ l ∈ S, Meets (A v) (X (v l))) ≤ S.card * (n * ε) :=
  K.views.pr_exists_mem_le_card_mul S fun l hl => by
    simpa using h.pr_and_meets_le l (E := fun _ => True) small (fun _ _ => Iff.rfl) fun v w _ => indep l hl v w

/-- The same, for any number of seats. -/
theorem Sparse.pr_meets_le (h : K.Sparse X ε) (S : K.Seat → Prop) {A : (K.Seat → K.View) → Finset Query}
    (small : ∀ v, (A v).card ≤ n) (indep : ∀ l, S l → ∀ v w, A (Function.update v l w) = A v) :
    (K.views.pr fun v => ∃ l, S l ∧ Meets (A v) (X (v l))) ≤ K.size * (n * ε) := by
  have := h.pr_exists_meets_le (Finset.univ.filter S) small (by simpa only [Finset.mem_filter_univ])
  simp only [Finset.mem_filter_univ] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_le_univ _).trans card_seat.le))
    (mul_nonneg n.cast_nonneg h.nonneg))

/-! ## No query is held by many views -/

/-- Apply Markov's inequality to two to the number of holders, and take a union bound over the possible queries `U`. -/
theorem Sparse.pr_crowded_le (h : K.Sparse X ε) (sparse : 2 * K.size * ε ≤ 1) {U : Finset Query}
    (within : ∀ p, ∀ w ∈ (K.law p).support, ∀ q, X w q → q ∈ U) (m : ℕ) :
    K.views.pr (K.Crowded X m) ≤ U.card * (2 / 2 ^ m) := by
  have growth : ∏ _k : K.Seat, (1 + ε) ≤ 2 := (Real.prod_one_add_le_exp_sum _ fun _ => h.nonneg).trans <| by
    rw [← Real.le_log_iff_exp_le two_pos, Finset.sum_const, Finset.card_univ, card_seat, nsmul_eq_mul]
    linarith [Real.log_two_gt_d9]
  refine le_trans (Law.pr_mono_support _ ?_) (K.views.pr_exists_mem_le_card_mul U
    (E := fun q v => (2 : ℝ) ^ m ≤ ∏ k, if X (v k) q then 2 else 1) fun q _ => ?_)
  · rintro v hv ⟨q, many⟩
    obtain ⟨k, hk⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt many)
    refine ⟨q, within _ _ (Law.mem_support_pi.1 hv k) q (Finset.mem_filter.1 hk).2, ?_⟩
    rw [← Finset.prod_filter, Finset.prod_const]
    exact pow_le_pow_right₀ (by norm_num) many.le
  · refine (Law.pr_ge_le _ (fun v => by positivity) (by positivity)).trans
      (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [Law.ex_pi_prod (fun k : K.Seat => K.law k.1) fun _ w => if X w q then 2 else 1]
    refine (Finset.prod_le_prod₀ (fun k _ => Law.ex_nonneg _ _ fun _ => by positivity) fun k _ => ?_).trans growth
    rw [Law.ex_ite]; linarith [h k.1 q]

theorem sum_hidden_le {v : K.Seat → K.View} (h : ¬K.Crowded X m v) (p : Party) (q : Query) :
    (∑ g, if X (v (K.hidden p g)) q then 1 else 0 : ℝ) ≤ m := by
  rw [Finset.sum_boole]
  refine Nat.cast_le.2 (le_trans (Finset.card_le_card_of_injOn (K.hidden p) (fun g hg => ?_) fun _ _ _ _ e => ?_)
    (not_lt.1 fun lt => h ⟨q, lt⟩))
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hg).2⟩
  · simpa using e

/-- A small set of queries meets few of the hidden views. -/
theorem sum_meets_le {v : K.Seat → K.View} (calm : ¬K.Crowded X m v) (p : Party) {A : Finset Query}
    (small : A.card ≤ n) : ∑ g, indicator (Meets A (X (v (K.hidden p g)))) ≤ n * m :=
  (Finset.sum_le_sum fun g _ => indicator_exists_le A (X (v (K.hidden p g)))).trans
    (Finset.sum_comm.trans_le (sum_few_le small m.cast_nonneg fun q _ => sum_hidden_le calm p q))

/-- **No weight ends up much above `1 / G`,** because the posterior weight of a query is the expected fraction of the
hidden views that hold it. This does the work of rule (D4)(ii). -/
theorem pr_weight_gt_le (room : m + 1 ≤ K.G * ρ) (t : ℕ) :
    (K.sample.pr fun ω => ∃ p q, ρ < ((K.record t ω).posterior p).pr (X · q)) ≤ K.G * K.views.pr (K.Crowded X m) := by
  have total : (K.sample.ex fun ω => (K.sample.cond (K.record t · = K.record t ω)).pr fun ω => K.Crowded X m ω.1) =
      K.views.pr (K.Crowded X m) :=
    (K.sample.ex_ex_cond (K.record t) fun _ ω => if K.Crowded X m ω.1 then 1 else 0).trans
      (K.views.ex_congr fun v => K.table.ex_const (if K.Crowded X m v then 1 else 0))
  rw [← total, ← Law.ex_const_mul]
  refine Law.pr_le_ex _ (fun _ => mul_nonneg (Nat.cast_nonneg _) (Law.pr_nonneg _ _)) fun ω ⟨p, q, heavy⟩ => ?_
  have count := (K.sample.cond (K.record t · = K.record t ω)).ex_mono
    (φ := fun ω => ∑ g, if X (ω.1 (K.hidden p g)) q then 1 else 0)
    (ψ := fun ω => m + K.G * if K.Crowded X m ω.1 then 1 else 0) fun ω => by
      by_cases h : K.Crowded X m ω.1
      · refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun g _ => by split_ifs <;> norm_num).trans ?_
        simp [h]
      · simpa only [h, ite_false, mul_zero, add_zero] using sum_hidden_le h p q
  have each (g : Fin K.G) :=
    congrArg (·.pr (X · q)) (cond_map_seat (t := t) (ω := ω) (k := K.hidden p g) not_isOpen_hidden)
  simp only [Law.pr_map] at each
  simp only [Law.ex_sum, Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq, each, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at count
  linarith [mul_le_mul_of_nonneg_left heavy.le (Nat.cast_nonneg K.G)]

end Crowd
end Garbling.Blind
