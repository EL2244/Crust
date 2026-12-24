import SumOfPermutations.AddingUp.Exact
import SumOfPermutations.AddingUp.Stopping
import SumOfPermutations.Divergence.Answer
import Shared.Probability.Concentration.SubGaussian

/-!
# The chain rule and Pinsker's inequality (Section 12.4)

At a position, let `R` and `I` be the probabilities that the distinguisher goes on to accept in the real and in the ideal
world. Pay `exp t` if it accepts and 1 otherwise. The *gap* `t R - ln (1 + (exp t - 1) I)` is the mean logarithm of the
real payoff, less the logarithm of the mean ideal payoff. It is zero at the end, and a query lowers it on average by at
most the divergence of the answer: this is the chain rule. Hoeffding's lemma then turns the gap at the start into the
advantage: this is Pinsker's inequality.
-/

noncomputable section
namespace SumOfPermutations
open Finset Cryptography
open Function (update)
open Real (exp log)
variable {Γ : Graph} {K : Type} [Fintype K] [DecidableEq K] {P : Params Γ} {i j : ℕ} {m : ℝ}

/-- Changing the law of one of several independent samples. -/
theorem ex_pi_comp_update {σ Ω : Type} (μ : σ → Law Ω) (S : K → σ) (k : K) (s : σ) (φ : (K → Ω) → ℝ) :
    (Law.pi fun k' => μ (update S k s k')).ex φ =
      (μ s).ex fun a => (Law.pi fun k' => μ (S k')).ex fun ω => φ (update ω k a) := by
  rw [show (fun k' => μ (update S k s k')) = update (fun k' => μ (S k')) k (μ s) from Function.comp_update μ S k s,
    Law.pi_update]
  exact Law.ex_comm _ (μ s) _

theorem Timed.belief_empty : (empty : Timed Γ).belief = unif _ := by
  rw [unif_fun]
  refine congrArg Law.pi (funext fun x => (ite_eq_left ?_).trans (Law.eq_unif_of_mass_eq fun z z' => ?_))
  · simp [View.fresh, empty, View.empty, Table.inputs]
  · simp only [unseen, Law.mass_ofMass, empty]

/-- The tables after an answer under the key `k`. -/
def record (T : K → Table Γ) (k : K) : Answer Γ → K → Table Γ
  | .inl _ => T
  | .inr e => update T k (insert e (T k))

namespace Position
variable (C : Position Γ K)

def tables (k : K) : Table Γ := (C.state k).view.table

/-- The probability that the distinguisher goes on to accept in the real world. -/
def real : ℝ := (Law.pi fun k => (C.state k).view.posterior).pr fun π => C.rest.run (realOracle π) = true

/-- The probability that the distinguisher goes on to accept in the ideal world. -/
def ideal : ℝ := (Law.pi fun k => (C.state k).belief).ex fun F => exactAccept F C.rest C.tables

theorem ex_step_real (hC : ∀ k, (C.state k).view.Valid) : C.step.ex real = C.real := by
  obtain ⟨D, S⟩ := C
  obtain ⟨b, rfl⟩ | ⟨k, c, next, rfl⟩ := D.cases
  · rfl
  have reply (π : K → Matching Γ) : realOracle π (c.under k) = (π k).reply c := by cases c <;> rfl
  simp only [step_ask, move, Law.ex_bind, Law.ex_map, real, Law.pr_eq, ex_pi_comp_update fun s : Timed Γ => s.view.posterior]
  simp only [Timed.after, Law.ex_const] at hC ⊢
  rw [(hC k).ex_after c fun r a => (Law.pi fun k => (S k).view.posterior).ex fun π =>
    if (next r).run (realOracle (update π k a)) = true then 1 else 0, Law.ex_comm, eq_comm, Law.ex_pi_update _ k]
  simp only [QueryAlg.run, reply, Function.update_self]

/-- Proposition 12.4, with the rest of the interaction as the payoff. The other keys are independent, and are averaged
out. -/
theorem ex_move_log_le {S : K → Timed Γ} {k : K} {c : Query Γ} {next : Answer Γ → Distinguisher Γ K} (hm : 0 ≤ m)
    (early : (S k).Early P) (good : (S k).Good P) (room : RoomFor (i + 1) fun k => (S k).view.table)
    (short : ∀ r, (next r).AtMost i) (nonneg : ∀ C ∈ (move S k c next).support, 0 ≤ C.ideal) :
    ((move S k c next).ex fun C => log (1 + m * C.ideal)) ≤
      log (1 + m * ideal ⟨.ask (c.under k) next, S⟩) + (S k).loss P := by
  let T (k : K) := (S k).view.table
  let value (F : Γ.X → Γ.Z) (r : Answer Γ) : ℝ :=
    (Law.pi fun k => (S k).belief).ex fun others => exactAccept (update others k F) (next r) (record T k r)
  have later (π : Matching Γ) (τ : ℝ) :
      ideal ⟨next (π.reply c), update S k ((S k).after c π τ)⟩ = ((S k).after c π τ).belief.ex (value · (π.reply c)) := by
    have new : tables ⟨next (π.reply c), update S k ((S k).after c π τ)⟩ = record T k (π.reply c) := by
      refine (Function.comp_update (fun s : Timed Γ => s.view.table) S k _).trans ?_
      cases c
      exacts [Function.update_eq_self k T, rfl]
    rw [ideal, new]
    exact ex_pi_comp_update Timed.belief S k _ _
  have now : ((S k).belief.ex fun F => (T k).idealMean F (fun r => 1 + m * max 0 (value F r)) c) ≤
      1 + m * ideal ⟨.ask (c.under k) next, S⟩ := by
    rw [ideal, Law.ex_pi_update _ k, Law.ex_comm, ← Law.ex_const_mul, ← (S k).belief.ex_const 1, ← Law.ex_add, Law.ex_const]
    refine Law.ex_mono _ fun F => ?_
    obtain x | a := c
    · have nonneg (y : Γ.Y) : 0 ≤ value F (.inl y) :=
        Law.ex_nonneg _ _ fun _ => (room.exactAccept_mem _ ((short _).mono i.le_succ)).1
      simp only [Table.idealMean, max_eq_right (nonneg _), Query.under, Sum.map_inl, exactAccept, Function.update_self]
      rfl
    have term (e : Entry Γ) : (T k).chance F a e * (1 + m * max 0 (value F (.inr e))) =
        (T k).chance F a e + m * ((T k).chance F a e * value F (.inr e)) := by
      by_cases possible : (T k).chance F a e = 0
      · simp [possible]
      rw [max_eq_right (show 0 ≤ value F (.inr e) from Law.ex_nonneg _ _ fun _ =>
        ((room.update ((room k).1.insert_of_chance (room.sparse k) possible)).exactAccept_mem _ (short _)).1)]
      ring
    simp only [Table.idealMean, term, sum_add_distrib, ← mul_sum]
    refine add_le_add ((room k).1.sum_chance_le_one F a) (le_of_eq (congrArg _ ?_))
    simp only [Query.under, Sum.map_inr, exactAccept, Function.update_self, Law.ex_sum, Law.ex_const_mul]
    rfl
  have divergence := Real.log_le_log (Real.exp_pos _)
    ((early.answer_divergence good c (fun F r => 1 + m * max 0 (value F r)) fun _ _ => by positivity).trans now)
  rw [Real.log_exp, sub_le_iff_le_add] at divergence
  refine le_trans ((S k).view.posterior.ex_mono_support fun π hπ => Γ.clock.ex_mono_support fun τ hτ => ?_) divergence
  have pos := nonneg _ (Law.mem_support_bind.2 ⟨π, hπ, Law.mem_support_map.2 ⟨τ, hτ, rfl⟩⟩)
  refine Real.log_le_log (by positivity) ?_
  rw [later, Law.ex_add, Law.ex_const, Law.ex_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Law.ex_mono _ fun _ => le_max_right _ _) hm)

open Classical in
/-- The gap between the two worlds. At a bad position we give up, and take its largest possible value. -/
def gap (P : Params Γ) (t : ℝ) : ℝ := if C.Good P then t * C.real - log (1 + (exp t - 1) * C.ideal) else t

end Position

namespace Distinguisher
variable {D : Distinguisher Γ K} {C : Position Γ K} {t : ℝ}

omit [Fintype K] in
theorem roomFor (hC : C ∈ (D.stage j).support) (hj : j + i = P.q) : RoomFor i C.tables := fun k => by
  have reached := reached (P := P) hC (by omega) k
  have size : (C.tables k).card + _ ≤ j := reached.size_le
  exact ⟨reached.valid.table, le_trans (by exact_mod_cast (by omega : (C.tables k).card + i ≤ P.q)) P.q_le⟩

theorem ideal_mem (hD : D.AtMost P.q) (hC : C ∈ (D.stage j).support) (hj : j ≤ P.q) : 0 ≤ C.ideal ∧ C.ideal ≤ 1 := by
  obtain ⟨i, hi⟩ := Nat.le.dest hj
  have mem (F : K → Γ.X → Γ.Z) := (roomFor hC hi).exactAccept_mem F (atMost_rest hC (hi ▸ hD))
  exact ⟨Law.ex_nonneg _ _ fun F => (mem F).1, Law.ex_le_const _ fun F => (mem F).2⟩

theorem le_gap (hD : D.AtMost P.q) (hC : C ∈ (D.stage j).support) (hj : j ≤ P.q) (ht : 0 ≤ t) :
    t * C.real - log (1 + (exp t - 1) * C.ideal) ≤ C.gap P t := by
  rw [Position.gap]
  split_ifs
  · rfl
  exact (sub_le_self _ (Real.log_nonneg (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.2 (Real.one_le_exp ht)) (ideal_mem hD hC hj).1)))).trans
    (mul_le_of_le_one_right ht (Law.pr_le_one _ _))

/-- One step of the chain rule. -/
theorem gap_le_step (hD : D.AtMost P.q) (hC : C ∈ (D.stage j).support) (hj : j < P.q) (ht : 0 ≤ t) {loss : ℝ}
    (nonneg : 0 ≤ loss) (h : ∀ k, (C.state k).Early P → (C.state k).Good P → (C.state k).loss P ≤ loss) :
    C.gap P t ≤ C.step.ex (·.gap P t) + loss := by
  have reached := reached hC hj.le
  have later {C' : Position Γ K} (h : C' ∈ C.step.support) : C' ∈ (D.stage (j + 1)).support :=
    Law.mem_support_bind.2 ⟨C, hC, h⟩
  by_cases good : C.Good P
  swap
  · exact le_add_of_le_of_nonneg (Law.const_le_ex_support _ fun C' hC' =>
      ((ite_eq_right good).trans (ite_eq_right (mt (Position.good_of_step reached hC') good)).symm).le) nonneg
  have chain : (C.step.ex fun C' => log (1 + (exp t - 1) * C'.ideal)) ≤ log (1 + (exp t - 1) * C.ideal) + loss := by
    obtain ⟨i, hi⟩ : ∃ i, j + (i + 1) = P.q := ⟨P.q - j - 1, by omega⟩
    obtain ⟨D', S⟩ := C
    obtain ⟨b, rfl⟩ | ⟨k, c, next, rfl⟩ := D'.cases
    · exact le_add_of_nonneg_right nonneg
    rw [Position.step_ask] at later ⊢
    exact (Position.ex_move_log_le (sub_nonneg.2 (Real.one_le_exp ht)) ((reached k).early hj) (good k) (roomFor hC hi)
      (atMost_rest (i := i + 1) hC (hi ▸ hD)) fun C' hC' => (ideal_mem hD (later hC') hj).1).trans
      (add_le_add le_rfl (h k ((reached k).early hj) (good k)))
  have next := C.step.ex_mono_support fun C' hC' => le_gap hD (later hC') hj ht
  rw [Law.ex_sub, Law.ex_const_mul, C.ex_step_real fun k => (reached k).valid] at next
  rw [Position.gap, ite_eq_left good]
  linarith

/-- When the distinguisher has finished, only a bad position has a gap. -/
theorem ex_gap_end (hD : D.AtMost P.q) : (D.stage P.q).ex (·.gap P t) = t * (D.stage P.q).pr (¬·.Good P) := by
  classical
  rw [Law.pr_eq, ← Law.ex_const_mul]
  refine Law.ex_congr_support _ fun C hC => ?_
  by_cases good : C.Good P
  · obtain ⟨b | _, S⟩ := C
    · cases b <;> simp [Position.gap, good, Position.real, Position.ideal, exactAccept]
    · exact (atMost_rest (i := 0) hC hD).elim
  · simp [Position.gap, good]

/-- **The chain rule and Pinsker's inequality,** for an interaction that stops at a bad transcript. If the divergences of
the answers add up to at most `2 B²` on average, then the advantage is at most `B` plus the probability of stopping. -/
theorem realAccept_le_of_divergence (hD : D.AtMost P.q) {loss : Position Γ K → ℝ} (nonneg : ∀ C, 0 ≤ loss C)
    (h : ∀ (C : Position Γ K) k, (C.state k).Early P → (C.state k).Good P → (C.state k).loss P ≤ loss C)
    {B : ℝ} (pos : 0 < B) (total : ∑ j ∈ range P.q, (D.stage j).ex loss ≤ 2 * B ^ 2) :
    realAccept D ≤ ((unif _).ex fun F => exactAccept F D fun _ => ∅) + B + (D.stage P.q).pr (¬·.Good P) := by
  have ht : 0 ≤ 4 * B := by linarith
  obtain ⟨C, start⟩ : ∃ C : Position Γ K, C = ⟨D, fun _ => .empty⟩ := ⟨_, rfl⟩
  have hC : C ∈ (D.stage 0).support := by simp [stage, start]
  have chain (j : ℕ) (hj : j ≤ P.q) :
      C.gap P (4 * B) ≤ (D.stage j).ex (·.gap P (4 * B)) + ∑ i ∈ range j, (D.stage i).ex loss := by
    induction j with
    | zero => simp [stage, start]
    | succ j ih =>
      have step := (D.stage j).ex_mono_support fun C hC => gap_le_step hD hC hj ht (nonneg C) (h C)
      rw [Law.ex_add] at step
      rw [sum_range_succ, stage, Law.ex_bind]
      linarith [ih (by omega)]
  have chain := (le_gap hD hC P.q.zero_le ht).trans (chain P.q le_rfl)
  rw [ex_gap_end hD] at chain
  obtain ⟨low, high⟩ := ideal_mem hD hC P.q.zero_le
  have hoeffding : log (1 + (exp (4 * B) - 1) * C.ideal) ≤ C.ideal * (4 * B) + (4 * B) ^ 2 / 8 :=
    (Real.log_le_iff_le_exp (by linarith [mul_nonneg (sub_nonneg.2 (Real.one_le_exp ht)) low])).2
      (by linarith [Real.one_sub_add_mul_exp_le low high (4 * B)])
  have real : C.real = realAccept D := by
    simp only [start, Position.real, Timed.empty, View.posterior_empty, realAccept, unif_fun]
  have ideal : C.ideal = (unif _).ex fun F => exactAccept F D fun _ => ∅ := by
    rw [unif_fun K, ← Timed.belief_empty, start]
    rfl
  rw [← real, ← ideal]
  exact le_of_mul_le_mul_left (by linarith) pos

end Distinguisher
end SumOfPermutations
