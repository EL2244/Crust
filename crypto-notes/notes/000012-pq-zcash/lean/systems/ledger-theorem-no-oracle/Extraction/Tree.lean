import Extraction.Basic
/-! The finite probability tree of a main line: runs, fork points, replays; lift, union bound, query budget. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems

/-- A probabilistic program as a finite tree. coin: any random step (parties, G', programmed answers, the
rest of a failed answer). sample q: a sampled query; fail is the branch g ≠ 0, fork the branch g = 0,
which goes on with the answer (lk, ρ). -/
inductive Tree (Qry Ans : Type) : Type where
  | leaf
  | coin (n : ℕ) (μ : Law (Fin n)) (next : Fin n → Tree Qry Ans)
  | sample (q : Qry) (fail : Tree Qry Ans) (fork : Ans → Tree Qry Ans)

/-- How a query is sampled: g = 0 with probability γ q, and then the answer has law law q. -/
structure Oracle (Qry Ans : Type) [Fintype Ans] where
  γ : Qry → ℝ
  γ0 : ∀ q, 0 ≤ γ q
  γ1 : ∀ q, γ q ≤ 1
  law : Qry → Law Ans

namespace Tree
variable {Qry Ans : Type} [Fintype Ans]

/-- Runs: paths from the root to a leaf. -/
def Run : Tree Qry Ans → Type
  | leaf => Unit
  | coin _ _ nx => Σ i, (nx i).Run
  | sample _ fl fk => fl.Run ⊕ Σ a, (fk a).Run
/-- Fork points: one for each sample node (none is the node at the top). -/
def Fork : Tree Qry Ans → Type
  | leaf => Empty
  | coin _ _ nx => Σ i, (nx i).Fork
  | sample _ fl fk => Option (fl.Fork ⊕ Σ a, (fk a).Fork)

noncomputable instance finRun : (t : Tree Qry Ans) → Fintype t.Run
  | leaf => inferInstanceAs (Fintype Unit)
  | coin _ _ nx => letI := fun i => finRun (nx i); inferInstanceAs (Fintype (Σ i, (nx i).Run))
  | sample _ fl fk => letI := finRun fl; letI := fun a => finRun (fk a)
      inferInstanceAs (Fintype (fl.Run ⊕ Σ a, (fk a).Run))
noncomputable instance finFork : (t : Tree Qry Ans) → Fintype t.Fork
  | leaf => inferInstanceAs (Fintype Empty)
  | coin _ _ nx => letI := fun i => finFork (nx i); inferInstanceAs (Fintype (Σ i, (nx i).Fork))
  | sample _ fl fk => letI := finFork fl; letI := fun a => finFork (fk a)
      inferInstanceAs (Fintype (Option (fl.Fork ⊕ Σ a, (fk a).Fork)))

/-- Probability of a run: the product of its edges. -/
noncomputable def prob (O : Oracle Qry Ans) : (t : Tree Qry Ans) → t.Run → ℝ
  | leaf, _ => 1
  | coin _ μ nx, ⟨i, H⟩ => μ.w i * prob O (nx i) H
  | sample q fl _, .inl H => (1 - O.γ q) * prob O fl H
  | sample q _ fk, .inr ⟨a, H⟩ => O.γ q * ((O.law q).w a * prob O (fk a) H)
/-- The query at a fork point. -/
def qry : (t : Tree Qry Ans) → t.Fork → Qry
  | leaf, s => s.elim
  | coin _ _ nx, ⟨i, s⟩ => qry (nx i) s
  | sample q _ _, none => q
  | sample _ fl _, some (.inl s) => qry fl s
  | sample _ _ fk, some (.inr ⟨a, s⟩) => qry (fk a) s
/-- The fork points on a run, in order, each with the answer drawn there. -/
def log : (t : Tree Qry Ans) → t.Run → List (t.Fork × Ans)
  | leaf, _ => []
  | coin _ _ nx, ⟨i, H⟩ => (log (nx i) H).map fun e => (⟨i, e.1⟩, e.2)
  | sample _ fl _, .inl H => (log fl H).map fun e => (some (.inl e.1), e.2)
  | sample _ _ fk, .inr ⟨a, H⟩ => (none, a) :: (log (fk a) H).map fun e => (some (.inr ⟨a, e.1⟩), e.2)
/-- Number of sampled queries on a run. -/
def nq : (t : Tree Qry Ans) → t.Run → ℕ
  | leaf, _ => 0
  | coin _ _ nx, ⟨i, H⟩ => nq (nx i) H
  | sample _ fl _, .inl H => nq fl H + 1
  | sample _ _ fk, .inr ⟨a, H⟩ => nq (fk a) H + 1
/-- The subtree after answer a at fork point s. -/
def sub : (t : Tree Qry Ans) → t.Fork → Ans → Tree Qry Ans
  | leaf, s => s.elim
  | coin _ _ nx, ⟨i, s⟩ => sub (nx i) s
  | sample _ _ fk, none => fk
  | sample _ fl _, some (.inl s) => sub fl s
  | sample _ _ fk, some (.inr ⟨a, s⟩) => sub (fk a) s
/-- The run that follows the stored path to s, then answer a, then H. -/
def graft : (t : Tree Qry Ans) → (s : t.Fork) → (a : Ans) → (t.sub s a).Run → t.Run
  | leaf, s, _, _ => s.elim
  | coin _ _ nx, ⟨i, s⟩, a, H => ⟨i, graft (nx i) s a H⟩
  | sample _ _ _, none, a, H => .inr ⟨a, H⟩
  | sample _ fl _, some (.inl s), a, H => .inl (graft fl s a H)
  | sample _ _ fk, some (.inr ⟨b, s⟩), a, H => .inr ⟨b, graft (fk b) s a H⟩

theorem sum_coin {n μ} {nx : Fin n → Tree Qry Ans} (f : (coin n μ nx).Run → ℝ) :
    ∑ H, f H = ∑ i, ∑ H : (nx i).Run, f ⟨i, H⟩ := Fintype.sum_sigma (α := fun i => (nx i).Run) f
theorem sum_sample {q} {fl : Tree Qry Ans} {fk} (f : (sample q fl fk).Run → ℝ) :
    ∑ H, f H = ∑ H : fl.Run, f (.inl H) + ∑ a, ∑ H : (fk a).Run, f (.inr ⟨a, H⟩) := by
  have := Fintype.sum_sum_type (α₁ := fl.Run) (α₂ := Σ a, (fk a).Run) f
  rw [Fintype.sum_sigma] at this; exact this
theorem fsum_coin {n μ} {nx : Fin n → Tree Qry Ans} (f : (coin n μ nx).Fork → ℝ) :
    ∑ s, f s = ∑ i, ∑ s : (nx i).Fork, f ⟨i, s⟩ := Fintype.sum_sigma (α := fun i => (nx i).Fork) f
theorem fsum_sample {q} {fl : Tree Qry Ans} {fk} (f : (sample q fl fk).Fork → ℝ) :
    ∑ s, f s = f none + (∑ s : fl.Fork, f (some (.inl s)) + ∑ a, ∑ s : (fk a).Fork, f (some (.inr ⟨a, s⟩))) := by
  have := Fintype.sum_option (α := fl.Fork ⊕ Σ a, (fk a).Fork) f
  rw [Fintype.sum_sum_type, Fintype.sum_sigma] at this; exact this

variable (O : Oracle Qry Ans)
theorem prob_nonneg (t : Tree Qry Ans) : ∀ H, 0 ≤ prob O t H := by
  induction t with
  | leaf => intro _; exact zero_le_one
  | coin n μ nx ih => rintro ⟨i, H⟩; exact mul_nonneg (μ.nonneg i) (ih i H)
  | sample q fl fk ih1 ih2 =>
    rintro (H | ⟨a, H⟩)
    · exact mul_nonneg (sub_nonneg.mpr (O.γ1 q)) (ih1 H)
    · exact mul_nonneg (O.γ0 q) (mul_nonneg ((O.law q).nonneg a) (ih2 a H))
theorem prob_total (t : Tree Qry Ans) : ∑ H, prob O t H = 1 := by
  induction t with
  | leaf => exact (Fintype.sum_unique (fun _ : Unit => (1 : ℝ)))
  | coin n μ nx ih => rw [sum_coin]; simp only [prob, ← mul_sum, ih, mul_one, μ.total]
  | sample q fl fk ih1 ih2 => rw [sum_sample]; simp only [prob, ← mul_sum, ih1, ih2, mul_one, (O.law q).total]; ring

/-- Law of a run. -/
noncomputable def law (t : Tree Qry Ans) : Law t.Run := ⟨prob O t, prob_nonneg O t, prob_total O t⟩

/-- Fresh coins from s on: an answer, then a run of the subtree. -/
noncomputable def fresh (t : Tree Qry Ans) (s : t.Fork) : Law (Σ a, (t.sub s a).Run) where
  w x := (O.law (t.qry s)).w x.1 * prob O _ x.2
  nonneg x := mul_nonneg ((O.law _).nonneg _) (prob_nonneg O _ _)
  total := by rw [Fintype.sum_sigma]; simp only [← mul_sum, prob_total, mul_one, Law.total]
/-- A draw from s is a replay: the stored path to s, then fresh coins. -/
noncomputable def draw (t : Tree Qry Ans) (s : t.Fork) : Law t.Run :=
  (fresh O t s).map fun x => t.graft s x.1 x.2

/-- Pr[s] as a product of edges (MainLine.reach_eq: it is the probability that the run goes through s). -/
noncomputable def reach : (t : Tree Qry Ans) → t.Fork → ℝ
  | leaf, s => s.elim
  | coin _ μ nx, ⟨i, s⟩ => μ.w i * reach (nx i) s
  | sample q _ _, none => O.γ q
  | sample q fl _, some (.inl s) => (1 - O.γ q) * reach fl s
  | sample q _ fk, some (.inr ⟨a, s⟩) => O.γ q * ((O.law q).w a * reach (fk a) s)
theorem reach_nonneg (t : Tree Qry Ans) : ∀ s, 0 ≤ reach O t s := by
  induction t with
  | leaf => intro s; exact s.elim
  | coin n μ nx ih => rintro ⟨i, s⟩; exact mul_nonneg (μ.nonneg i) (ih i s)
  | sample q fl fk ih1 ih2 =>
    rintro (_ | s | ⟨a, s⟩)
    · exact O.γ0 q
    · exact mul_nonneg (sub_nonneg.mpr (O.γ1 q)) (ih1 s)
    · exact mul_nonneg (O.γ0 q) (mul_nonneg ((O.law q).nonneg a) (ih2 a s))

theorem E_coin {n μ} {nx : Fin n → Tree Qry Ans} (f : (coin n μ nx).Run → ℝ) :
    (law O _).E f = ∑ i, μ.w i * (law O (nx i)).E fun H => f ⟨i, H⟩ := by
  simp only [Law.E, law]; rw [sum_coin]; simp only [prob, mul_sum, mul_assoc]
theorem E_sample {q} {fl : Tree Qry Ans} {fk} (f : (sample q fl fk).Run → ℝ) :
    (law O _).E f = (1 - O.γ q) * (law O fl).E (fun H => f (.inl H)) +
      O.γ q * ∑ a, (O.law q).w a * (law O (fk a)).E fun H => f (.inr ⟨a, H⟩) := by
  simp only [Law.E, law]; rw [sum_sample]; simp only [prob, mul_sum, mul_assoc]
theorem E_fresh (t : Tree Qry Ans) (s : t.Fork) (f : (Σ a, (t.sub s a).Run) → ℝ) :
    (fresh O t s).E f = ∑ a, (O.law (t.qry s)).w a * (law O (t.sub s a)).E fun H => f ⟨a, H⟩ := by
  simp only [Law.E, law, fresh]; rw [Fintype.sum_sigma]; simp only [mul_sum, mul_assoc]

/-- Lift: a sum over the fork points on the run has mean Σ_s Pr[s] E[· | s]. -/
theorem lift (t : Tree Qry Ans) : ∀ g : t.Fork → Ans → t.Run → ℝ,
    (law O t).E (fun H => ((t.log H).map fun e => g e.1 e.2 H).sum) =
    ∑ s, reach O t s * (fresh O t s).E fun x => g s x.1 (t.graft s x.1 x.2) := by
  induction t with
  | leaf => intro g; simp only [log, List.map_nil, List.sum_nil, Law.E_const]; exact (Fintype.sum_empty (ι := Empty) _).symm
  | coin n μ nx ih =>
    intro g
    rw [E_coin, fsum_coin]
    refine sum_congr rfl fun i _ => ?_
    have := ih i fun s a H => g ⟨i, s⟩ a ⟨i, H⟩
    simp only [log, List.map_map, Function.comp_def, this, reach, mul_sum, mul_assoc]
    rfl
  | sample q fl fk ih1 ih2 =>
    intro g
    rw [E_sample, fsum_sample]
    have h1 := ih1 fun s a H => g (some (.inl s)) a (.inl H)
    have h2 := fun b => ih2 b fun s a H => g (some (.inr ⟨b, s⟩)) a (.inr ⟨b, H⟩)
    simp only [log, List.map_map, Function.comp_def, List.map_cons, List.sum_cons, Law.E_add, h1, h2, reach,
      mul_add, sum_add_distrib, mul_sum, mul_assoc]
    refine (add_left_comm _ _ _).trans (congrArg₂ _ ?_ rfl)
    exact (mul_sum _ _ _).symm.trans (congrArg _ (E_fresh O (sample q fl fk) none
      fun x => g none x.1 ((sample q fl fk).graft none x.1 x.2)).symm)

/-- The answer at a fork point has its law, whatever the past. -/
theorem lift_ans (t : Tree Qry Ans) (g : t.Fork → Ans → ℝ) :
    (law O t).E (fun H => ((t.log H).map fun e => g e.1 e.2).sum) =
    ∑ s, reach O t s * (O.law (t.qry s)).E (g s) := by
  rw [lift O t fun s a _ => g s a]; simp only [E_fresh, Law.E_const]; rfl
theorem lift_draw (t : Tree Qry Ans) (g : t.Fork → t.Run → ℝ) :
    (law O t).E (fun H => ((t.log H).map fun e => g e.1 H).sum) = ∑ s, reach O t s * (draw O t s).E (g s) := by
  rw [lift O t fun s _ H => g s H]; simp only [draw, Law.E_map]

/-- Union bound over fork points, for any sets B s of answers. -/
theorem union (t : Tree Qry Ans) (B : t.Fork → Ans → Prop) :
    (law O t).P (fun H => ∃ e ∈ t.log H, B e.1 e.2) ≤ ∑ s, reach O t s * (O.law (t.qry s)).P (B s) := by
  unfold Law.P
  rw [← lift_ans O t fun s a => ind (B s a)]
  refine Law.E_mono _ fun H => ind_le (List.sum_nonneg ?_) ?_
  · simp only [List.mem_map]; rintro _ ⟨e, _, rfl⟩; exact ind_nonneg _
  · rintro ⟨e, he, h⟩
    refine List.single_le_sum ?_ _ (List.mem_map.mpr ⟨e, he, ind_pos h⟩)
    simp only [List.mem_map]; rintro _ ⟨e, _, rfl⟩; exact ind_nonneg _

/-- Query budget on the tree. -/
theorem budget (Λ : Qry → ℝ) (m : ℝ) (hm : ∀ q, O.γ q * Λ q ≤ m) (t : Tree Qry Ans) :
    ∑ s, reach O t s * Λ (t.qry s) ≤ m * (law O t).E fun H => t.nq H := by
  induction t with
  | leaf => simp only [nq, Law.E_const]; exact (Fintype.sum_empty (ι := Empty) _).trans_le (by simp)
  | coin n μ nx ih =>
    rw [E_coin, fsum_coin, mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [reach, qry, nq, mul_assoc, ← mul_sum]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (ih i) (μ.nonneg i)
  | sample q fl fk ih1 ih2 =>
    rw [E_sample, fsum_sample]
    simp only [reach, qry, nq, mul_assoc, ← mul_sum, Nat.cast_add, Nat.cast_one, Law.E_add, Law.E_const, mul_add,
      sum_add_distrib, mul_one, (O.law q).total]
    have h1 := mul_le_mul_of_nonneg_left ih1 (sub_nonneg.mpr (O.γ1 q))
    have h2 : ∑ a, (O.law q).w a * ∑ s, reach O (fk a) s * Λ ((fk a).qry s) ≤
        m * ∑ a, (O.law q).w a * (law O (fk a)).E fun H => (fk a).nq H := by
      rw [mul_sum]; refine sum_le_sum fun a _ => ?_
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (ih2 a) ((O.law q).nonneg a)
    have h3 := mul_le_mul_of_nonneg_left h2 (O.γ0 q)
    nlinarith [hm q]

omit O
/-- The fork points above s, with the answers that lead to s. -/
def past : (t : Tree Qry Ans) → t.Fork → List (t.Fork × Ans)
  | leaf, s => s.elim
  | coin _ _ nx, ⟨i, s⟩ => (past (nx i) s).map fun e => (⟨i, e.1⟩, e.2)
  | sample _ _ _, none => []
  | sample _ fl _, some (.inl s) => (past fl s).map fun e => (some (.inl e.1), e.2)
  | sample _ _ fk, some (.inr ⟨a, s⟩) => (none, a) :: (past (fk a) s).map fun e => (some (.inr ⟨a, e.1⟩), e.2)
theorem past_sub (t : Tree Qry Ans) : ∀ H, ∀ e ∈ t.log H, t.past e.1 ⊆ t.log H := by
  induction t with
  | leaf => intro H e he; simp [log] at he
  | coin n μ nx ih =>
    rintro ⟨i, H⟩ e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact List.map_subset _ (ih i H e' he')
  | sample q fl fk ih1 ih2 =>
    rintro (H | ⟨a, H⟩) e he
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact List.map_subset _ (ih1 H e' he')
    · rcases List.mem_cons.mp he with rfl | he
      · exact List.nil_subset _
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact List.cons_subset_cons _ (List.map_subset _ (ih2 a H e' he'))
theorem pairwise_past (t : Tree Qry Ans) : ∀ H, (t.log H).Pairwise fun e e' => e ∈ t.past e'.1 := by
  induction t with
  | leaf => intro H; exact List.Pairwise.nil
  | coin n μ nx ih =>
    rintro ⟨i, H⟩
    exact List.pairwise_map.mpr ((ih i H).imp fun h => List.mem_map_of_mem h)
  | sample q fl fk ih1 ih2 =>
    rintro (H | ⟨a, H⟩)
    · exact List.pairwise_map.mpr ((ih1 H).imp fun h => List.mem_map_of_mem h)
    · refine List.Pairwise.cons ?_ (List.pairwise_map.mpr ((ih2 a H).imp fun h =>
        List.mem_cons_of_mem _ (List.mem_map_of_mem h)))
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact List.mem_cons_self
theorem log_length (t : Tree Qry Ans) : ∀ H, (t.log H).length ≤ t.nq H := by
  induction t with
  | leaf => intro H; exact le_rfl
  | coin n μ nx ih => rintro ⟨i, H⟩; simpa [log, nq] using ih i H
  | sample q fl fk ih1 ih2 =>
    rintro (H | ⟨a, H⟩)
    · have := ih1 H; simp only [log, nq, List.length_map]; omega
    · have := ih2 a H; simp only [log, nq, List.length_map, List.length_cons]; omega
end Tree
end TapeTheorems
