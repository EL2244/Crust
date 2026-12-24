import EKEX.DirectProduct.Bounds

/-! # Verdicts that depend on Alice's coin

In eKEX the fate of a run is independent of Alice's coin. Here only the event that it is hidden is. We restore the independence by
counting a few discarded runs as kept, which can only raise our bounds. -/

noncomputable section
namespace EkexMemory
open EKEX Finset
set_option exponentiation.threshold 3000
variable {P : Protocol} {R : RunModel P} {labels : Law Verdict} {s k : ℝ}

/-- A run is labelled hidden with probability `s`, and kept with probability `k`. -/
def IsLabelling (labels : Law Verdict) (s k : ℝ) : Prop := ∀ φ, labels.ex φ = s * φ .hidden + (k - s) * φ .exposed + (1 - k) * φ .discarded

theorem exists_labelling (pos : 0 < s) (le : s ≤ k) (one : k ≤ 1) : ∃ labels, IsLabelling labels s k := by
  have k0 := pos.trans_le le
  refine ⟨(coin k).bind fun kept => (coin (s / k)).map fun hidden => if kept then (if hidden then .hidden else .exposed) else .discarded, fun φ => ?_⟩
  simp only [Law.ex_bind, Law.ex_map, ex_coin k0.le one, ex_coin (div_pos pos k0).le ((div_le_one k0).2 le), Bool.false_eq_true, ite_true, ite_false]
  field_simp
  ring

/-- A plan can be drawn after its label. -/
theorem IsLabelling.exists_given (h : IsLabelling labels s k) (a : Bool) (hidden : (R.plan a).pr (R.verdict · = .hidden) = s)
    (kept : (R.plan a).pr (R.verdict · ≠ .discarded) ≤ k) : ∃ given : Verdict → Law R.Plan, R.plan a = labels.bind given ∧
      given .hidden = R.hidden a ∧ given .discarded = (R.plan a).cond (R.verdict · = .discarded) ∧ ∀ v, (given v).support ⊆ (R.plan a).support := by
  classical
  let Other (x : R.Plan) := R.verdict x ≠ .hidden ∧ R.verdict x ≠ .discarded
  have split (φ : R.Plan → ℝ) : (R.plan a).ex φ = s * (R.hidden a).ex φ + (R.plan a).pr Other * ((R.plan a).cond Other).ex φ +
      (R.plan a).pr (R.verdict · = .discarded) * ((R.plan a).cond (R.verdict · = .discarded)).ex φ := by
    simp only [← hidden, RunModel.hidden, Law.pr_mul_ex_cond, ← Law.ex_add]
    exact Law.ex_congr _ fun x => by split_ifs <;> simp_all [Other]
  have total := split fun _ => 1
  simp only [Law.ex_const, mul_one] at total
  rw [Law.pr_not] at kept
  have le : (R.plan a).pr Other ≤ k - s := by linarith
  have nonneg := (R.plan a).pr_nonneg Other
  obtain ⟨θ, θ0, θ1, hθ⟩ : ∃ θ, 0 ≤ θ ∧ θ ≤ 1 ∧ (R.plan a).pr Other = (k - s) * θ := by
    rcases (nonneg.trans le).eq_or_lt with zero | pos
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · exact ⟨_, div_nonneg nonneg pos.le, (div_le_one pos).2 le, (mul_div_cancel₀ _ pos.ne').symm⟩
  refine ⟨fun v => if v = .hidden then R.hidden a else if v = .discarded then (R.plan a).cond (R.verdict · = .discarded) else
    (coin θ).bind fun b => (R.plan a).cond (if b then Other else (R.verdict · = .discarded)), Law.ext' fun φ => ?_, by simp, by simp, fun v x mem => ?_⟩
  · rw [Law.ex_bind, h, split φ]
    simp only [reduceCtorEq, ite_true, ite_false, Law.ex_bind, ex_coin θ0 θ1]
    rw [show (R.plan a).pr (R.verdict · = .discarded) = 1 - s - (k - s) * θ by linarith, hθ]
    ring
  · dsimp only at mem
    split_ifs at mem
    iterate 2 exact Law.support_cond_subset _ _ mem
    obtain ⟨_, -, mem⟩ := Law.mem_support_bind.1 mem
    exact Law.support_cond_subset _ _ mem

/-- A bound for each pattern, with uniform coins for Alice, gives a bound for a batch. -/
theorem IsLabelling.ex_accepted_le (h : IsLabelling labels s k) (pos : 0 < s) (lt : k < 1) (hidden : ∀ a, (R.plan a).pr (R.verdict · = .hidden) = s)
    (kept : ∀ a, (R.plan a).pr (R.verdict · ≠ .discarded) ≤ k) (balanced : ∃ a, R.Balanced a) {p : P.Messages × P.String → ℝ}
    (nonneg : ∀ y, 0 ≤ p y) {bound : Finset (Fin P.runs) → ℝ}
    (each : ∀ (π : Pattern R) views, (unif P.String).ex (π.value ∅ ∅ views p) ≤ bound π.hidden) :
    (unif P.String).pr R.Balanced * (P.batch.ex fun B => if P.Accepts B then p (B.messages, B.bobString) else 0) ≤
      (labels.iid (Fin P.runs)).ex fun v => if P.fewest ≤ #{i | v i ≠ .discarded} then bound {i | v i = .hidden} else 0 := by
  classical
  obtain ⟨view⟩ := (R.ideal.bind R.alone).nonempty
  choose given mixture isHidden isDiscarded inside using fun a => h.exists_given a (hidden a) (kept a)
  let mean (x : Fin P.runs → R.Plan) : ℝ := (R.assemble fun i => .inl (x i)).ex fun m => p (m, fun i => R.keyBit i (x i))
  have first (a : P.String) :
      ((Law.pi fun i => R.plan (a i)).ex fun x => if P.AcceptsVerdicts fun i => R.verdict (x i) then mean x else 0) ≤
        (labels.iid (Fin P.runs)).ex fun v => if P.fewest ≤ #{i | v i ≠ .discarded} then (Law.pi fun i => given (a i) (v i)).ex mean else 0 := by
    rw [funext fun i => mixture (a i), Law.pi_bind, Law.ex_bind]
    refine Law.ex_mono _ fun v => ?_
    split_ifs with enough
    · exact Law.ex_mono _ fun x => by split_ifs; exacts [le_rfl, Law.ex_nonneg _ _ fun _ => nonneg _]
    refine Law.ex_le_const_support _ fun x hx => (ite_eq_right fun accepted => enough (accepted.1.trans (card_le_card fun i => ?_))).le
    simp only [mem_filter, mem_univ, true_and]
    refine mt fun discarded => ?_
    have mem := Law.mem_support_pi.1 hx i
    rw [discarded, isDiscarded] at mem
    exact ((Law.mem_support_cond (by linarith [(Law.pr_not _ _).ge.trans (kept (a i))])).1 mem).2
  rw [R.ex_accepted, Run.uniformOn_eq_cond balanced]
  refine (mul_le_mul_of_nonneg_left (Law.ex_mono _ first) (Law.pr_nonneg _ _)).trans ?_
  rw [Law.ex_comm, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun v => ?_
  split_ifs
  swap
  · simp
  -- Draw a plan for both coins of every run. The runs that are not hidden use these.
  have second (a : P.String) : (Law.pi fun i => given (a i) (v i)) = (Law.pi fun i => Law.pi (given · (v i))).bind fun y =>
      Law.pi fun i => if v i = .hidden then R.hidden (a i) else .pure (y i (a i)) := by
    rw [← Law.pi_bind (f := fun i (y : Bool → R.Plan) => if v i = .hidden then R.hidden (a i) else .pure (y (a i)))]
    refine congrArg _ (funext fun i => ?_)
    split_ifs with h
    · rw [Law.bind_const, h, isHidden]
    · exact (Law.pi_map_apply (given · (v i)) _).symm
  simp only [second, Law.ex_bind]
  rw [Law.ex_comm, ← Law.ex_const_mul]
  refine Law.ex_le_const_support _ fun y hy => ?_
  let π : Pattern R := ⟨{i | v i = .hidden}, y, fun i a => R.plan_fits a _ (inside a _ (Law.mem_support_pi.1 (Law.mem_support_pi.1 hy i) a))⟩
  rw [Law.pr_mul_ex_cond]
  refine le_of_eq_of_le (Law.ex_congr _ fun a => if_congr Iff.rfl ?_ rfl) (each π fun _ => view)
  have entries : π.entry ∅ ∅ (fun _ => view) a = fun i => (if v i = .hidden then R.hidden (a i) else .pure (y i (a i))).map .inl :=
    funext fun i => by simp [Pattern.entry, Pattern.draw, π]
  rw [Pattern.messages, entries, Law.pi_map, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr_support _ fun x hx => Law.ex_congr _ fun m => congrArg (fun k => p (m, k)) (funext fun i => ?_)
  have mem := Law.mem_support_pi.1 hx i
  by_cases h : v i = .hidden
  · rw [ite_eq_left h] at mem
    have both := (Law.mem_support_cond (pos.trans_eq (hidden (a i)).symm)).1 mem
    simpa [Pattern.key, π, h] using R.keyBit_hidden i _ _ both.1 both.2
  · rw [ite_eq_right h, Law.support_pure, mem_singleton] at mem
    simp [Pattern.key, π, h, mem]

end EkexMemory
