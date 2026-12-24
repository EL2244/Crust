import EkexMemory.Statements.Dialogues
import EkexMemory.Dialogue.Script
import EkexMemory.Dialogue.Computed
import EKEX.Basic

/-! # The dialogues of eKEX-402 -/

noncomputable section
namespace EkexMemory

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [NeZero (2 : F)] (S : Strategy 8) (M : ℕ)

/-- The values of a run are uniform numbers and an independent script. -/
theorem valuesOfRun_eq (a : Bool) :
    valuesOfRun F S M a = (Law.pi fun i => uniformNumbers (form M i).T).bind fun N =>
      ((unif (Fin 8 → Bool)).bind (script F S M a)).map fun s =>
        ((fun i => (List.range (form M i).T).map fun t => ((N i).1 t, (N i).2 t), recite M N s.1), s.2) := by
  ext φ
  simp only [valuesOfRun, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_map, Law.ex_pure]
  rw [Law.ex_comm (Law.pi fun i => uniformNumbers _)]
  refine Law.ex_congr _ fun b => ?_
  simp only [← law_numbers M a b, Law.ex_bind, ex_law]
  refine Law.ex_congr _ fun drew => Law.ex_congr _ fun o => ?_
  rw [shortMessages_eq S fun i h => by simp [Form.value, h]]
  refine Law.ex_congr (unif _) fun first => Law.ex_congr (script ..) fun s => congrArg (fun l => φ ((l, _), _)) ?_
  refine funext fun i => List.map_congr_left fun t ht => ?_
  have lt := List.mem_range.1 ht
  simp [Form.numbers, lt.le, lt.ne]

/-- Every strategy hides the bit on which the parties agree. -/
theorem valuesOfRun_hides (overheard : Overheard F) :
    (valuesOfRun F S M false).mass (overheard, some false) = (valuesOfRun F S M true).mass (overheard, some true) := by
  simp only [valuesOfRun_eq, Law.mass_bind, Law.mass_map]
  refine Law.ex_congr _ fun N => ?_
  generalize (fun i => (List.range (form M i).T).map fun t => ((N i).1 t, (N i).2 t)) = pairs
  simp only [Prod.mk.injEq _ _ overheard]
  exact (pr_script_hides S M true fun s => (pairs, recite M N s) = overheard).symm

end

theorem accident_eq : accident (ZMod 53) = 1 / 53 := by simp [accident]

/-- The probability s_* that the parties agree, if Alice decodes correctly. -/
def agreement : ℝ := strategy.keeps (accident (ZMod 53)) false false .initial

theorem keeps_eq_agreement (a : Bool) : strategy.keeps (accident (ZMod 53)) a a .initial = agreement := by
  rw [keeps_self, agreement]

theorem agreement_mem : 0.7371792 ≤ agreement ∧ agreement ≤ 0.7371793 := by
  obtain ⟨lower, upper⟩ := strategy_right false
  rw [agreement, accident_eq]
  exact ⟨le_trans (by norm_num) (Rat.cast_le.2 lower), (Rat.cast_le.2 upper).trans (by norm_num)⟩

theorem keeps_wrong_le (a : Bool) : (strategy.keeps (accident (ZMod 53)) a (!a) .initial : ℝ) ≤ 0.0006185 := by
  rw [accident_eq]
  exact (Rat.cast_le.2 (strategy_wrong a)).trans (by norm_num)

section
variable {M : ℕ} {a : Bool} {A : Fin 8 → AliceKnows (ZMod 53)} {B : Fin 8 → BobKnows (ZMod 53)}

theorem pr_agreeing (right : ∀ i, (A i).Right (form M i) a (B i)) :
    (shortMessages strategy M a A B).pr (·.2 = some a) = agreement :=
  (pr_shortMessages strategy right a).trans (keeps_eq_agreement a)

theorem pr_disagreeing (right : ∀ i, (A i).Right (form M i) a (B i)) :
    (shortMessages strategy M a A B).pr (·.2 = some (!a)) ≤ 0.0006185 :=
  (pr_shortMessages strategy right (!a)).trans_le (keeps_wrong_le a)

/-- This bound holds whatever Alice decodes. -/
theorem pr_disagreeing_always : (shortMessages strategy M a A B).pr (·.2 = some (!a)) ≤ 0.00216 := by
  refine (pr_shortMessages_wrong strategy A B).trans ?_
  rw [accident_eq]
  exact (Rat.cast_le.2 (strategy_risk a)).trans (by norm_num)

end

theorem dialoguesWork : DialoguesWork := by
  intro M run
  have verdict (a x : Bool) : (run a).pr (·.2 = some x) = strategy.keeps (accident (ZMod 53)) a x .initial := by
    simp only [run, valuesOfRun_eq, Law.pr_bind, Law.pr_map, pr_script, Law.ex_const]
  refine ⟨fun a => ?_, fun a => ?_, valuesOfRun_hides strategy M⟩
  · rw [verdict, keeps_eq_agreement]
    exact lt_of_lt_of_le (by norm_num) agreement_mem.1
  · have kept : (run a).pr (·.2 = some a) ≤ (run a).pr (·.2 ≠ none) := Law.pr_mono _ fun r h => by simp [h]
    rw [verdict, keeps_eq_agreement] at kept
    rw [verdict]
    refine (keeps_wrong_le a).trans_lt ?_
    linarith [agreement_mem.1]

end EkexMemory
