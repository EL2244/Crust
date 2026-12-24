import ShallowCiphers.CircularSecurity.Verifiers
import ShallowCiphers.Imported.Isolation
import Shared.Probability.Duality.Weights

/-! # From witnesses to sums (Lemma 9.21(a))

By the lemma of Valiant and Vazirani, if there are witnesses at all then random affine equations often leave an odd number
of them. A short list of systems of equations serves all instances. So a circuit for the parity of the number of witnesses
that satisfy given equations decides whether there is a witness. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

variable {p v Z : ℕ}

/-- Choose the systems greedily. Each batch of 8(v + 1) serves half of the instances that are left. -/
theorem exists_list_of_equations (W : Str p → Table v) : ∃ list : Finset (Equations v),
    list.card ≤ 8 * (v + 1) * (p + 1) ∧ ∀ y, W y ≠ 0 → ∃ h ∈ list, W y ⬝ᵥ solutions h = 1 := by
  obtain ⟨D, isolates⟩ := isolation v
  let instances := Finset.univ.filter (W · ≠ 0)
  have often (μ : Law (Str p)) (given : μ.support ⊆ instances) :
      ∃ h : Equations v, True ∧ 1 / (8 * (v + 1) : ℝ) ≤ μ.pr (W · ⬝ᵥ solutions h = 1) :=
    (D.exists_ex_le fun h => μ.pr (W · ⬝ᵥ solutions h = 1)).imp fun _ best => ⟨trivial, le_trans
      ((μ.const_le_ex_support fun y mem => isolates _ (Finset.mem_filter.1 (given mem)).2).trans_eq (Law.ex_comm ..)) best⟩
  have one : (1 : ℝ) ≤ 8 * (v + 1) := by linarith [v.cast_nonneg (α := ℝ)]
  have le_one : 1 / (8 * (v + 1) : ℝ) ≤ 1 := div_le_one_of_le₀ one (by positivity)
  have halves : (1 - 1 / (8 * (v + 1) : ℝ)) ^ (8 * (v + 1)) ≤ 1 / 2 := by
    simpa using (Real.one_sub_div_pow_le_exp_neg (n := 8 * (v + 1)) (t := 1) (by simpa using one)).trans
      Real.exp_neg_one_lt_half.le
  have few : (instances.card : ℝ) ≤ 2 ^ p := by exact_mod_cast instances.card_le_univ.trans (by simp)
  obtain ⟨list, short, -, covers⟩ := exists_short_cover instances (fun _ => True) (W · ⬝ᵥ solutions · = 1) le_one often
    (N := 8 * (v + 1) * (p + 1)) <| by
      have nonneg := sub_nonneg.2 le_one
      calc _ ≤ (2 : ℝ) ^ p * (1 / 2) ^ (p + 1) := by rw [pow_mul]; gcongr
        _ < 1 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  exact ⟨list, short, fun y nonzero => covers y (by simpa [instances] using nonzero)⟩

/-- Accept if one of the parities is 1. -/
theorem decided_of_sums {Ver : Str p × Str v → F2}
    (sums : HasCirc (fun z : Str p × Equations v => ∑ x, Ver (z.1, x) * solutions z.2 x) Z) :
    DecidedInSize (fun y => ∃ k, Ver (y, k) = 1) (8 * (v + 1) * (p + 1) * (Z + 1) + 1) := by
  obtain ⟨list, short, covers⟩ := exists_list_of_equations fun y x => Ver (y, x)
  have all_even := HasCirc.prod_unary list (fun _ b => b + 1) fun h _ =>
    sums.comp_proj (f := fun y : Str p => (y, h)) (by fun_prop)
  refine ⟨_, (all_even.op (· + ·) ((IsProj.const (1 : F2)).hasCirc (s := 0))).mono (by rw [add_zero]; gcongr), fun y => ?_⟩
  have negation : ∀ b : F2, (b + 1 = 1 ↔ b = 0) ∧ (b + 1 = 0 ↔ b = 1) := by decide
  simp only [(negation _).1, Finset.prod_eq_zero_iff, (negation _).2]
  refine ⟨fun ⟨h, _, odd⟩ => ?_,
    fun ⟨k, witness⟩ => covers y fun zero => zero_ne_one ((congrFun zero k).symm.trans witness)⟩
  obtain ⟨k, -, nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_zero_of_eq_one odd)
  exact ⟨k, F2.eq_one_of_ne_zero (left_ne_zero_of_mul nonzero)⟩

theorem sums_from_witnesses : Statements.SumsFromWitnesses := by
  rintro σ σ' pos gap ⟨c, hard⟩
  have parameters : ∀ᶠ v : ℕ in atTop, 0 < v ∧ 2 * v.log2 + 4 ≤ 3 * v.log2 ∧ v ^ c + (v + 1) * (v + 1) ≤ v ^ (c + 10) ∧
      v ^ c + v ^ 9 ≤ v ^ (c + 10) ∧ 8 * (v + 1) * (v ^ c + 1) * (expSize σ' v + 1) + 1 ≤ expSize σ v := by growth
  refine ⟨c + 10, ?_⟩
  filter_upwards [hard, parameters] with v ⟨p, short, Ver, program, hard⟩ ⟨pos, shallow, length, size, absorbs⟩
  -- The new instance consists of the old one and the equations.
  obtain ⟨write, write_free, read_free, -⟩ := exists_isRenaming (Str p × Equations v)
  have equations := (hasDepth_solutions.mono shallow).hasProgram_of_log pos.ne'
  have both := (program.comp_proj (read_free.fst.prodMap .id)).mul (equations.comp_proj (read_free.snd.prodMap .id))
  refine ⟨_, le_trans (by simpa using short) length, _, both.mono size, fun sums => hard ?_⟩
  exact (decided_of_sums (by simpa only [Prod.map_apply, Equiv.symm_apply_apply] using sums.comp_proj write_free)).mono
    (le_trans (by gcongr) absorbs)

end ShallowCiphers
