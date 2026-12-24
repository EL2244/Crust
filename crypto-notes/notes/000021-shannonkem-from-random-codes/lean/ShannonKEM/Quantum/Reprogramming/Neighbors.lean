import ShannonKEM.Quantum.Reprogramming.Overlap
import ShannonKEM.Quantum.Reprogramming.QueryDepth
import ShannonKEM.Quantum.Reprogramming.Similar
import ShannonKEM.Quantum.Reprogramming.Stopping
/-!
# A world looks like its neighbors

Fix oracles `O₁`, and draw neighboring oracles `O₀ ω` that seldom disagree with them on any one query
or layer of queries. Then a program behaves almost alike in both. The difference is bounded by the
load of its queries *in the neighbors*, and only the query depth of a single coherent phase counts.

We follow the inner product of the state under `O₁` with the mean of the states under the neighbors,
summed over all histories of measurements. At the start of a phase the two are parallel, with some
ratio `ρ`. A history that has become more than 16 times as likely under `O₁` is given up: the program
may have found the difference there, but it cannot have done so often.
-/
noncomputable section
namespace ShannonKEM.KEM.Reprogramming
open Classical Shared.Quantum
variable {I : QuantumInterface} {Ω W Q In : Type} [Fintype Q] [DecidableEq Q]

/-- Disagreement is rare, with the weights `σ` and `w`. A classical query in the set `bad` counts as a
disagreement with every neighbor. However many queries a layer has, its `σ` stays below `σ₀`. -/
structure Neighbors (ν : Law Ω) (O₁ : I.Oracles) (O₀ : Ω → I.Oracles) (bad : I.QuerySet) (σ₀ : ℝ)
    (σ : I.Weight) (w : Ω → I.Weight) : Prop where
  pos : 0 < σ₀
  σ_nonneg : ∀ k x, 0 ≤ σ k x
  w_nonneg : ∀ ω k x, 0 ≤ w ω k x
  single : ∀ k x, Rare ν (fun ω => bad k x ∨ O₀ ω k x ≠ O₁ k x) (σ k x) fun ω => w ω k x
  layer : ∀ n (t : Fin n → Bits (I.Query I.hash)),
    Rare ν (fun ω => ∃ i, O₀ ω I.hash (t i) ≠ O₁ I.hash (t i)) (min σ₀ (∑ i, σ I.hash (t i)))
      fun ω => ∑ i, w ω I.hash (t i)

section
variable (O : I.Oracles) (β : ℝ) (ω : I.Weight) (g : State W → ℝ) (l : List (Instruction I W Q))
  (s : State W) (ψ : Ket (Bits Q))

/-- What one neighbor contributes to the bound. -/
def worth : ℝ := mean O (fun s => (g s)⁻¹) l s ψ + queryMass O (9 / 2) β ω l s ψ

theorem worth_cons (i) : worth O β ω g (i :: l) s ψ =
    ownMass (9 / 2) β ω s ψ i + stepMean O (worth O β ω g l) s ψ i := by
  rw [worth, mean_cons_eq_stepMean, queryMass_cons, add_left_comm, ← stepMean_add]
  rfl

theorem worth_smul (c : ℂ) : worth O β ω g l s (c • ψ) = ‖c‖ ^ 2 * worth O β ω g l s ψ := by
  simp only [worth, mean_smul, queryMass_smul, mul_add]

end

variable {ν : Law Ω} {O₁ : I.Oracles} {O₀ : Ω → I.Oracles} {bad : I.QuerySet} {σ₀ β : ℝ}
  {σ : I.Weight} {w : Ω → I.Weight}

theorem overlap_unitary {U : Ket (Bits Q) → Ket (Bits Q)} (h : ActsUnitarily U) (κ A)
    (φ : Ω → Ket (Bits Q)) :
    overlap κ (U A) (meanKet ν fun ω => U (φ ω)) = overlap κ A (meanKet ν φ) := by
  rw [map_meanKet ν h.map_add h.map_smul, overlap, ← h.map_sub, h.braket_eq, h.normSq_eq, overlap]

theorem sum_overlap_collapse {n : ℕ} (q : Fin n → Q) (κ A) (φ : Ω → Ket (Bits Q)) :
    ∑ x, overlap κ (collapse q x A) (meanKet ν fun ω => collapse q x (φ ω)) =
      overlap κ A (meanKet ν φ) := by
  simp only [map_meanKet ν (collapse_add q _) (collapse_smul q _), overlap, ← collapse_sub,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum, sum_braket_collapse,
    sum_normSq_collapse]

/-- The invariant, after `j` of the `q` layers of queries of a phase. The state under `O₁` is `ρ A`. -/
theorem Neighbors.invariant (h : Neighbors ν O₁ O₀ bad σ₀ σ w) {g : State W → ℝ}
    (hg : ∀ s, 1 / 2 ≤ g s) {q : ℕ} (hβ : 8 + 304 * q * σ₀ ≤ β) (l : List (Instruction I W Q))
    (j : ℕ) (s : State W) (A : Ket (Bits Q)) (φ : Ω → Ket (Bits Q)) (ρ : ℝ)
    (depth : longestPhase queryLayers j l ≤ q) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 4) :
    ρ * overlap ((q - j) / (16 * q)) A (meanKet ν φ) ≤ ρ ^ 2 * meanUntil O₁ bad (1 / 2) g l s A +
      ν.ex fun ω => worth (O₀ ω) β (fun k x => σ k x + w ω k x) g l s (φ ω) := by
  have pos := h.pos
  have g0 (s) : 0 < g s := by linarith [hg s]
  have weights (ω k x) : 0 ≤ σ k x + w ω k x := add_nonneg (h.σ_nonneg k x) (h.w_nonneg ω k x)
  have nonneg (ω) (l : List (Instruction I W Q)) (s ψ) :
      0 ≤ worth (O₀ ω) β (fun k x => σ k x + w ω k x) g l s ψ :=
    add_nonneg (mean_nonneg _ _ _ _ fun s => (inv_pos.2 (g0 s)).le)
      (queryMass_nonneg _ _ _ _ (by norm_num) (le_trans (by positivity) hβ) (weights ω))
  have reserve {j : ℕ} {l : List (Instruction I W Q)} (depth : longestPhase queryLayers j l ≤ q) :
      0 ≤ (q - j : ℝ) / (16 * q) ∧ (q - j : ℝ) / (16 * q) ≤ 1 / 16 :=
    ⟨div_nonneg (sub_nonneg.2 (Nat.cast_le.2 ((le_queryLayers l j).trans depth))) (by positivity),
      div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩
  induction l generalizing j s A φ ρ with
  | nil =>
    refine (mul_le_mul_of_nonneg_left (overlap_le (reserve depth).1 A φ) hρ).trans ?_
    rw [← ν.ex_const_mul, ← ν.ex_const_mul, ← ν.ex_const (ρ ^ 2 * _), ← ν.ex_add]
    refine ν.ex_mono fun ω => ?_
    have := g0 s
    have square : 0 ≤ (ρ * ‖A‖₂ * g s - ‖φ ω‖₂) ^ 2 / g s := by positivity
    simp only [meanUntil, worth, mean_nil, queryMass, ← norm₂_sq]
    exact sub_nonneg.1 (square.trans_eq (by field_simp; ring))
  | cons i l ih =>
    obtain ⟨hκ, hκ'⟩ := reserve depth
    have crude := mul_le_mul_of_nonneg_left (overlap_le (ν := ν) hκ A φ) hρ
    have hu := mul_nonneg hρ (norm₂_nonneg A)
    have half := mul_le_mul_of_nonneg_left (le_meanUntil O₁ bad (i :: l) s A le_rfl hg) (sq_nonneg ρ)
    rw [← norm₂_sq] at half
    rcases le_or_gt (4 * ν.ex fun ω => ‖φ ω‖₂) (ρ * ‖A‖₂) with giveUp | small
    · linarith [ν.ex_nonneg _ fun ω => nonneg ω (i :: l) s (φ ω), mul_le_mul_of_nonneg_left giveUp hu]
    have common {U} (hU : ActsUnitarily U) (s) (depth : longestPhase queryLayers j l ≤ q) :=
      (congrArg (ρ * ·) (overlap_unitary hU _ A φ)).ge.trans
        (ih j s (U A) (fun ω => U (φ ω)) ρ depth hρ hρ')
    simp only [worth_cons, meanUntil_cons]
    rcases i with (_ | _ | _ | ⟨k, query, answer⟩) | _ | ⟨n, registers⟩ | ⟨n, qubits, outcomes⟩ | _ | _
    case classical.ask =>
      -- Keep only the neighbors that give the same answer.
      have rare := h.single k (s.wires ∘ query)
      generalize hcut : (fun ω => bad k (s.wires ∘ query) ∨ _) = cut at rare
      have cut_iff (ω) := iff_of_eq (congrFun hcut ω)
      have lost := overlap_cut A φ hκ hκ' hρ hρ' (fun ω => h.w_nonneg ω _ _) (h.σ_nonneg _ _)
        rare small.le
      simp only [ownMass, stepMean, ν.ex_add]
      split_ifs with hit
      · have none := overlap_le (ν := ν) hκ A fun _ => 0
        simp only [norm₂_zero, ν.ex_const, mul_zero] at none
        simp only [ite_eq_left ((cut_iff _).1 (.inl hit))] at lost
        linarith [mul_le_mul_of_nonneg_left none hρ, mul_nonneg (sq_nonneg ρ) (normSq_nonneg A),
          ν.ex_nonneg _ fun ω => nonneg ω l ((Step.ask k query answer).run (O₀ ω) s) (φ ω)]
      · refine lost.trans (le_trans (add_le_add
          (ih j ((Step.ask k query answer).run O₁ s) A _ ρ depth hρ hρ') le_rfl) ?_)
        rw [add_right_comm, add_assoc]
        refine add_le_add le_rfl (add_le_add le_rfl (ν.ex_mono fun ω => ?_))
        split_ifs with differs
        · rw [← zero_smul ℂ (φ ω), worth_smul]
          simpa using nonneg ..
        · simp only [Step.run, not_not.1 fun ne => differs ((cut_iff ω).1 (.inr ne)), le_refl]
    case queries =>
      rw [ite_eq_right (by exact not_false)]
      simp only [ownMass, stepMean, ν.ex_add, ν.ex_const_mul]
      have differs (ω z) (ne : answered (O₀ ω I.hash) registers z ≠ answered (O₁ I.hash) registers z) :
          ∃ i, O₀ ω I.hash (queryInput registers z i) ≠ O₁ I.hash (queryInput registers z i) :=
        not_forall.1 fun same => ne (by simp only [answered, same])
      rcases n with _ | n
      · have empty (ω ψ) :
            applyQueries (O₀ ω I.hash) registers ψ = applyQueries (O₁ I.hash) registers ψ :=
          funext fun z => congrArg ψ (not_not.1 fun ne => (differs ω z ne).choose.elim0)
        simpa [empty] using common (actsUnitarily_applyQueries (O₁ I.hash) registers) s depth
      have depth' : longestPhase queryLayers (j + 1) l ≤ q := by
        simpa [longestPhase, queryLayers, Instruction.queryCount] using depth
      have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.2 (by have := le_queryLayers l (j + 1); omega)
      have lost := overlap_query (ν := ν) (applyQueries (O₁ I.hash) registers A) φ
        (σ := fun z => ∑ i, σ I.hash (queryInput registers z i))
        (w := fun ω z => ∑ i, w ω I.hash (queryInput registers z i))
        (reserve depth').1 (reserve depth').2 hq pos
        (fun _ => Finset.sum_nonneg fun _ _ => h.σ_nonneg _ _)
        (fun _ _ => Finset.sum_nonneg fun _ _ => h.w_nonneg _ _ _)
        (answered_answered (O₁ I.hash) registers) (fun ω => answered_answered (O₀ ω I.hash) registers)
        (by simp) (by simp) (by simp) fun z => (h.layer _ _).mono (differs · z) le_rfl
      rw [← add_div, show (q - (j + 1 : ℕ) + 1 : ℝ) = q - j by push_cast; ring] at lost
      replace lost := (overlap_unitary (actsUnitarily_applyQueries _ registers) _ A φ).ge.trans lost
      simp only [← Finset.sum_add_distrib] at lost
      have next := ih (j + 1) s (applyQueries (O₁ I.hash) registers A)
        (fun ω => applyQueries (O₀ ω I.hash) registers (φ ω)) ρ depth' hρ hρ'
      refine (mul_le_mul_of_nonneg_left lost hρ).trans ?_
      rw [mul_add, add_comm (β * _), ← add_assoc, ← mul_assoc]
      refine add_le_add next (mul_le_mul_of_nonneg_right ?_ (ν.ex_nonneg _ fun ω =>
        Finset.sum_nonneg fun z _ =>
          mul_nonneg (Finset.sum_nonneg fun _ _ => weights _ _ _) (sq_nonneg _)))
      exact (mul_le_mul_of_nonneg_right hρ' (by positivity)).trans (by linarith)
    all_goals
      rw [ite_eq_right (by exact not_false)]
      simp only [ownMass, stepMean, zero_add]
    case measure =>
      rw [← sum_overlap_collapse qubits, ν.ex_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => ih j _ _ _ ρ depth hρ hρ'
    case restart =>
      -- All worlds start again from the same state, with a new ratio of lengths.
      generalize hy : (ν.ex fun ω => ‖φ ω‖₂) = y at *
      have y0 : 0 < y := by linarith
      have next := ih 0 s ((y : ℂ) • zeroState) (fun ω => ((‖φ ω‖₂ : ℝ) : ℂ) • zeroState)
        (ρ * ‖A‖₂ / y) ((le_max_right ..).trans depth) (div_nonneg hu y0.le)
        ((div_le_iff₀ y0).2 small.le)
      rw [meanKet_smul_const, hy, overlap, sub_self, ← normSq_eq_re] at next
      simp only [normSq_zero, normSq_smul, normSq_zeroState, meanUntil_smul, worth_smul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, norm₂_sq] at next
      refine crude.trans (le_trans (le_of_eq ?_) (next.trans_eq (congrArg (· + _) ?_)))
      · field_simp
        ring
      · rw [← norm₂_sq]
        field_simp
    case gates => exact common (actsUnitarily_applyGates _ _) s depth
    case rename => exact common (actsUnitarily_applyRename _ _ _) s depth
    all_goals exact common .id _ depth

variable (h : Neighbors ν O₁ O₀ bad σ₀ σ w) (E : QuantumProgram I In Unit) (x : Bits In)
  (hβ : 8 + 304 * E.queryDepth * σ₀ ≤ β)
include h hβ

private theorem Neighbors.at_start {g : State (In ⊕ E.Wire) → ℝ} (hg : ∀ s, 1 / 2 ≤ g s) :
    2 ≤ meanUntil O₁ bad (1 / 2) g E.instructions (.start x) zeroState +
      ν.ex (fun ω => mean (O₀ ω) (fun s => (g s)⁻¹) E.instructions (.start x) zeroState) +
      ν.ex fun ω => E.load (O₀ ω) β (fun k x => σ k x + w ω k x) x := by
  have := h.invariant hg hβ E.instructions 0 (.start x) zeroState
    (fun _ => ((1 : ℝ) : ℂ) • zeroState) 1 le_rfl zero_le_one (by norm_num)
  rw [meanKet_smul_const] at this
  simp only [ν.ex_const, Complex.ofReal_one, one_smul, overlap, sub_self, ← normSq_eq_re,
    normSq_zero, normSq_zeroState, worth, ν.ex_add] at this
  simp only [QuantumProgram.load]
  linarith

/-- **The program accepts about equally often** in a world and in its neighbors. -/
theorem Neighbors.similar : Similar (ν.ex fun ω => E.load (O₀ ω) β (fun k x => σ k x + w ω k x) x)
    (E.accepts O₁ x) (ν.ex fun ω => E.accepts (O₀ ω) x) := fun a b ha hb => by
  have h' : Neighbors ν O₁ O₀ (fun _ _ => False) σ₀ σ w :=
    { h with single := fun k x => (h.single k x).mono (fun _ => Or.imp_left False.elim) le_rfl }
  have value (O : I.Oracles) (a b : ℝ) :
      mean O (fun s => if s.wires ∘ E.output = fun _ => 1 then a else b) E.instructions (.start x)
        zeroState = b + (a - b) * E.accepts O x := by
    have const := mean_const O E.instructions (.start x) zeroState b
    rw [normSq_zeroState, one_mul] at const
    refine Eq.trans ?_ (congrArg (· + _) const)
    simp only [QuantumProgram.accepts, QuantumProgram.prob, ← mean_const_mul, ← mean_add]
    congr 1
    funext s
    split_ifs <;> ring
  have := h'.at_start E x hβ (g := fun s => if s.wires ∘ E.output = fun _ => 1 then a else b)
    fun _ => by split_ifs <;> assumption
  simp only [meanUntil_empty, apply_ite Inv.inv, value] at this
  rwa [ν.ex_add, ν.ex_const, ν.ex_const_mul] at this

/-- **It seldom makes a bad query.** -/
theorem Neighbors.reaches_le :
    E.reaches O₁ bad x ≤ 2 * ν.ex fun ω => E.load (O₀ ω) β (fun k x => σ k x + w ω k x) x := by
  have := h.at_start E x hβ (g := fun _ => 1) fun _ => by norm_num
  simp only [meanUntil_const, mean_const, normSq_zeroState, ν.ex_const, inv_one] at this
  rw [QuantumProgram.reaches]
  linarith

end ShannonKEM.KEM.Reprogramming
