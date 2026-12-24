import Extraction.AllWitnesses
/-! The one-replay lemma (K_i = 1). -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems
section tape
variable {Ω V : Type} [Fintype Ω] (μ : Law Ω) (val : Ω → Option V)
noncomputable def failP (n : ℕ) (u : V) : ℝ := μ.Ex n fun l => ind (∃ U, filt val 1 u ∅ l = .fail U)
theorem failP_succ (n : ℕ) (u : V) : failP μ val (n + 1) u =
    μ.P (fun a => val a ≠ none ∧ val a ≠ some u) + (1 - μ.P fun a => val a ≠ none) * failP μ val n u := by
  rw [← Law.P_not, Law.P, Law.P, ← Law.E_mul', ← Law.E_add, failP, Law.Ex_succ]
  refine μ.E_congr fun a => ?_
  have full : ∀ (v : V) (l : List Ω), filt val 1 u {v} l = .fail {v} := fun v l => by cases l <;> simp [filt]
  cases h : val a with
  | none => simp [filt, h, ind_pos, ind_neg, failP]
  | some v => by_cases e : v = u <;> simp [filt, h, e, ind_pos, ind_neg, full, Law.Ex_const]
theorem failP_le (u : V) (n : ℕ) : μ.P (fun a => val a ≠ none) * failP μ val n u ≤ failP μ val 1 u := by
  have h0 : failP μ val 0 u = 0 := by simp [failP, Law.Ex_zero, filt, ind]
  have h1 := failP_succ μ val 0 u
  rw [h0, mul_zero, add_zero, zero_add] at h1
  induction n with
  | zero => rw [h0, mul_zero, h1]; exact μ.P_nonneg _
  | succ n ih => rw [failP_succ, ← h1]; nlinarith [μ.P_le_one fun a => val a ≠ none]
/-- υ_s: the filter fails for the value of an independent draw. -/
noncomputable def eta (n : ℕ) : ℝ := μ.E fun H => (val H).elim 0 (failP μ val n)
theorem eta_nonneg (n : ℕ) : 0 ≤ eta μ val n := μ.E_nonneg fun H => by
  cases val H; exacts [le_rfl, Law.E_nonneg _ fun _ => ind_nonneg _]
theorem eta_sq (n : ℕ) : eta μ val n ^ 2 ≤ eta μ val 1 := by
  have h1 : eta μ val n ≤ μ.P fun a => val a ≠ none := μ.E_mono fun H => by
    cases h : val H
    · exact ind_nonneg _
    · rw [ind_pos (by simp [h])]; exact Law.E_le _ fun _ => ind_le_one _
  have h2 : μ.P (fun a => val a ≠ none) * eta μ val n ≤ eta μ val 1 := by
    rw [eta, ← Law.E_mul]; refine μ.E_mono fun H => ?_
    cases val H; exacts [by simp, failP_le μ val _ n]
  nlinarith [eta_nonneg μ val n]
end tape

namespace MainLine
variable {S : Sys} (M : MainLine S)
/-- Success of the strict finder: pick one of k slots, draw once from its s_i, compare the values. -/
noncomputable def psi (i k : ℕ) [NeZero k] (slot : M.Run → Fin k → Option S.Proof) : ℝ :=
  (Law.uniform (Fin k)).E fun j => M.Pr 1 fun H tp => ∃ π ∈ M.Out H, slot H j = some π ∧ ∃ U, M.Fil i H tp π = .fail U

/-- δ_i² ≤ N_i n_i δ'_i, where δ'_i is psi. -/
theorem replay_kind (id : S.Ty) (i : ℕ) (hi : i ≤ (S.iop id).last) (hK : S.K id i = 1) (k : ℕ) [NeZero k]
    (slot : M.Run → Fin k → Option S.Proof) (hslot : ∀ H, ∀ π ∈ M.Out H, π.id = id → ∃ j, slot H j = some π) (n : ℕ) :
    M.Pr n (M.FWin id i) ^ 2 ≤ M.N id i * (k * M.psi i k slot) := by
  let κ : M.Fork → ℝ := fun s => ind ((M.t.qry s).id = id ∧ (M.t.qry s).i = i)
  let G : M.Fork → M.Run → List M.Run → ℝ := fun s H l =>
    κ s * (M.val s H).elim 0 fun u => ind (∃ U, filt (M.val s) 1 u ∅ l = .fail U)
  have mean : ∀ n, M.Mean n (fun H tp => ((M.t.log H).map fun e => G e.1 H (tp e.1)).sum) =
      ∑ s, M.reach s * κ s * eta (M.t.draw S.oracle s) (M.val s) n := fun n => by
    rw [Mean_log]; refine sum_congr rfl fun s _ => ?_
    simp only [G, Law.Ex_mul, Law.E_mul, mul_assoc]
    refine congrArg _ (congrArg _ (Law.E_congr _ fun H => ?_))
    cases M.val s H; exacts [Law.Ex_const _ _ _, rfl]
  have Geq : ∀ s H l, G s H l = ind (∃ π ∈ M.Out H, π.id = id ∧ M.node H π i = some s ∧
      ∃ U, filt (M.val s) (S.K π.id i) (π.val i) ∅ l = .fail U) := by
    intro s H l
    have : G s H l = ind (((M.t.qry s).id = id ∧ (M.t.qry s).i = i) ∧
        ∃ u, M.val s H = some u ∧ ∃ U, filt (M.val s) 1 u ∅ l = .fail U) := by
      rw [ind_and]; refine congrArg (κ s * ·) ?_; cases M.val s H <;> simp [ind]
    rw [this]; refine congrArg _ (propext ⟨?_, ?_⟩)
    · rintro ⟨⟨e1, rfl⟩, u, hv, h⟩
      obtain ⟨π, hat, rfl⟩ := M.val_eq.mp hv
      have e2 := hat.id.symm.trans e1
      exact ⟨π, hat.2.1, e2, M.node_eq.mpr ⟨hat.1, hat.2.2.2.symm⟩, by rwa [e2, hK]⟩
    · rintro ⟨π, hπ, rfl, hs, h⟩
      obtain ⟨hat, rfl⟩ := M.at_of_node hπ hi hs
      exact ⟨⟨hat.id, rfl⟩, _, hat.val, by rwa [hK] at h⟩
  have nd : ∀ H, (M.t.log H).Nodup := fun H => List.Nodup.of_map _ (List.Nodup.of_map _ (M.fresh H))
  have up : M.Pr n (M.FWin id i) ≤ ∑ s, M.reach s * κ s * eta (M.t.draw S.oracle s) (M.val s) n := by
    rw [← mean]; refine M.Mean_mono n fun H tp _ => ?_
    simp only [Geq, ← List.sum_toFinset _ (nd H)]
    refine (ind_mono ?_).trans (ind_exists _ _)
    rintro ⟨π, hπ, rfl, U, h⟩
    obtain ⟨s, hs, he⟩ := M.node_spec hπ i hi
    exact ⟨_, List.mem_toFinset.mpr he, π, hπ, rfl, hs, U, by simpa only [Fil, hs, Option.elim_some] using h⟩
  have low : ∑ s, M.reach s * κ s * eta (M.t.draw S.oracle s) (M.val s) 1 ≤ k * M.psi i k slot := by
    have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
    simp only [psi, Law.E, Law.uniform, Fintype.card_fin, ← mul_sum, one_div, mul_inv_cancel_left₀ k0]
    rw [← mean]; refine (M.Mean_mono 1 (g := fun H tp => ∑ j, ind (∃ π ∈ M.Out H, slot H j = some π ∧
      ∃ U, M.Fil i H tp π = .fail U)) fun H tp _ => ?_).trans (Law.E_sum _ _ _).le
    simp only [Geq, ← List.sum_toFinset _ (nd H)]
    refine (sum_le_sum (g := fun e => ∑ j, ind (∃ π, slot H j = some π ∧ M.node H π i = some e.1) *
      ind (∃ π ∈ M.Out H, slot H j = some π ∧ ∃ U, M.Fil i H tp π = .fail U)) fun e _ => ?_).trans ?_
    · simp only [← ind_and]
      refine (ind_mono ?_).trans (ind_exists _ _)
      rintro ⟨π, hπ, e1, hs, U, h⟩
      obtain ⟨j, hj⟩ := hslot H π hπ e1
      exact ⟨j, mem_univ _, ⟨π, hj, hs⟩, π, hπ, hj, U, by simpa only [Fil, hs, Option.elim_some] using h⟩
    · rw [sum_comm]; refine sum_le_sum fun j _ => ?_
      rw [← sum_mul, sum_ind]
      refine mul_le_of_le_one_left (ind_nonneg _) (Nat.cast_le_one.mpr (card_le_one.mpr fun a ha b hb => ?_))
      obtain ⟨ha, π, h1, h2⟩ := mem_filter.mp ha
      obtain ⟨hb, π', h1', h2'⟩ := mem_filter.mp hb
      obtain rfl : π = π' := Option.some.inj (h1.symm.trans h1')
      exact M.uniq (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) (congrArg _ (Option.some.inj (h2.symm.trans h2')))
  have w0 : ∀ s, 0 ≤ M.reach s * κ s := fun s => mul_nonneg (Tree.reach_nonneg _ _ s) (ind_nonneg _)
  refine (pow_le_pow_left₀ (Law.E_nonneg _ fun _ => ind_nonneg _) up 2).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left low (M.N_nonneg id i)))
  rw [N_eq]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun s _ => w0 s) (fun s _ => mul_nonneg (w0 s) (eta_nonneg _ _ _))
    fun s _ => ?_
  rw [mul_pow, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_left (eta_sq _ _ n) (sq_nonneg _)

/-- Cauchy–Schwarz over kinds: (Σ δ_i)² ≤ Q Σ 2^-b_i c_i, with c_i = n_i δ'_i. -/
theorem replay_sum (Q : ℕ) (hQ : ∀ H, M.t.nq H ≤ Q) (δ c : S.Ty → ℕ → ℝ) (c0 : ∀ id i, 0 ≤ c id i)
    (h : ∀ id, ∀ i ≤ (S.iop id).last, δ id i ^ 2 ≤ M.N id i * c id i) :
    S.sumKinds δ ≤ √(Q * S.sumKinds fun id i => c id i / 2 ^ S.b id i) := by
  refine Real.le_sqrt_of_sq_le (le_trans ?_ (mul_le_mul_of_nonneg_right ((M.query_budget Q hQ (fun id i => 2 ^ S.b id i) 1
    zero_le_one fun id i _ => by simp).trans (mul_one _).le) (S.sumKinds_nonneg fun id i => div_nonneg (c0 id i) (by positivity))))
  simp only [Sys.sumKinds, sum_sigma']
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (by positivity) (M.N_nonneg _ _))
    (fun x _ => div_nonneg (c0 _ _) (by positivity)) fun x hx => (h _ _ ?_).trans (le_of_eq (by field_simp))
  exact Nat.lt_succ_iff.mp (mem_range.mp (mem_sigma.mp hx).2)
end MainLine
end TapeTheorems
