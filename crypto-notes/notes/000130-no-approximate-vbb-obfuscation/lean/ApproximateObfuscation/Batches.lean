import ApproximateObfuscation.Statements
import ApproximateObfuscation.Background.Machines
import ApproximateObfuscation.Background.Strings
import ApproximateObfuscation.Batches.Planting
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# Agreement just above one half (Section 6)

The family of Theorem 1.1 answers a batch of `T` queries to the family of Section 3. It hides the secret because a batch can be
answered query by query. From a circuit that gets just over half of the batches right, planting makes a circuit that errs on
few single queries, and the extractor of Section 4 reads the key from that one. The last repetitions are combined by a bitwise
majority, where the paper takes the most frequent result.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

/-- Fair coins can choose a block, if the number of blocks is a power of two. -/
theorem psample_fin_two_pow {α : Type} {e : α → Tree} {T : α → ℕ} (hT : PTime e T) :
    PSample e fun a => unif (Fin (2 ^ Nat.clog 2 (T a))) := by
  obtain ⟨φ, hφ⟩ := Listed.exists_equiv (e := e) (ι := fun a => Str (Nat.clog 2 (T a)))
    (κ := fun a => Fin (2 ^ Nat.clog 2 (T a))) (.cube (by ptime) (by ptime)) (by ptime) (by simp)
  exact (PSample.law (f := fun a x => φ a x) (by ptime) hφ.unlam).congr fun a => (law_bijective (φ a).bijective).symm

/-! ## The family -/

/-- The family `F_κ (x₁, …, x_T) = (f_{k,ρ} x₁, …, f_{k,ρ} x_T)`, with the key `κ = (k, ρ)`. -/
abbrev CheckedFamily.batch (f : CheckedFamily) (T : ℕ → ℕ) : Family where
  rest n := f.rest n + f.seed n
  inputs n := T n * f.inputs n
  outputs n := T n * f.outputs n
  eval n κ x := toBlocks.symm fun i => f.eval n (κ.1, left κ.2) (right κ.2) (toBlocks x i)

variable {𝒜 : Attackers} {f : CheckedFamily} {T p d : ℕ → ℕ} [∀ n, NeZero (T n)]

theorem CheckedFamily.IsEfficient.batch (hf : f.IsEfficient) (hT : PTime enc T) (mono : Monotone T) :
    (f.batch T).IsEfficient := by
  have rest := hf.rest.ptime
  have seed := hf.seed.ptime
  have inputs := hf.inputs.ptime
  have outputs := hf.outputs.ptime
  have eval := efficient_iff.1 hf.eval
  refine ⟨?_, ?_, ?_, ?_, fun m n lt => Nat.mul_lt_mul_of_le_of_lt (mono lt.le) (hf.grows lt) (NeZero.pos _)⟩ <;> efficient

/-- A batch can be answered query by query. -/
theorem CheckedFamily.Hides.batch (h : f.Hides 𝒜) (hf : f.IsEfficient) (hT : PTime enc T) : (f.batch T).Hides 𝒜 := by
  have inputs := hf.inputs.ptime
  have outputs := hf.outputs.ptime
  have hides := HidesSecret.nonadaptive h (ι := fun n => Fin (T n)) (fun _ x => toBlocks x) (fun _ _ ys => toBlocks.symm ys)
    (by efficient) (by efficient) (by ptime) (by ptime) (default := fun _ _ => 0) (by ptime)
  refine fun D hD => (hides D hD).congr fun n => Law.ex_congr _ fun w => Law.ex_congr _ fun w' => Eq.symm ?_
  exact ex_unif_equiv (Fin.appendEquiv (f.rest n) (f.seed n)).symm fun r =>
    (D n).accepts w (fun x => toBlocks.symm fun i => f.eval n (w, r.1) r.2 (toBlocks x i)) -
      (D n).accepts w' fun x => toBlocks.symm fun i => f.eval n (w, r.1) r.2 (toBlocks x i)

/-! ## The extractor -/

/-- One run of the extractor: hardwire random trials, and extract from the circuit that takes their majority. -/
theorem CheckedFamily.Extractable.once (h : f.Extractable fun n => 1 / d n) (hf : f.IsEfficient) (errors : f.MeasuresErrors)
    (hT : PTime enc T) (position : PSample enc fun n => unif (Fin (T n))) (hp : PTime enc p) (hd : PTime enc d)
    (pos : ∀ n, 0 < p n ∧ 0 < d n) (long : ∀ n, 20 * d n * p n ^ 2 ≤ T n) :
    ∃ Ext : ∀ n, Netlist (Fin (T n * f.inputs n)) (Fin (T n * f.outputs n)) → Law (Str n), PPT Ext ∧
      ∀ n κ C, distance C.run ((f.batch T).eval n κ) ≤ 1 / 2 - 1 / p n → 3 / 4 ≤ (Ext n C).pr (· = κ.1) := by
  obtain ⟨Ext, fast, extracts⟩ := h
  have inputs := hf.inputs.ptime
  have outputs := hf.outputs.ptime
  let k (n : ℕ) := 20 * d n * f.outputs n
  obtain ⟨m, hm, m_eq⟩ : ∃ m : ℕ → ℕ, PTime enc m ∧ ∀ n, m n = 2 * k n * p n ^ 2 :=
    ⟨_, by simp only [k]; ptime, fun _ => rfl⟩
  obtain ⟨C', hC', computes⟩ := PTime.exists_netlist
    (e := ext (ext enc fun n => Netlist (Fin (T n * f.inputs n)) (Fin (T n * f.outputs n))) fun a =>
      Fin (m a.1) → Fin (T a.1) × (Fin (T a.1) → Str (f.inputs a.1)))
    (f := fun a => planting (fun xs => toBlocks (a.1.2.run (toBlocks.symm xs))) a.2) (by unfold planting; ptime)
  refine ⟨fun n C => ((unif (Fin (T n) × (Fin (T n) → Str (f.inputs n)))).iid (Fin (m n))).bind fun trials =>
    (Ext n (C' ⟨⟨n, C⟩, trials⟩)).map fun key => key.1, ?_, fun n κ C near => ?_⟩
  · simp only [← unif_prod_unif]
    exact ppt_iff.2 (.bind (by ptime) ((fast.call PTime.self.weaken.weaken hC').map PTime.var.fst))
  have p_pos : (0 : ℝ) < p n := Nat.cast_pos.2 (pos n).1
  have d_pos : (0 : ℝ) < d n := Nat.cast_pos.2 (pos n).2
  let single := f.eval n (κ.1, left κ.2) (right κ.2)
  let error (trials) := distance (C' ⟨⟨n, C⟩, trials⟩).run single
  let coins := (unif (Fin (T n) × (Fin (T n) → Str (f.inputs n)))).iid (Fin (m n))
  have batches : distance (fun xs => toBlocks (C.run (toBlocks.symm xs))) (fun xs i => single (xs i)) ≤ 1 / 2 - 1 / p n := by
    refine le_trans (Law.pr_mono _ fun xs => mt fun eq => ?_) ((pr_unif_equiv toBlocks.symm _).trans_le near)
    simp [eq, single]
  have mean : coins.ex error ≤ 1 / (20 * d n) + 1 / (20 * d n) := by
    simp only [error, computes]
    refine (ex_distance_planting_le (k := k n) (by positivity) batches (le_of_eq ?_)).trans (add_le_add ?_ ?_)
    · rw [m_eq]
      push_cast
      field_simp
    · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
      exact_mod_cast (Nat.lt_two_pow_self (n := k n)).le
    · refine one_div_le_one_div_of_le (by positivity) ?_
      rw [Fintype.card_fin, one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
      exact_mod_cast long n
  have markov : (coins.pr fun trials => 1 / d n < error trials) ≤ 1 / 10 := by
    refine (coins.pr_gt_le (fun _ => Law.pr_nonneg _ _) (by positivity)).trans ((div_le_iff₀ (by positivity)).2 ?_)
    exact mean.trans_eq (by field_simp; norm_num)
  have failure := coins.ex_le_add_pr (φ := fun trials => 1 - (Ext n (C' ⟨⟨n, C⟩, trials⟩)).pr (·.1 = κ.1)) (c := 1 / 10)
    (bad := fun trials => 1 / d n < error trials) (by norm_num) (fun _ => sub_le_self _ (Law.pr_nonneg _ _))
    fun trials close => by
      have rate := errors.lipschitz n (κ.1, left κ.2) (C' ⟨⟨n, C⟩, trials⟩).run single
      rw [errors.zero, zero_add] at rate
      linarith [(extracts n _ _ (rate.trans (not_lt.1 close))).trans
        (Law.pr_mono _ (E' := (·.1 = κ.1)) fun _ eq => congrArg Prod.fst eq)]
  rw [Law.ex_sub, Law.ex_const] at failure
  change _ ≤ coins.ex fun trials => (Ext n (C' ⟨⟨n, C⟩, trials⟩)).pr (·.1 = κ.1)
  linarith

/-- Repetition raises the probability of success from `3 / 4` to `1 - 2⁻ⁿ`. -/
theorem Family.extractable_of_often {F : Family} {δ : ℕ → ℝ}
    {Ext : ∀ n, Netlist (Fin (F.inputs n)) (Fin (F.outputs n)) → Law (Str n)} (fast : PPT Ext)
    (often : ∀ n κ C, distance C.run (F.eval n κ) ≤ δ n → 3 / 4 ≤ (Ext n C).pr (· = κ.1)) : F.Extractable δ := by
  refine ⟨fun n C => ((Ext n C).iid (Fin (16 * n))).map fun ws => vote ws, by efficient [fast.call], fun n κ C near => ?_⟩
  have wrong := pr_vote_ne_le (Ext n C) (fun w => w) κ.1 (γ := 1 / 4) (m := 16 * n) (k := n + n) (by norm_num)
    (by push_cast; linarith) fun j => le_trans (by norm_num) ((often n κ C near).trans (Law.pr_mono _ fun _ eq => congrFun eq j))
  have small : (n : ℝ) / 2 ^ (n + n) ≤ 1 / 2 ^ n := by
    rw [pow_add, ← div_div]
    exact div_le_div_of_nonneg_right (div_le_one_of_le₀ (by exact_mod_cast n.lt_two_pow_self.le) (by positivity))
      (by positivity)
  simp only [Law.pr_not] at wrong
  rw [Law.pr_map]
  linarith

/-- **Theorem 1.1** follows from Propositions 3.2 and 3.3. -/
theorem SingleQueryFamily.robust (h : SingleQueryFamily) : RobustlyUnobfuscatableFunctions := by
  rintro 𝒜 oneWay p two_le ⟨b, below⟩
  obtain ⟨f, c, c_pos, efficient, errors, hides, extractable⟩ := h 𝒜 oneWay
  have p_pos (n : ℕ) : 0 < p n := two_pos.trans_le (two_le n)
  -- The batch size is the least power of two that is at least `20 / (δ γ²)`.
  have bound : PTime enc fun n : ℕ => 20 * (c * (n + 1)) * poly b n ^ 2 := by ptime
  let T (n : ℕ) := 2 ^ Nat.clog 2 (20 * (c * (n + 1)) * poly b n ^ 2)
  have hT : PTime enc T := by simp only [T]; ptime
  have mono : Monotone T := fun m n le => Nat.pow_le_pow_right two_pos (Nat.clog_mono_right 2 (by unfold poly; gcongr))
  obtain ⟨Ext, fast, often⟩ := CheckedFamily.Extractable.once (T := T) (p := poly b) (d := fun n => c * (n + 1))
    (by simpa using extractable) efficient errors hT (psample_fin_two_pow bound) (.poly b .self) (by ptime)
    (fun n => ⟨(p_pos n).trans_le (below n), Nat.mul_pos c_pos n.succ_pos⟩) fun _ => Nat.le_pow_clog one_lt_two _
  refine ⟨f.batch T, efficient.batch hT mono, hides.batch efficient hT,
    Family.extractable_of_often fast fun n κ C near => often n κ C (near.trans (sub_le_sub_left ?_ _))⟩
  exact one_div_le_one_div_of_le (Nat.cast_pos.2 (p_pos n)) (Nat.cast_le.2 (below n))

end ApproximateObfuscation
