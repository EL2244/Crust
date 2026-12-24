import Shared.Probability.Entropy.Families

/-!
# The inequalities of Shearer and Han

A random set of indices is `S k`, for `k` drawn from a law `ρ`. If it contains each index with probability at least `p`,
it gets at least a fraction `p` of the entropy. If it contains each with probability at most `p`, it gets at most a
fraction `p` of the information, or of the divergence from a product law.
-/

noncomputable section

open Real

/-- The `t` elements of largest weight. -/
theorem Finset.exists_subset_largest {ι : Type*} (s : Finset ι) (w : ι → ℝ) {t : ℕ} (h : t ≤ s.card) :
    ∃ S ⊆ s, S.card = t ∧ ∀ i ∈ S, ∀ j ∈ s, j ∉ S → w j ≤ w i := by
  classical
  induction t with
  | zero => exact ⟨∅, by simp⟩
  | succ t ih =>
    obtain ⟨S, sub, rfl, top⟩ := ih (by omega)
    obtain ⟨a, ha, best⟩ := (s \ S).exists_max_image w
      (Finset.sdiff_nonempty.2 fun le => by have := Finset.card_le_card le; omega)
    rw [Finset.mem_sdiff] at ha
    refine ⟨insert a S, Finset.insert_subset ha.1 sub, Finset.card_insert_of_notMem ha.2, fun i hi j hj out => ?_⟩
    have out' : j ∉ S := fun e => out (Finset.mem_insert_of_mem e)
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact best j (Finset.mem_sdiff.2 ⟨hj, out'⟩)
    · exact top i hi j hj out'

namespace Law

variable {Ω α β γ ι κ : Type*} {A : ι → Type*} [Fintype ι] (μ : Law Ω) (X : ∀ i, Ω → A i) (Z : Ω → γ) {p : ℝ}

private theorem ex_sum_mem (ρ : Law κ) (S : κ → Finset ι) (w : ι → ℝ) :
    (ρ.ex fun k => ∑ i ∈ S k, w i) = ∑ i, ρ.pr (i ∈ S ·) * w i := by
  classical
  simp only [pr_eq, ← ex_mul_const, ← ex_sum]
  exact ρ.ex_congr fun k => by simp

/-! ## Shearer's inequality -/

theorem shearer_cond (ρ : Law κ) (S : κ → Finset ι) (h : ∀ i, p ≤ ρ.pr (i ∈ S ·)) :
    p * μ.condEntropy (fun ω i => X i ω) Z ≤ ρ.ex fun k => μ.condEntropy (fun ω (i : S k) => X i ω) Z := by
  obtain ⟨w, each, total, part⟩ := μ.exists_entropy_shares X Z
  refine le_trans ?_ (ρ.ex_mono fun k => part (S k))
  rw [← total, ex_sum_mem, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (each i).1
theorem shearer (ρ : Law κ) (S : κ → Finset ι) (h : ∀ i, p ≤ ρ.pr (i ∈ S ·)) :
    p * (μ.map fun ω i => X i ω).entropy ≤ ρ.ex fun k => (μ.map fun ω (i : S k) => X i ω).entropy := by
  simpa only [condEntropy_const] using μ.shearer_cond X (fun _ => ()) ρ S h

/-- Shearer's inequality for sets that cover every index at least `t` times. -/
theorem shearer_cover_cond [DecidableEq ι] (J : Finset κ) (S : κ → Finset ι) {t : ℕ}
    (h : ∀ i, t ≤ (J.filter (i ∈ S ·)).card) :
    t * μ.condEntropy (fun ω i => X i ω) Z ≤ ∑ k ∈ J, μ.condEntropy (fun ω (i : S k) => X i ω) Z := by
  obtain ⟨w, each, total, part⟩ := μ.exists_entropy_shares X Z
  refine le_trans ?_ (Finset.sum_le_sum fun k _ => part (S k))
  have count : ∑ k ∈ J, ∑ i ∈ S k, w i = ∑ i, (J.filter (i ∈ S ·)).card * w i := by
    simp only [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    exact (Finset.sum_congr rfl fun k _ => by simp).trans Finset.sum_comm
  rw [← total, count, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h i)) (each i).1
theorem shearer_cover [DecidableEq ι] (J : Finset κ) (S : κ → Finset ι) {t : ℕ} (h : ∀ i, t ≤ (J.filter (i ∈ S ·)).card) :
    t * (μ.map fun ω i => X i ω).entropy ≤ ∑ k ∈ J, (μ.map fun ω (i : S k) => X i ω).entropy := by
  simpa only [condEntropy_const] using μ.shearer_cover_cond X (fun _ => ()) J S h

/-- Shearer's inequality for the entropy that is missing, when `X i` could have as much as `c i`. -/
theorem shearer_deficiency_cond (ρ : Law κ) (S : κ → Finset ι) (h : ∀ i, ρ.pr (i ∈ S ·) ≤ p) (c : ι → ℝ)
    (hc : ∀ i, μ.condEntropy (X i) Z ≤ c i) :
    (ρ.ex fun k => ∑ i ∈ S k, c i - μ.condEntropy (fun ω (i : S k) => X i ω) Z) ≤
      p * (∑ i, c i - μ.condEntropy (fun ω i => X i ω) Z) := by
  obtain ⟨w, each, total, part⟩ := μ.exists_entropy_shares X Z
  refine (ρ.ex_mono fun k => sub_le_sub_left (part (S k)) _).trans ?_
  simp only [← total, ← Finset.sum_sub_distrib]
  rw [ex_sum_mem, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sub_nonneg.2 ((each i).2.trans (hc i)))
theorem shearer_deficiency (ρ : Law κ) (S : κ → Finset ι) (h : ∀ i, ρ.pr (i ∈ S ·) ≤ p) (c : ι → ℝ)
    (hc : ∀ i, (μ.map (X i)).entropy ≤ c i) :
    (ρ.ex fun k => ∑ i ∈ S k, c i - (μ.map fun ω (i : S k) => X i ω).entropy) ≤
      p * (∑ i, c i - (μ.map fun ω i => X i ω).entropy) := by
  simpa only [condEntropy_const] using
    μ.shearer_deficiency_cond X (fun _ => ()) ρ S h c (by simpa only [condEntropy_const] using hc)

/-- Shearer's inequality for the information that `Z` has about independent variables. -/
theorem shearer_mutualInfo (indep : μ.MutuallyIndep X) (ρ : Law κ) (S : κ → Finset ι) (h : ∀ i, ρ.pr (i ∈ S ·) ≤ p) :
    (ρ.ex fun k => μ.mutualInfo (fun ω (i : S k) => X i ω) Z) ≤ p * μ.mutualInfo (fun ω i => X i ω) Z := by
  simpa only [mutualInfo, indep.entropy_restrict, indep.entropy_family] using
    μ.shearer_deficiency_cond X Z ρ S h _ fun i => μ.condEntropy_le_entropy (X i) Z

private theorem klDiv_from_product (ν : ∀ i, Law (A i)) (h : ∀ ω ∈ μ.support, ∀ i, X i ω ∈ (ν i).support) :
    klDiv (μ.map fun ω i => X i ω) (Law.pi ν) =
      (∑ i, (μ.ex fun ω => -logb 2 ((ν i).mass (X i ω))) - (μ.map fun ω i => X i ω).entropy) * log 2 := by
  rw [klDiv, entropy, ex_map, ex_map, ← ex_sum, ← ex_sub, ← ex_mul_const]
  refine μ.ex_congr_support fun ω hω => ?_
  rw [← logb_mul_log one_lt_two, logb_div (mass_pos (mem_support_map.2 ⟨ω, hω, rfl⟩)).ne'
    (mass_pos (mem_support_pi.2 (h ω hω))).ne', mass_pi, logb_prod _ _ fun i _ => (mass_pos (h ω hω i)).ne',
    Finset.sum_neg_distrib]
  ring

/-- Shearer's inequality for the divergence from a product law. -/
theorem shearer_klDiv (μ : Law (∀ i, A i)) (ν : ∀ i, Law (A i)) (sub : μ.support ⊆ (Law.pi ν).support)
    (ρ : Law κ) (S : κ → Finset ι) (h : ∀ i, ρ.pr (i ∈ S ·) ≤ p) :
    (ρ.ex fun k => klDiv (μ.map fun x (i : S k) => x i) (Law.pi fun i : S k => ν i)) ≤ p * klDiv μ (Law.pi ν) := by
  have mem (x) (hx : x ∈ μ.support) := mem_support_pi.1 (sub hx)
  have := μ.shearer_deficiency (fun i x => x i) ρ S h (fun i => μ.ex fun x => -logb 2 ((ν i).mass (x i))) fun i =>
    entropy_le_crossEntropy (μ := μ.map fun x => x i) (ν := ν i) fun a ha => by
      obtain ⟨x, hx, rfl⟩ := mem_support_map.1 ha
      exact mem x hx i
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right this log_two_pos.le).trans_eq ?_)
  · rw [← ex_mul_const]
    refine ρ.ex_congr fun k => ?_
    rw [← Finset.sum_coe_sort]
    exact klDiv_from_product μ (fun (i : S k) x => x i) (fun i => ν i) fun x hx i => mem x hx i
  · rw [mul_assoc]
    exact congrArg (p * ·) (klDiv_from_product μ (fun i x => x i) ν mem).symm

/-! ## Han's inequality -/

theorem han [DecidableEq ι] : (Fintype.card ι - 1 : ℕ) * (μ.map fun ω i => X i ω).entropy ≤
    ∑ j, (μ.map fun ω (i : (Finset.univ.erase j : Finset ι)) => X i ω).entropy :=
  μ.shearer_cover X Finset.univ (fun j => Finset.univ.erase j) fun i =>
    (Finset.card_erase_of_mem (Finset.mem_univ i)).ge.trans (Finset.card_le_card fun j => by simp [@eq_comm _ j])

/-- Some `t` of `n` variables have a fraction `t / n` of the entropy. -/
theorem exists_restrict_condEntropy_ge {t : ℕ} (h : t ≤ Fintype.card ι) : ∃ S : Finset ι, S.card = t ∧
    t * μ.condEntropy (fun ω i => X i ω) Z ≤ Fintype.card ι * μ.condEntropy (fun ω (i : S) => X i ω) Z := by
  classical
  obtain ⟨w, -, total, part⟩ := μ.exists_entropy_shares X Z
  obtain ⟨S, -, rfl, top⟩ := Finset.univ.exists_subset_largest w h
  refine ⟨S, rfl, le_trans ?_ (mul_le_mul_of_nonneg_left (part S) (Nat.cast_nonneg _))⟩
  have : ∑ _i ∈ S, ∑ j ∈ Sᶜ, w j ≤ ∑ i ∈ S, ∑ _j ∈ Sᶜ, w i :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => top i hi j (Finset.mem_univ j) (Finset.mem_compl.1 hj)
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at this
  rw [← total, ← Finset.sum_add_sum_compl S, ← Finset.card_add_card_compl S, Nat.cast_add]
  linarith

/-- Han's inequality for variables that are exchangeable given `Z`: any `t` of the `n` have a fraction `t / n` of the
entropy. -/
theorem han_exchangeable_cond (X : ι → Ω → α) (Z : Ω → γ)
    (h : ∀ σ : Equiv.Perm ι, (μ.map fun ω => (fun i => X (σ i) ω, Z ω)) = μ.map fun ω => (fun i => X i ω, Z ω))
    (S : Finset ι) :
    S.card * μ.condEntropy (fun ω i => X i ω) Z ≤ Fintype.card ι * μ.condEntropy (fun ω (i : S) => X i ω) Z := by
  classical
  obtain ⟨T, card, le⟩ := μ.exists_restrict_condEntropy_ge X Z S.card_le_univ
  have e : {i // i ∈ S} ≃ {i // i ∈ T} := Fintype.equivOfCardEq (by simp [card])
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm ι, ∀ i : S, σ i = e i := by
    have e' : {i // i ∉ S} ≃ {i // i ∉ T} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr e])
    refine ⟨(Equiv.sumCompl (· ∈ S)).symm.trans ((e.sumCongr e').trans (Equiv.sumCompl (· ∈ T))), fun i => ?_⟩
    rw [Equiv.trans_apply, show (Equiv.sumCompl (· ∈ S)).symm i = .inl i from (Equiv.symm_apply_eq _).2 rfl]
    rfl
  have same := congrArg (fun ν : Law ((ι → α) × γ) => ν.condEntropy (fun w (i : S) => w.1 i) Prod.snd) (h σ)
  refine le.trans (mul_le_mul_of_nonneg_left (le_trans ?_ same.le) (Nat.cast_nonneg _))
  refine μ.condEntropy_mono _ Z (fun ω (i : S) => X (σ i) ω) Z fun ω _ ω' _ z => ⟨z, fun x => funext fun i => ?_⟩
  simpa [hσ] using congrFun x (e.symm i)
theorem han_exchangeable (X : ι → Ω → α)
    (h : ∀ σ : Equiv.Perm ι, (μ.map fun ω i => X (σ i) ω) = μ.map fun ω i => X i ω) (S : Finset ι) :
    S.card * (μ.map fun ω i => X i ω).entropy ≤ Fintype.card ι * (μ.map fun ω (i : S) => X i ω).entropy := by
  simpa only [condEntropy_const] using
    μ.han_exchangeable_cond X (fun _ => ()) (fun σ => congrArg (fun ν : Law (ι → α) => ν.map (·, ())) (h σ)) S

end Law

/-- Shearer's product theorem: a set of tuples is bounded by its projections. -/
theorem Finset.card_pow_le_prod_card_restrict {ι κ : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, DecidableEq (A i)] {F : Finset (∀ i, A i)} (hF : F.Nonempty) (J : Finset κ) (S : κ → Finset ι) {t : ℕ}
    (h : ∀ i, t ≤ (J.filter (i ∈ S ·)).card) : F.card ^ t ≤ ∏ k ∈ J, (F.image fun x (i : S k) => x i).card := by
  have pos (k : κ) : (0 : ℝ) < (F.image fun x (i : S k) => x i).card := Nat.cast_pos.2 (Finset.card_pos.2 (hF.image _))
  have le := ((unifOn F hF).shearer_cover (fun i x => x i) J S h).trans (Finset.sum_le_sum fun k _ =>
    Law.entropy_le_logb_card_of_subset _ (s := F.image fun x (i : S k) => x i) fun y hy => by simpa using hy)
  rw [show ((unifOn F hF).map fun x i => x i) = unifOn F hF from rfl, Law.entropy_unifOn, ← logb_pow,
    ← logb_prod _ _ fun k _ => (pos k).ne',
    logb_le_logb one_lt_two (pow_pos (Nat.cast_pos.2 (Finset.card_pos.2 hF)) t) (Finset.prod_pos fun k _ => pos k)] at le
  exact_mod_cast le
