import OneWayHelp.Inverter.Patterns
import OneWayHelp.Inverter.Norms

/-!
# One session at a time

For a query that is fixed in advance, we want to compare what a strategy earns from a pattern with the number of real
preimages, on average over the oracle. This file shows that the ratio is a product of one *factor* for each session of
the pattern, although each action may depend on the whole oracle and on all the earlier outcomes.

The paper handles the same dependence by the chain rule for entropy (Section 12.4). Here Minkowski's inequality does it.
-/

noncomputable section
namespace OneWayHelp

open Classical in
/-- The indicator of a proposition. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num

theorem ind_and (P P' : Prop) : ind (P ∧ P') = ind P * ind P' := by by_cases P <;> by_cases P' <;> simp [ind, *]

theorem ind_mono {P P' : Prop} (h : P → P') : ind P ≤ ind P' := by by_cases P <;> by_cases P' <;> simp_all [ind]

theorem ex_ind {Ω : Type} (μ : Law Ω) (E : Ω → Prop) : (μ.ex fun ω => ind (E ω)) = μ.pr E := rfl

section OneSession
variable {Z A O R : Type} [Finite O] [Nonempty O] {q : ℝ} {new : Z → A → O → Set R}

/-- When the session is drawn from `μ`, the best action does no better than if each record `c` were available with
probability `m c`. Here `H ω V` stands for what can be earned afterwards when the records `V` are available and the
other sessions are `ω`. All that is known of it is that its norm is at most the square root of a weighted count of
tickets. -/
def NoBetterThan (q : ℝ) (μ : Law Z) (new : Z → A → O → Set R) (m : R → ℝ) : Prop :=
  ∀ (Ω T : Type) [Fintype T] (ν : Law Ω) (H : Ω → Set R → ℝ) (w : T → ℝ) (c : T → R), (∀ t, 0 ≤ w t) →
    (∀ ω, Monotone (H ω)) → (∀ V, NormLE ν q (fun ω => H ω V) √(∑ t, w t * ind (c t ∈ V))) →
    NormLE (μ.prod ν) q (fun x => ⨆ a, (unif O).ex fun o => H x.2 (new x.1 a o)) √(∑ t, w t * m (c t))

variable [Finite Z] [Nonempty Z] {real : Z → Set R}

/-- An added key does no better than `K` times the real ones. Part of the session may be held fixed for the comparison:
`resample` draws the rest again. -/
def HasFactor (q : ℝ) (new : Z → A → O → Set R) (real : Z → Set R) (K : ℝ) : Prop :=
  ∃ (resample : Z → Law Z) (m : Z → R → ℝ), (unif Z).bind resample = unif Z ∧ (∀ z c, 0 ≤ m z c) ∧
    (∀ z, NoBetterThan q (resample z) new (m z)) ∧
    ∀ c, ((unif Z).ex fun z => m z c) ≤ K * (unif Z).pr fun z => c ∈ real z

theorem HasFactor.mono {K K' : ℝ} (h : HasFactor q new real K) (le : K ≤ K') : HasFactor q new real K' :=
  let ⟨resample, m, h₁, h₂, h₃, h₄⟩ := h
  ⟨resample, m, h₁, h₂, h₃, fun c => (h₄ c).trans (mul_le_mul_of_nonneg_right le (Law.pr_nonneg ..))⟩

theorem NoBetterThan.hasFactor {m : R → ℝ} (h : NoBetterThan q (unif Z) new m) (nonneg : ∀ c, 0 ≤ m c) {K : ℝ}
    (le : ∀ c, m c ≤ K * (unif Z).pr fun z => c ∈ real z) : HasFactor q new real K :=
  ⟨fun _ => unif Z, fun _ => m, Law.bind_const .., fun _ => nonneg, fun _ => h, fun c =>
    (Law.ex_const ..).trans_le (le c)⟩

/-- The crude bound, which holds for every exponent: one choice does no better than all the choices `b` together. This
is the comparison of the two orders in Lemma 12.2. -/
theorem HasFactor.of_cover [Nonempty A] {B : Type} [Fintype B] (hq : 2 ≤ q) (all : Z → B → O → Set R)
    (cover : ∀ z a o, ∃ b, new z a o ⊆ all z b o) {K : ℝ}
    (le : ∀ c, ((unif Z).ex fun z => ∑ b, (unif O).pr fun o => c ∈ all z b o) ≤ K * (unif Z).pr fun z => c ∈ real z) :
    HasFactor q new real K := by
  refine ⟨Law.pure, fun z c => ∑ b, (unif O).pr fun o => c ∈ all z b o, Law.bind_pure _,
    fun _ _ => Finset.sum_nonneg fun _ _ => Law.pr_nonneg .., fun z Ω T _ ν H w c hw mono norm => ?_, le⟩
  have nonneg (ω V) : 0 ≤ H ω V := (norm V).nonneg ω
  have count (V : Set R) : √(∑ t, w t * ind (c t ∈ V)) ^ 2 = _ :=
    Real.sq_sqrt (Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (ind_nonneg _))
  have together := (NormLE.ex (unif O) fun o => NormLE.sum (by linarith) (S := Finset.univ) fun b _ =>
    (norm (all z b o)).sq hq).sqrt
  have each := together.of_le (g := fun ω => ⨆ a, (unif O).ex fun o => H ω (new z a o))
    (fun ω => Real.iSup_nonneg fun _ => Law.ex_nonneg _ _ fun _ => nonneg ..)
    fun ω => ciSup_le fun a => Real.le_sqrt_of_sq_le <| (Law.ex_sq_le ..).trans <| Law.ex_mono _ fun o => by
      obtain ⟨b, hb⟩ := cover z a o
      exact (pow_le_pow_left₀ (nonneg ..) (mono ω hb) 2).trans
        (Finset.single_le_sum (f := fun b => H ω (all z b o) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b))
  refine ⟨each.one_le, fun _ => Real.iSup_nonneg fun _ => Law.ex_nonneg _ _ fun _ => nonneg .., Real.sqrt_nonneg _,
    (each.trans (le_of_eq (congrArg _ ?_))).le⟩
  simp only [count, Law.ex_sum, Law.ex_const_mul, ex_ind, Finset.mul_sum]
  exact Finset.sum_comm

end OneSession

variable {ι T : Type} {Z R A O : ι → Type} [Fintype ι] [DecidableEq ι] [Fintype T] [∀ σ, Finite (O σ)]
  [∀ σ, Nonempty (O σ)] [∀ σ, Finite (A σ)] (Q : Tickets R T) (new : ∀ σ, Z σ → Side → A σ → O σ → Set (R σ)) {q : ℝ}

omit [DecidableEq ι] in
theorem Tickets.count_eq_sum (s : State R) : Q.count s = ∑ t, Q.weight t * ∏ σ, ind (Q.record t σ ∈ s σ) := by
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : ∀ σ, Q.record t σ ∈ s σ <;> simp [Valid, ind, Fintype.prod_boole, h]

/-- The bounds for single sessions combine, from the last session of the pattern back to the first. -/
theorem norm_earns (hq : 1 ≤ q) (μ : ∀ σ, Law (Z σ)) {m : ∀ σ, R σ → ℝ} (hm : ∀ σ c, 0 ≤ m σ c) {Γ : Pattern ι}
    (distinct : (Γ.map Prod.fst).Nodup) (h : ∀ p ∈ Γ, NoBetterThan q (μ p.1) (fun z => new p.1 z p.2) (m p.1))
    (s : State R) :
    NormLE (Law.pi μ) q (fun D => earns Q (fun σ => new σ (D σ)) Γ s)
      √(∑ t, Q.weight t * ∏ σ, if σ ∈ Γ.map Prod.fst then m σ (Q.record t σ) else ind (Q.record t σ ∈ s σ)) := by
  induction Γ generalizing s with
  | nil => simpa [earns, Q.count_eq_sum] using NormLE.const hq (Real.sqrt_nonneg _)
  | cons p Γ ih =>
    obtain ⟨σ, k⟩ := p
    obtain ⟨notin, distinct⟩ : σ ∉ Γ.map Prod.fst ∧ _ := List.nodup_cons.1 distinct
    let w (t : T) : ℝ := Q.weight t *
      ∏ τ ∈ Finset.univ.erase σ, if τ ∈ Γ.map Prod.fst then m τ (Q.record t τ) else ind (Q.record t τ ∈ s τ)
    have split (t : T) (f : ι → ℝ)
        (hf : ∀ τ, τ ≠ σ → f τ = if τ ∈ Γ.map Prod.fst then m τ (Q.record t τ) else ind (Q.record t τ ∈ s τ)) :
        Q.weight t * ∏ τ, f τ = w t * f σ := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ σ), ← mul_assoc,
        Finset.prod_congr rfl fun τ hτ => hf τ (Finset.ne_of_mem_erase hτ)]
    have step := h (σ, k) List.mem_cons_self _ T (Law.pi μ)
      (fun D V => earns Q (fun σ => new σ (D σ)) Γ (Function.update s σ V)) w (fun t => Q.record t σ)
      (fun t => mul_nonneg (Q.weight_nonneg t)
        (Finset.prod_nonneg fun τ _ => by split_ifs; exacts [hm .., ind_nonneg _]))
      (fun D => (earns_mono Q _ Γ).comp Function.update_mono)
      fun V => (ih distinct (fun p hp => h p (List.mem_cons_of_mem _ hp)) (Function.update s σ V)).trans <|
        le_of_eq <| congrArg _ <| Finset.sum_congr rfl fun t _ => by
          rw [split t _ fun τ e => by rw [Function.update_of_ne e], ite_eq_right notin, Function.update_self]
    refine ⟨hq, fun D => earns_nonneg .., Real.sqrt_nonneg _, le_of_eq_of_le ?_ (step.trans (le_of_eq ?_)).le⟩
    · rw [Law.ex_pi_update μ σ, Law.ex_prod']
      refine Law.ex_congr _ fun D => Law.ex_congr _ fun z => ?_
      have same : earns Q (fun τ => new τ (Function.update D σ z τ)) Γ = earns Q (fun τ => new τ (D τ)) Γ :=
        earns_congr Q fun τ hτ => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hτ notin)]
      simp only [earns, same, Function.update_self]
    · refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
      rw [split t _ fun τ e => by simp only [List.map_cons, List.mem_cons, e, false_or], ite_eq_left (by simp)]

/-- **The factors multiply.** -/
theorem ex_earns_sq_le [∀ σ, Finite (Z σ)] [∀ σ, Nonempty (Z σ)] (real : ∀ σ, Z σ → Set (R σ)) (hq : 2 ≤ q)
    {side : ι → Side} {K : ι → ℝ} (h : ∀ σ, HasFactor q (fun z => new σ z (side σ)) (real σ) (K σ)) {Γ : Pattern ι}
    (distinct : (Γ.map Prod.fst).Nodup) (sides : ∀ p ∈ Γ, side p.1 = p.2) :
    ((unif (∀ σ, Z σ)).ex fun D => earns Q (fun σ => new σ (D σ)) Γ (fun σ => real σ (D σ)) ^ 2) ≤
      (∏ σ ∈ (Γ.map Prod.fst).toFinset, K σ) * (unif (∀ σ, Z σ)).ex fun D => Q.count fun σ => real σ (D σ) := by
  choose resample m uniform nonneg better mean using h
  -- Draw the oracle, and then draw parts of the pattern's sessions again.
  let μ (σ : ι) (z : Z σ) : Law (Z σ) := if σ ∈ Γ.map Prod.fst then resample σ z else .pure z
  have twice : unif (∀ σ, Z σ) = (unif (∀ σ, Z σ)).bind fun D => Law.pi fun σ => μ σ (D σ) := by
    rw [unif_pi, ← Law.pi_bind]
    refine congrArg _ (funext fun σ => ?_)
    by_cases mem : σ ∈ Γ.map Prod.fst
    · simp only [μ, ite_eq_left mem]; exact (uniform σ).symm
    · simp only [μ, ite_eq_right mem]; exact (Law.bind_pure _).symm
  let f (t : T) (σ : ι) (z : Z σ) : ℝ :=
    if σ ∈ Γ.map Prod.fst then m σ z (Q.record t σ) else ind (Q.record t σ ∈ real σ z)
  have f0 (t σ z) : 0 ≤ f t σ z := by simp only [f]; split_ifs; exacts [nonneg .., ind_nonneg _]
  have inner (D : ∀ σ, Z σ) : ((Law.pi fun σ => μ σ (D σ)).ex fun D' =>
      earns Q (fun σ => new σ (D' σ)) Γ (fun σ => real σ (D' σ)) ^ 2) ≤ ∑ t, Q.weight t * ∏ σ, f t σ (D σ) := by
    have norm := ((norm_earns Q new (by linarith) (fun σ => μ σ (D σ)) (fun σ => nonneg σ (D σ)) distinct
      (fun p hp => by
        simpa only [μ, ite_eq_left (List.mem_map_of_mem (f := Prod.fst) hp), sides p hp] using better p.1 (D p.1))
      fun σ => real σ (D σ)).sq hq).ex_le
    refine le_of_eq_of_le (Law.ex_congr_support _ fun D' hD' => congrArg (· ^ 2) ?_) (norm.trans_eq (Real.sq_sqrt
      (Finset.sum_nonneg fun t _ => mul_nonneg (Q.weight_nonneg t) (Finset.prod_nonneg fun σ _ => f0 t σ (D σ)))))
    refine earns_congr_state Q _ fun σ hσ => congrArg _ ?_
    simpa only [μ, ite_eq_right hσ, Law.support_pure, Finset.mem_singleton] using Law.mem_support_pi.1 hD' σ
  calc _ ≤ (unif (∀ σ, Z σ)).ex fun D => ∑ t, Q.weight t * ∏ σ, f t σ (D σ) := by
        conv_lhs => rw [twice]
        exact Law.ex_mono _ inner
    _ ≤ _ := by
      simp only [Q.count_eq_sum, Law.ex_sum, Law.ex_const_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [ex_unif_prod (f t), ex_unif_prod fun σ z => ind (Q.record t σ ∈ real σ z), mul_left_comm,
        ← Fintype.prod_ite_mem (List.toFinset _), ← Finset.prod_mul_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun σ _ => Law.ex_nonneg _ _ (f0 t σ)) fun σ _ => ?_)
        (Q.weight_nonneg t)
      by_cases mem : σ ∈ Γ.map Prod.fst
      · simpa only [f, List.mem_toFinset, ite_eq_left mem, ex_ind] using mean σ (Q.record t σ)
      · simp only [f, List.mem_toFinset, ite_eq_right mem, one_mul, le_refl]

end OneWayHelp
