import Join.ApprovalIopDefs
import LayoutProtocol.UniformProbability
/-! Column knowledge for the outer layer, and soundness of the gate test. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
open ClaimLayer

theorem eq_on {B : Type} [Field B] {p q : B[X]} {d : ℕ} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (T : Finset B)
    (hT : d < #T) (h : ∀ a ∈ T, p.eval a = q.eval a) : p = q :=
  eq_of_natDegree_lt_card_of_eval_eq' p q T h (lt_of_le_of_lt (max_le hp hq) hT)

section outer
variable {B L H D U I P C E G St Pt Ω : Type} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L] [Fintype H]
  [Fintype D] [Fintype U] [Fintype I] [Fintype P] [Fintype C] [Fintype E] [Fintype G] [Fintype St] [Fintype Pt]
  [Fintype Ω] {l : ℕ} (n : Inner B L D I P C) (κ : Module.Basis U B L) {x : I → B} {M : B[X]}

theorem wt_deg (hx : Function.Injective x) (r y δ i u) : (wt n κ x r y δ i u).natDegree ≤ Fintype.card I := by
  have := Lagrange.degree_interpolate_lt (s := univ) (fun ω => κ.repr (∑ p, δ p * n.a r y p i ω) u) hx.injOn
  exact natDegree_le_iff_degree_le.2 this.le
theorem honW_deg (hx : Function.Injective x) (hM : M.natDegree ≤ Fintype.card I) {d} {φ : Rw D U → B[X]} (h : Low d φ)
    (r y δ) : Low (d + Fintype.card I) (honW n κ x M r y δ φ) := fun u => by
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ((h _).trans (by omega))
    (natDegree_mul_le.trans (by have := h (.inr (1, u)); omega))) (natDegree_sum_le_of_forall_le _ _ fun i _ => ?_)
  exact natDegree_mul_le.trans (by have := h (.inl i); have := wt_deg n κ hx r y δ i u; omega)
/-- The sum of the true W: the mask's sum plus the batched true parts. -/
theorem honW_sum (hx : Function.Injective x) (φ : Rw D U → B[X]) (r y δ u) :
    ∑ ω, (honW n κ x M r y δ φ u).eval (x ω) = ∑ ω, (φ (.inr (0, u)) + M * φ (.inr (1, u))).eval (x ω) +
      κ.repr (∑ p, δ p * ∑ i, ∑ ω, syms x φ i ω • n.a r y p i ω) u := by
  have e : ∑ p, δ p * ∑ i, ∑ ω, syms x φ i ω • n.a r y p i ω = ∑ ω, ∑ i, syms x φ i ω • ∑ p, δ p * n.a r y p i ω := by
    simp only [mul_sum, smul_sum, mul_smul_comm]
    rw [sum_comm, sum_comm (s := (univ : Finset I))]
    exact sum_congr rfl fun i _ => sum_comm
  rw [e, map_sum, Finsupp.finsetSum_apply, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rw [honW, eval_add, eval_finsetSum, map_sum, Finsupp.finsetSum_apply]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [eval_mul, wt, Lagrange.eval_interpolate_at_node _ hx.injOn (mem_univ ω), map_smul, Finsupp.smul_apply, smul_eq_mul,
    mul_comm, syms]

variable {Γ : G → (Rw D U → B) →ₗ[B] (H → B)} {d A : ℕ} {pt : St × Pt ↪ B} {draw : Ω → Coin7 St Pt l} {dl : E → P → L}
/-- Rounds 2 and 3, once a tuple φ carries all columns that fit R and r is good for φ. -/
theorem tail (hx : Function.Injective x) (hM : M.natDegree ≤ Fintype.card I) (hA : d + Fintype.card I < A) {ε1 ε2 : ℝ}
    (h1 : 0 ≤ ε1) (ev : Evades dl ε1) (cv : Cov pt draw A ε2) (O : B → Col B H D U) (g r R y)
    (good : GoodΓ (univ.map pt) d A O (Γ g))
    (gr : ∀ φ, Low d φ → A ≤ #{a ∈ univ.map pt | FitR (Γ g) R a (O a)} →
      (∀ a ∈ univ.map pt, FitR (Γ g) R a (O a) → On φ a (O a).2) → n.True r y (syms x φ) → n.test r y → n.Wit (syms x φ)) :
    ∃ φ : Rw D U → B[X], Off ε1 fun θ : E => ∀ W 𝒜, ε2 < Pr (Acc n κ x M Γ d pt draw ⟨g, r, R, y, dl θ, W⟩ O 𝒜) →
      n.Wit (syms x φ) ∧ Low d φ ∧ (∀ a ∈ univ.map pt, FitR (Γ g) R a (O a) → On φ a (O a).2) ∧
      A ≤ #{a ∈ univ.map pt | a ∈ 𝒜 ∧ Fits n κ x M Γ ⟨g, r, R, y, dl θ, W⟩ a (O a)} := by
  have big : ∀ δ W 𝒜, ε2 < Pr (Acc n κ x M Γ d pt draw ⟨g, r, R, y, δ, W⟩ O 𝒜) →
      Clear n κ x d (⟨g, r, R, y, δ, W⟩ : Pre B L H U P C G) ∧
      A ≤ #{a ∈ univ.map pt | a ∈ 𝒜 ∧ Fits n κ x M Γ ⟨g, r, R, y, δ, W⟩ a (O a)} := fun δ W 𝒜 h => by
    refine ⟨by_contra fun c => ?_, not_lt.1 fun c => ?_⟩
    · rw [Pr_false fun ω a => c a.1] at h
      exact absurd ((Pr_nonneg _).trans (cv (fun _ => False) (by simp; omega))) (not_le.2 h)
    · exact absurd ((Pr_mono fun ω a => a.2).trans (cv _ (by convert c))) (not_le.2 h)
  have sub : ∀ δ W (𝒜 : Finset B), {a ∈ univ.map pt | a ∈ 𝒜 ∧ Fits n κ x M Γ ⟨g, r, R, y, δ, W⟩ a (O a)} ⊆
      {a ∈ univ.map pt | FitR (Γ g) R a (O a)} := fun δ W 𝒜 a ha =>
    mem_filter.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2.2.1⟩
  by_cases hR : Low d R ∧ A ≤ #{a ∈ univ.map pt | FitR (Γ g) R a (O a)}
  swap
  · exact ⟨0, fun _ => False, (Pr_false fun _ h => h).trans_le h1, fun θ _ W 𝒜 h =>
      (hR ⟨(big _ W 𝒜 h).1.1, (big _ W 𝒜 h).2.trans (card_le_card (sub _ W 𝒜))⟩).elim⟩
  obtain ⟨φ, lo, on⟩ := good R hR.1 _ (filter_subset _ _) hR.2 fun a ha => (mem_filter.1 ha).2
  have on' : ∀ a ∈ univ.map pt, FitR (Γ g) R a (O a) → On φ a (O a).2 := fun a ha f => on a (mem_filter.2 ⟨ha, f⟩)
  let err : P → L := fun p => y p - ∑ i, ∑ ω, syms x φ i ω • n.a r y p i ω
  let c0 : L := κ.equivFun.symm fun u => ∑ ω, (φ (.inr (0, u)) + M * φ (.inr (1, u))).eval (x ω)
  refine ⟨φ, fun θ => err ≠ 0 ∧ ∑ p, dl θ p * err p = c0, ?_, fun θ nb W 𝒜 h => ?_⟩
  · by_cases e0 : err = 0
    · exact (Pr_false fun θ h => h.1 e0).trans_le h1
    · exact (Pr_mono fun θ h => h.2).trans (ev err e0 c0)
  obtain ⟨cl, cnt⟩ := big _ W 𝒜 h
  refine ⟨gr φ lo hR.2 on' (fun p => sub_eq_zero.1 (congrFun (by_contra fun e0 => nb ⟨e0, ?_⟩ : err = 0) p)) cl.2.1,
    lo, on', cnt⟩
  have eW : ∀ u, W u = honW n κ x M r y (dl θ) φ u := fun u =>
    eq_on (cl.2.2.1 u) (honW_deg n κ hx hM lo r y _ u) _ (lt_of_lt_of_le hA cnt) fun a ha => by
      have o := on a (sub _ W 𝒜 ha)
      rw [(mem_filter.1 ha).2.2.2 u, honW]
      simp only [eval_add, eval_mul, eval_finsetSum, o _]
  refine κ.equivFun.injective (funext fun u => ?_)
  have s := cl.2.2.2 u
  simp only [eW, honW_sum n κ hx] at s
  simp only [c0, err, LinearEquiv.apply_symm_apply, mul_sub, sum_sub_distrib, map_sub, Pi.sub_apply,
    Module.Basis.equivFun_apply, ← s, add_sub_cancel_right]

/-- Column knowledge, given that bad hashes are rare (la) and lists are short (lb). -/
theorem knows_of (hx : Function.Injective x) (hM : M.natDegree ≤ Fintype.card I) (hA : d + Fintype.card I < A)
    {ε : ℕ → ℝ} {εa Λ εr : ℝ} (h0 : εa + Λ * εr ≤ ε 0) (hr : 0 ≤ εr) (hΛ : 0 ≤ Λ) (h1 : 0 ≤ ε 1)
    (la : ∀ O : B → Col B H D U, Pr (fun g => ¬ GoodΓ (univ.map pt) d A O (Γ g)) ≤ εa)
    (lb : ∀ O : B → Rw D U → B, ∃ Lst : Finset (Rw D U → B[X]), (#Lst : ℝ) ≤ Λ ∧ ∀ φ, Low d φ → ∀ T ⊆ univ.map pt,
      A ≤ #T → (∀ a ∈ T, On φ a (O a)) → φ ∈ Lst)
    (sn : n.Sound εr) (ev : Evades dl (ε 1)) (cv : Cov pt draw A (ε 2)) : Knows n κ x M Γ d pt draw dl A ε := by
  intro O
  obtain ⟨Lst, cL, hL⟩ := lb fun a => (O a).2
  let Br : C → Prop := fun r => ∃ φ ∈ Lst.filter (fun φ => ¬ n.Wit (syms x φ)), ∃ y, n.True r y (syms x φ) ∧ n.test r y
  have pB : Pr Br ≤ Λ * εr := (union_le _ _ (c := fun _ => εr) (fun φ hφ => sn _ (mem_filter.1 hφ).2) fun r h => h).trans (by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast card_filter_le _ _) cL) hr)
  refine ⟨fun o => ¬ GoodΓ (univ.map pt) d A O (Γ o.1) ∨ Br o.2, ?_, fun o nb R y => ?_⟩
  · refine (Pr_prod_le (Bad := fun g => ¬ GoodΓ (univ.map pt) d A O (Γ g)) zero_le_one (mul_nonneg hΛ hr)
      (fun _ _ => Pr_le_one _) fun g hg => (Pr_mono fun r h => h.resolve_left hg).trans pB).trans ?_
    rw [mul_one]; linarith [la O]
  refine tail n κ hx hM hA h1 ev cv O o.1 o.2 R y (not_not.1 fun h => nb (.inl h)) fun φ lo c on tr te => ?_
  exact by_contra fun nw => nb (.inr ⟨φ, mem_filter.2 ⟨hL φ lo _ (filter_subset _ _) c fun a ha =>
    on a (mem_filter.1 ha).1 (mem_filter.1 ha).2, nw⟩, y, tr, te⟩)

end outer

section gates
variable {B L T P S Gt : Type} {m : ℕ} [Field B] [Field L] [Algebra B L] [Fintype L] [Fintype Gt] [Fintype S]
  (Z : Gates B L T P S Gt m)
/-- X B - C - Z Q - Z^2 Σ Y^i claim_i -/
noncomputable def Gates.gap (t : T) : L[X] :=
  (Lagrange.interpolate univ Z.p (Z.x t) * Lagrange.interpolate univ Z.p (Z.b t) - Lagrange.interpolate univ Z.p (Z.c t) -
    Lagrange.nodal univ Z.p * Z.Q t).map (algebraMap B L) -
  (Lagrange.nodal univ Z.p).map (algebraMap B L) ^ 2 * ∑ i : Fin m, monomial i (Z.cl i t)
theorem Gates.gap_eval (r y t) (h : Z.Vals r y t) (σ) : (Z.gap t).eval (r σ : L) = Z.e r y σ * Z.f r y σ - Z.v r y σ := by
  obtain ⟨a, b, c⟩ := h σ
  rw [a, b, c]
  simp only [gap, at', van, eval_sub, eval_mul, eval_pow, eval_map_algebraMap, map_sub, map_mul, eval_finsetSum,
    eval_monomial, mul_comm (Z.cl _ t)]
  ring
theorem Gates.low [Nonempty Gt] (t) (hQ : (Z.Q t).natDegree < Fintype.card Gt) :
    (Lagrange.interpolate univ Z.p (Z.x t) * Lagrange.interpolate univ Z.p (Z.b t) - Lagrange.interpolate univ Z.p (Z.c t) -
    Lagrange.nodal univ Z.p * Z.Q t).natDegree < 2 * Fintype.card Gt := by
  have i : ∀ w, (Lagrange.interpolate univ Z.p w).natDegree ≤ Fintype.card Gt - 1 := fun w =>
    natDegree_le_iff_degree_le.2 (Lagrange.degree_interpolate_le w Z.p.injective.injOn)
  have z : (Lagrange.nodal univ Z.p).natDegree = Fintype.card Gt := Lagrange.natDegree_nodal
  have := Fintype.card_pos (α := Gt)
  have a := natDegree_mul_le (p := Lagrange.interpolate univ Z.p (Z.x t)) (q := Lagrange.interpolate univ Z.p (Z.b t))
  have b := natDegree_mul_le (p := Lagrange.nodal univ Z.p) (q := Z.Q t)
  have := i (Z.x t); have := i (Z.b t); have := i (Z.c t)
  exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (by omega) (by omega)))
    (by omega))
theorem Gates.gap_ne [Nonempty Gt] (t) (hQ : (Z.Q t).natDegree < Fintype.card Gt) (nw : ¬ Z.Wit t) : Z.gap t ≠ 0 := by
  intro h
  have e := sub_eq_zero.1 h
  have mo : ((Lagrange.nodal univ Z.p).map (algebraMap B L) ^ 2).Monic := (Lagrange.nodal_monic.map _).pow 2
  have s0 : ∑ i : Fin m, monomial (i : ℕ) (Z.cl i t) = 0 := by_contra fun s => by
    have a := (natDegree_map_le (f := algebraMap B L)).trans_lt (Z.low t hQ)
    rw [e, mo.natDegree_mul' s, natDegree_pow, natDegree_map, Lagrange.natDegree_nodal, card_univ] at a
    omega
  rw [s0, mul_zero, Polynomial.map_eq_zero] at e
  refine nw ⟨fun g => ?_, fun i => ?_⟩
  · have := congrArg (eval (Z.p g)) e
    simpa [Lagrange.eval_interpolate_at_node _ Z.p.injective.injOn (mem_univ g), Lagrange.eval_nodal_at_node (mem_univ g),
      sub_eq_zero, -Lagrange.interpolate_apply] using this
  · simpa [coeff_monomial, Fin.val_inj] using congrArg (coeff · (i : ℕ)) s0
theorem Gates.gap_deg [Nonempty Gt] (t) (hQ : (Z.Q t).natDegree < Fintype.card Gt) :
    (Z.gap t).natDegree ≤ 2 * Fintype.card Gt + m - 1 := by
  have a := (natDegree_map_le (f := algebraMap B L)).trans_lt (Z.low t hQ)
  refine (natDegree_sub_le _ _).trans (max_le (by omega) ?_)
  rcases m with _ | m
  · simp
  refine natDegree_mul_le.trans ?_
  have : (∑ i : Fin (m + 1), monomial (i : ℕ) (Z.cl i t)).natDegree ≤ m :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2)
  rw [natDegree_pow, natDegree_map, Lagrange.natDegree_nodal, card_univ]; omega
end gates

/-- The gate test is sound: each r σ must be a root of a nonzero polynomial of degree below 2n + m. -/
theorem Gates.sound {B L D I P S Gt : Type} {m : ℕ} [Field B] [Field L] [Algebra B L] [Fintype L] [Fintype D] [Fintype I]
    [Fintype Gt] [Nonempty Gt] [Fintype S] (Z : Gates B L (D → I → B) P S Gt m) (a)
    (hQ : ∀ t, (Z.Q t).natDegree < Fintype.card Gt) (tv : ∀ r y t, (Z.inner a).True r y t → Z.Vals r y t) :
    (Z.inner a).Sound (∏ σ, ((2 * Fintype.card Gt + m - 1 : ℕ) : ℝ) / #(Z.Rs σ)) := fun t nw => by
  refine (Pr_mono (F := fun r : ∀ σ, Z.Rs σ => ∀ σ, (Z.gap t).eval (r σ : L) = 0) fun r ⟨y, tr, te⟩ σ => by
    rw [Z.gap_eval r y t (tv r y t tr), te σ, sub_self]).trans ?_
  have := Pr_pi (A := fun σ => Z.Rs σ) fun σ ρ => (Z.gap t).eval (ρ : L) = 0
  refine le_trans (le_of_eq (by convert this)) (prod_le_prod₀ (fun _ _ => Pr_nonneg _) fun σ _ => ?_)
  rw [← Fintype.card_coe (Z.Rs σ)]
  refine Pr_le_of_card (le_trans ?_ ((card_roots' _).trans (Z.gap_deg t (hQ t))))
  refine le_trans (card_le_card_of_injOn Subtype.val (fun ρ h => ?_) Subtype.val_injective.injOn) (Multiset.toFinset_card_le _)
  exact Multiset.mem_toFinset.2 ((mem_roots (Z.gap_ne t (hQ t) nw)).2 (mem_filter.1 h).2)
end LoggedLedger.ApprovalProof
