import MaskedHiding.ConditionalBounds
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Finite k] [Finite K]

theorem mem_ann {U : Submodule k K} {y : K} : y ∈ ann U ↔ ∀ u ∈ U, Algebra.trace k K (u * y) = 0 := by
  simp [ann, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.IsOrtho]

theorem finrank_ann (U : Submodule k K) : finrank k (ann U) = finrank k K - finrank k U :=
  LinearMap.BilinForm.finrank_orthogonal (traceForm_nondegenerate k K) U

theorem mem_scale {U : Submodule k K} {r x : K} : x ∈ scale r U ↔ ∃ u ∈ U, r * u = x := by
  simp [scale]

theorem mem_ann_sup {U V : Submodule k K} {r y : K} :
    y ∈ ann (U ⊔ scale r V) ↔ y ∈ ann U ∧ r * y ∈ ann V := by
  simp only [mem_ann]
  constructor
  · intro h
    refine ⟨fun u hu => h u (Submodule.mem_sup_left hu), fun v hv => ?_⟩
    have := h (r * v) (Submodule.mem_sup_right (mem_scale.mpr ⟨v, hv, rfl⟩))
    rwa [show v * (r * y) = r * v * y by ring]
  · rintro ⟨h1, h2⟩ x hx
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_scale.mp hw
    rw [add_mul, map_add, h1 u hu, show r * v * y = v * (r * y) by ring, h2 v hv, add_zero]

theorem Pr_mul_mem (W : Submodule k K) {y : K} (hy : y ≠ 0) :
    ((unif K).Pr fun r => r * y ∈ W) = Nat.card W / Nat.card K := by
  rw [← Pr_card (fun x => x ∈ W), ← Pr_equiv (Equiv.mulRight₀ y hy) (fun x => x ∈ W)]; rfl

theorem span_ann_expect (U V : Submodule k K) :
    ((unif K).E fun r => (Nat.card (ann (U ⊔ scale r V)) : ℝ) - 1)
      ≤ ((Nat.card (ann U) : ℝ) - 1) * (Nat.card (ann V) / Nat.card K) :=
  mean_sub _ _ _ (fun r y hy => (mem_ann_sup.mp hy).1) fun y _ h0 =>
    (Pr_le _ fun r hr => (mem_ann_sup.mp hr).2).trans (Pr_mul_mem _ h0).le

/-- Markov form of the span step -/
theorem stepB (U V : Submodule k K) {a b d n : ℕ} (hn : finrank k K = n) (ha : a ≤ finrank k U)
    (hb : b ≤ finrank k V) (hd : d ≤ n) :
    ((unif K).Pr fun r => finrank k (U ⊔ scale r V : Submodule k K) < d)
      ≤ ((Nat.card k : ℝ) ^ (n - a) - 1) * ((Nat.card k : ℝ) ^ (n - b) / (Nat.card k : ℝ) ^ n)
        / ((Nat.card k : ℝ) ^ (n - d + 1) - 1) := by
  have l := one_lt_card (k := k)
  have hq : (Nat.card K : ℝ) = (Nat.card k : ℝ) ^ n := by
    rw [← hn]; exact_mod_cast Module.natCard_eq_pow_finrank (K := k) (V := K)
  have := Pr_dim (unif K) (ann U) (fun r => ann (U ⊔ scale r V)) (fun r y hy => (mem_ann_sup.mp hy).1)
    (x := (Nat.card k : ℝ) ^ (n - b) / (Nat.card k : ℝ) ^ n) (j := n - d + 1) (fun y _ h0 => by
      refine (Pr_le _ fun r hr => (mem_ann_sup.mp hr).2).trans ((Pr_mul_mem _ h0).le.trans ?_)
      rw [card_sub, finrank_ann, hq, hn]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ l.le (by omega)) (by positivity)) (by omega)
  refine (Pr_le _ fun r hr => ?_).trans (this.trans ?_)
  · rw [finrank_ann, hn]; omega
  · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (sub_nonneg.mpr (one_le_pow₀ l.le))
    rw [finrank_ann, hn]
    exact sub_le_sub_right (pow_le_pow_right₀ l.le (by omega)) 1

theorem span_double_prob (U : Submodule k K) :
    ((unif K).Pr fun r => finrank k (U ⊔ scale r U : Submodule k K) ≠ 2 * finrank k U)
      ≤ ((Nat.card k : ℝ) ^ finrank k U - 1) * ((Nat.card k : ℝ) ^ finrank k U / Nat.card K)
        / ((Nat.card k : ℝ) - 1) := by
  have := Pr_dim (unif K) U (fun r => U ⊓ U.comap (LinearMap.mulLeft k r)) (fun r => inf_le_left)
    (x := (Nat.card k : ℝ) ^ finrank k U / Nat.card K) (j := 1) (fun y _ h0 => by
      refine (Pr_le _ fun r hr => (show r * y ∈ U from hr.2)).trans ((Pr_mul_mem _ h0).le.trans ?_)
      rw [card_sub]) one_pos
  rw [pow_one] at this
  refine (Pr_le _ fun r hr => ?_).trans this
  by_contra hc
  have h0 : U ⊓ U.comap (LinearMap.mulLeft k r) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have h1 : ∀ u ∈ U, r * u ∈ U → u = 0 := fun u a b => by
    have : u ∈ U ⊓ U.comap (LinearMap.mulLeft k r) := ⟨a, b⟩
    rwa [h0] at this
  have h2 : U ⊓ scale r U = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨a, b⟩
    obtain ⟨u, hu, rfl⟩ := mem_scale.mp b
    simp [h1 u hu a]
  have h3 : finrank k (scale r U) = finrank k U := by
    by_cases r0 : r = 0
    · have : U = ⊥ := by
        rw [eq_bot_iff]; intro u hu; exact h1 u hu (by simp [r0])
      subst this; rw [show scale r (⊥ : Submodule k K) = ⊥ by simp [scale]]
    · exact (Submodule.equivMapOfInjective _ (mul_right_injective₀ r0) U).finrank_eq.symm
  have := Submodule.finrank_sup_add_finrank_inf_eq U (scale r U)
  rw [h2, finrank_bot, h3] at this
  omega

theorem exists_sub {V : Type} [AddCommGroup V] [Module k V] [Finite V] (U : Submodule k V) {e : ℕ}
    (h : e ≤ finrank k U) : ∃ U' ≤ U, finrank k U' = e := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h
  refine ⟨Submodule.span k (Set.range fun i => (f i : V)), Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact (f i).2
  · exact (finrank_span_eq_card (hf.map' U.subtype U.ker_subtype)).trans (by simp)

theorem stepA (U : Submodule k K) {e n : ℕ} (hn : finrank k K = n) (he : e ≤ finrank k U) :
    ((unif K).Pr fun r => finrank k (U ⊔ scale r U : Submodule k K) < 2 * e)
      ≤ ((Nat.card k : ℝ) ^ e - 1) * ((Nat.card k : ℝ) ^ e / (Nat.card k : ℝ) ^ n)
        / ((Nat.card k : ℝ) - 1) := by
  have hq : (Nat.card K : ℝ) = (Nat.card k : ℝ) ^ n := by
    rw [← hn]; exact_mod_cast Module.natCard_eq_pow_finrank (K := k) (V := K)
  obtain ⟨U', hU, rfl⟩ := exists_sub U he
  rw [← hq]
  refine (Pr_le _ fun r hr => ?_).trans (span_double_prob U')
  have : (U' ⊔ scale r U' : Submodule k K) ≤ U ⊔ scale r U := sup_le_sup hU (Submodule.map_mono hU)
  have := Submodule.finrank_mono this
  omega

omit [Finite K] in
theorem eqv_cons {n : ℕ} (y : K) (z : Fin n → K) (b : Bool) (c : Fin n → Bool) :
    eqv (Fin.cons y z : Fin (n + 1) → K) (Fin.cons b c) = (if b then y else 1 - y) * eqv z c := by
  simp [eqv, Fin.prod_univ_succ]

omit [Finite k] [Finite K] in
theorem eqSpan_cons {n : ℕ} (y : K) (z : Fin n → K) :
    eqSpan k (Fin.cons y z : Fin (n + 1) → K) = eqSpan k z ⊔ scale y (eqSpan k z) := by
  have m : ∀ (b : Bool) c, (if b then y else 1 - y) * eqv z c ∈ eqSpan k (Fin.cons y z : Fin (n + 1) → K) :=
    fun b c => Submodule.subset_span ⟨Fin.cons b c, eqv_cons y z b c⟩
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨c, rfl⟩
    rw [← Fin.cons_self_tail c, eqv_cons]
    have a : eqv z (Fin.tail c) ∈ eqSpan k z := Submodule.subset_span ⟨_, rfl⟩
    have b : y * eqv z (Fin.tail c) ∈ scale y (eqSpan k z) := Submodule.mem_map_of_mem a
    split_ifs
    · exact Submodule.mem_sup_right b
    · rw [sub_mul, one_mul]; exact sub_mem (Submodule.mem_sup_left a) (Submodule.mem_sup_right b)
  · refine sup_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨c, rfl⟩
      have := add_mem (m true c) (m false c)
      simp only [if_true, Bool.false_eq_true, if_false] at this
      rwa [show y * eqv z c + (1 - y) * eqv z c = eqv z c by ring] at this
    · unfold scale eqSpan
      rw [Submodule.map_span_le]
      rintro _ ⟨c, rfl⟩
      exact m true c

variable (k K) in
/-- chance that n coins span less than d dimensions -/
def PS (n d : ℕ) : ℝ := (unif (Fin n → K)).Pr fun r => finrank k (eqSpan k r) < d

theorem PS_zero : PS k K 0 1 = 0 := Pr_false _ fun r h => by
  have h0 : eqSpan k r = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have : eqv r (fun _ => false) ∈ eqSpan k r := Submodule.subset_span ⟨_, rfl⟩
  simp [h0, eqv] at this

theorem PS_step {n d d' : ℕ} {p : ℝ} (hp : 0 ≤ p) (h : ∀ U : Submodule k K, d ≤ finrank k U →
    ((unif K).Pr fun r => finrank k (U ⊔ scale r U : Submodule k K) < d') ≤ p) :
    PS k K (n + 1) d' ≤ PS k K n d + p * PS k K n d' := by
  have e : ∀ (y : K) (z : Fin n → K), finrank k (eqSpan k (Fin.cons y z : Fin (n + 1) → K))
      = finrank k (eqSpan k z ⊔ scale y (eqSpan k z) : Submodule k K) := fun y z => by rw [eqSpan_cons]
  unfold PS; rw [Pr_cons]; simp only [e]
  refine (E_le_bad2 _ hp le_rfl (fun _ => Pr_le_one _ _) (fun z hz => h _ (not_lt.mp hz))
    fun z hz => (Pr_false _ fun y hy => hz ?_).le).trans (add_zero _).le
  exact lt_of_le_of_lt (Submodule.finrank_mono le_sup_left) hy

theorem PS_mono {n d : ℕ} : PS k K (n + 1) d ≤ PS k K n d := by
  simpa using PS_step (k := k) (K := K) (n := n) (d := d) (d' := d) le_rfl fun U hU =>
    (Pr_false _ fun y hy => by
      have := Submodule.finrank_mono (le_sup_left (a := U) (b := scale y U)); omega).le

theorem PS_one {n d d' : ℕ} {p x : ℝ} (hp : 0 ≤ p) (h : ∀ U : Submodule k K, d ≤ finrank k U →
    ((unif K).Pr fun r => finrank k (U ⊔ scale r U : Submodule k K) < d') ≤ p) (hx : PS k K n d ≤ x) :
    PS k K (n + 1) d' ≤ x + p :=
  (PS_step hp h).trans (add_le_add hx (mul_le_of_le_one_right hp (Pr_le_one _ _)))

theorem PS_two {n d d' : ℕ} {p x : ℝ} (hp : 0 ≤ p) (h : ∀ U : Submodule k K, d ≤ finrank k U →
    ((unif K).Pr fun r => finrank k (U ⊔ scale r U : Submodule k K) < d') ≤ p) (hx : PS k K n d ≤ x) :
    PS k K (n + 2) d' ≤ x + p * (x + p) :=
  (PS_step hp h).trans (add_le_add (PS_mono.trans hx) (mul_le_mul_of_nonneg_left (PS_one hp h hx) hp))
end MaskedHiding
