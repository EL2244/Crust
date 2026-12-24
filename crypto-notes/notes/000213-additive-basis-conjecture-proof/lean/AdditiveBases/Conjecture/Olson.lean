import AdditiveBases.Statements
import AdditiveBases.Background.Nilpotent
import AdditiveBases.Conjecture.GroupRing
/-!
# 5.1. Two facts about group rings

Olson's lemma, and the combination of a product in a subgroup with one in the quotient.

The proof of Olson's lemma works for any generators, and for those of a cyclic decomposition its bound is attained. Together
these show that d(K) does not depend on the decomposition, and that it is at most `q - 1` times the number of generators.
-/
noncomputable section
namespace AdditiveBases
open Finset AddMonoidAlgebra
variable {p : ℕ} {ι E K Δ : Type*} [AddCommGroup K] [AddCommGroup Δ]

variable (p K) in
/-- The augmentation ideal, which the factors X^g - 1 generate. -/
def augmentation : Ideal (GroupRing p K) := Ideal.span (Set.range (factor p))

theorem factor_mem_augmentation (g : K) : factor p g ∈ augmentation p K := Ideal.subset_span ⟨g, rfl⟩

/-- Every factor is a combination of the factors of the generators. -/
theorem augmentation_eq_span {g : ι → K} (generates : AddSubgroup.closure (Set.range g) = ⊤) :
    augmentation p K = Ideal.span (Set.range fun i => factor p (g i)) := by
  refine le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 fun x => ?_))
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => factor_mem_augmentation _))
  have hx : x ∈ AddSubgroup.closure (Set.range g) := generates ▸ AddSubgroup.mem_top x
  induction hx using AddSubgroup.closure_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact Ideal.subset_span ⟨i, rfl⟩
  | zero => rw [factor_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [factor_add]; exact add_mem (add_mem hx hy) (Ideal.mul_mem_left _ _ hy)
  | neg x _ hx =>
    have inverse := factor_add (p := p) (-x) x
    rw [neg_add_cancel, factor_zero] at inverse
    rw [show factor p (-x) = (-1 - factor p (-x)) * factor p x by linear_combination -inverse]
    exact Ideal.mul_mem_left _ _ hx

variable [Fact p.Prime]

theorem factor_pow_eq_zero (hK : IsPGroup p (Multiplicative K)) {g : K} {r : ℕ} (h : (r + 1) • g = 0) :
    factor p g ^ (r + 1) = 0 := by
  obtain ⟨m, order⟩ : ∃ m, addOrderOf g = p ^ m := hK.exists_orderOf_eq_pow (.ofAdd g)
  refine pow_eq_zero_of_le (Nat.le_of_dvd r.succ_pos (addOrderOf_dvd_iff_nsmul_eq_zero.2 h)) ?_
  rw [order, factor_pow, ← order, addOrderOf_nsmul_eq_zero, factor_zero]

/-- Olson's lemma for arbitrary generators `gᵢ` with `(rᵢ + 1) gᵢ = 0`: a nonzero product has at most `∑ rᵢ` factors. -/
theorem augmentation_pow_of_generators [Fintype ι] (hK : IsPGroup p (Multiplicative K)) {g : ι → K} {r : ι → ℕ}
    (generates : AddSubgroup.closure (Set.range g) = ⊤) (order : ∀ i, (r i + 1) • g i = 0) :
    augmentation p K ^ (∑ i, r i + 1) = 0 := by
  rw [augmentation_eq_span generates]
  exact span_pow_eq_zero fun i => factor_pow_eq_zero hK (order i)

/-! ## The standard generators of Z_q₁ ⊕ ⋯ ⊕ Z_qₛ -/

section Standard
variable {s : ℕ} (q : Fin s → ℕ)

/-- The generator of summand `i`. -/
def generator (i : Fin s) : (i : Fin s) → ZMod (q i) := Pi.single i 1

theorem closure_generator : AddSubgroup.closure (Set.range (generator q)) = ⊤ := by
  refine (AddSubgroup.eq_top_iff' _).2 fun x => univ_sum_single x ▸ sum_mem fun i _ => ?_
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (x i)
  rw [← ha, ← zsmul_one, Pi.single_smul]
  exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self (f := generator q) i)) a

theorem nsmul_generator {i : Fin s} (pos : 0 < q i) : (q i - 1 + 1) • generator q i = 0 := by
  rw [Nat.sub_add_cancel pos, generator, ← Pi.single_smul]
  simp

/-- Among `qᵢ - 1` copies of each generator `i`, only the empty set has sum zero. -/
theorem eq_empty_of_sum_generator {U : Finset (Σ i, Fin (q i - 1))} (sum : ∑ e ∈ U, generator q e.1 = 0) : U = ∅ :=
  eq_empty_of_forall_notMem fun ⟨i, a⟩ used => by
    -- Coordinate `i` of the sum counts the copies of generator `i`, and there are between 1 and `qᵢ - 1`.
    have coordinate : (∑ e ∈ U, generator q e.1) i = #{a | ⟨i, a⟩ ∈ U} := by
      rw [← Fintype.sum_ite_mem, Finset.sum_apply, Fintype.sum_sigma, Fintype.sum_eq_single i]
      · simp [generator, apply_ite (fun x : (i : Fin s) → ZMod (q i) => x i)]
      · intro j ne; simp [generator, apply_ite (fun x : (i : Fin s) → ZMod (q i) => x i), ne.symm]
    rw [sum, eq_comm, Pi.zero_apply, ZMod.natCast_eq_zero_iff] at coordinate
    have many := Nat.le_of_dvd (card_pos.2 ⟨a, by simpa using used⟩) coordinate
    have few := (card_le_univ {a | ⟨i, a⟩ ∈ U}).trans_eq (Fintype.card_fin _)
    have := a.pos
    omega

/-- Olson's bound is attained by taking generator `i` as a factor `qᵢ - 1` times. -/
theorem standard_product_ne_zero : ∏ i, factor p (generator q i) ^ (q i - 1) ≠ 0 := by
  have := product_ne_zero_of_zeroSumFree (p := p) (v := fun e : Σ i, Fin (q i - 1) => generator q e.1) (T := univ)
    fun U _ => eq_empty_of_sum_generator q
  simpa [Fintype.prod_sigma] using this

end Standard

/-! ## The number d(K) -/

variable [Finite K]

variable (K) in
/-- The structure theorem, with the summands numbered. -/
theorem exists_cyclic_decomposition : ∃ (s : ℕ) (q : Fin s → ℕ), Nonempty (K ≃+ ((i : Fin s) → ZMod (q i))) := by
  obtain ⟨ι, _, q, -, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' K
  exact ⟨_, _, ⟨(e.trans (DirectSum.addEquivProd _)).trans
    (RingEquiv.piCongrLeft' (fun i => ZMod (q i)) (Fintype.equivFin ι)).toAddEquiv⟩⟩

theorem augmentation_pow_of_decomposition (hK : IsPGroup p (Multiplicative K)) {s : ℕ} {q : Fin s → ℕ}
    (e : K ≃+ ((i : Fin s) → ZMod (q i))) (d : ℕ) : augmentation p K ^ (d + 1) = 0 ↔ ∑ i, (q i - 1) ≤ d := by
  constructor
  · refine fun nil => not_lt.1 fun long => standard_product_ne_zero (p := p) q ?_
    have zero : ∏ i, factor p (e.symm (generator q i)) ^ (q i - 1) = 0 := eq_zero_of_mem_pow nil long <| by
      rw [← prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (factor_mem_augmentation _) _
    simpa [map_factor, -mapDomainRingHom_apply] using congrArg (mapDomainRingHom (ZMod p) e.toAddMonoidHom) zero
  · have pos (i : Fin s) : 0 < q i := Nat.pos_of_ne_zero fun zero => by
      have : Finite (ZMod (q i)) := .of_surjective (fun x => e x i) fun a => ⟨e.symm (Pi.single i a), by simp⟩
      rw [zero] at this
      exact not_finite (ZMod 0)
    refine fun le => pow_eq_zero_of_le (Nat.succ_le_succ le) (augmentation_pow_of_generators hK
      (g := e.symm.toAddMonoidHom ∘ generator q) ?_ fun i => ?_)
    · rw [Set.range_comp, ← AddMonoidHom.map_closure, closure_generator]
      exact AddSubgroup.map_top_of_surjective _ e.symm.surjective
    · rw [Function.comp_apply, ← map_nsmul, nsmul_generator q (pos i), _root_.map_zero]

theorem davenport_eq (hK : IsPGroup p (Multiplicative K)) {s : ℕ} {q : Fin s → ℕ} (e : K ≃+ ((i : Fin s) → ZMod (q i))) :
    davenport K = ∑ i, (q i - 1) := by
  refine IsLeast.csInf_eq ⟨⟨s, q, ⟨e⟩, rfl⟩, ?_⟩
  rintro _ ⟨s', q', ⟨e'⟩, rfl⟩
  rw [← augmentation_pow_of_decomposition hK e, augmentation_pow_of_decomposition hK e']

theorem davenport_well_defined : DavenportWellDefined := fun p _ _ _ hp hK =>
  have : Fact p.Prime := ⟨hp⟩
  ⟨exists_cyclic_decomposition _, fun _ _ e => davenport_eq hK e⟩

/-- d(K) is the greatest length of a nonzero product. -/
theorem augmentation_pow_eq_zero_iff (hK : IsPGroup p (Multiplicative K)) {d : ℕ} :
    augmentation p K ^ (d + 1) = 0 ↔ davenport K ≤ d := by
  obtain ⟨s, q, ⟨e⟩⟩ := exists_cyclic_decomposition K
  rw [davenport_eq hK e, augmentation_pow_of_decomposition hK e]

theorem davenport_le [Fintype ι] (hK : IsPGroup p (Multiplicative K)) {g : ι → K} {r : ι → ℕ}
    (generates : AddSubgroup.closure (Set.range g) = ⊤) (order : ∀ i, (r i + 1) • g i = 0) : davenport K ≤ ∑ i, r i :=
  (augmentation_pow_eq_zero_iff hK).1 (augmentation_pow_of_generators hK generates order)

/-! ## The two facts -/

/-- **Lemma 5.3 (Olson).** In F_p[K], every product of more than d(K) factors is zero. -/
theorem olson (hK : IsPGroup p (Multiplicative K)) (B : Multiset K) (long : davenport K < B.card) :
    (B.map (factor p)).prod = 0 := by
  obtain ⟨k, v, rfl⟩ := exists_family B
  rw [Multiset.map_map]
  rw [Multiset.card_map] at long
  exact eq_zero_of_mem_pow ((augmentation_pow_eq_zero_iff hK).2 le_rfl) long
    (prod_mem_pow fun e _ => factor_mem_augmentation (v e))

/-- A nonzero product of the full length d(K) has every element as a period, and so covers the whole group. -/
theorem covers_all (hK : IsPGroup p (Multiplicative K)) {v : E → K} {T : Finset E}
    (nonzero : ∏ e ∈ T, factor p (v e) ≠ 0) (full : davenport K ≤ #T) (g : K) : g ∈ subsetSums v T := by
  obtain ⟨c, covered⟩ := Finsupp.ne_iff.1 (mt coeff_eq_zero.1 nonzero)
  have period : g - c ∈ periods (∏ e ∈ T, factor p (v e)) :=
    mem_periods (by simpa using olson hK ((g - c) ::ₘ T.val.map v) (by simpa [Nat.lt_succ_iff] using full))
  exact add_sub_cancel c g ▸ mem_subsetSums_of_covered ((period c).trans_ne covered)

/-- **Lemma 5.4.** A nonzero element that is supported on the kernel of `φ`, times an element with a nonzero image under `φ`,
is nonzero. -/
theorem mul_ne_zero_of_supported (hK : IsPGroup p (Multiplicative K)) (φ : K →+ Δ) {f f' : GroupRing p K} (nonzero : f ≠ 0)
    (supported : ∀ x, φ x ≠ 0 → f.coeff x = 0) (image : mapDomainRingHom (ZMod p) φ f' ≠ 0) : f * f' ≠ 0 := by
  classical
  -- Multiply `f` by factors from the kernel for as long as it stays nonzero.
  obtain ⟨m, ⟨multiple, nonzero, supported⟩, stuck⟩ :=
    exists_stuck (fun m => f ∣ m ∧ m ≠ 0 ∧ ∀ x, φ x ≠ 0 → m.coeff x = 0) (fun k : φ.ker => factor_mem_augmentation k.1)
      ⟨dvd_rfl, nonzero, supported⟩ fun m long h => h.2.1 <| by
        rw [eq_zero_of_mem_pow ((augmentation_pow_eq_zero_iff hK).2 le_rfl) (Nat.lt_succ_self _) long, zero_mul]
  have periodic (k : K) (hk : φ k = 0) : k ∈ periods m := mem_periods <| by_contra fun ne =>
    stuck ⟨k, hk⟩ ⟨multiple.mul_left _, ne, fun x hx => by
      rw [coeff_factor_mul, supported x hx, supported _ (by simpa [hk] using hx), sub_zero]⟩
  -- The result `m` is constant on the kernel.
  have constant (x : K) : m.coeff x = if φ x = 0 then m.coeff 0 else 0 := by
    split_ifs with hx
    · simpa using periodic x hx 0
    · exact supported x hx
  generalize m.coeff 0 = c at constant
  have hc : c ≠ 0 := fun h => nonzero (by ext x; simp [constant, h])
  -- So multiplication by `m` sums the coefficients of `f'` over each coset.
  have sums (g : K) : (m * f').coeff g = c * f'.coeff.mapDomain φ (φ g) := by
    rw [coeff_mul_apply_right, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun h _ => ?_
    simp [constant, add_neg_eq_zero, Finsupp.single_apply, eq_comm (a := φ h)]
  obtain ⟨d, hd⟩ : ∃ d, f'.coeff.mapDomain φ d ≠ 0 := Finsupp.ne_iff.1 (mt coeff_eq_zero.1 image)
  obtain ⟨g, rfl⟩ : d ∈ Set.range φ := by_contra fun h => hd (Finsupp.mapDomain_of_notMem_range _ _ h)
  refine ne_zero_of_dvd_ne_zero (fun zero => mul_ne_zero hc hd ?_) (mul_dvd_mul_right multiple f')
  rw [← sums, zero]
  rfl

end AdditiveBases
