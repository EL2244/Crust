import DegreeFalls.SecondExample.Limits
import DegreeFalls.SecondExample.Relations

/-!
# Deforming a list of forms into new variables (Lemma 10.4)

The old forms `f` are regular except in the top degree, where they satisfy a space `Z` of polynomial relations. We add
to the `i`-th form `ζ ^ 2 ^ eᵢ` times a form `Fᵢ` that is linear in the new variables. As `ζ → 0`, each relation leaves
behind its part of least weight, evaluated at `F`, as an extra element of the limit of the ideals. These extra elements
are independent, and there are just enough of them to make the quotient as small as regularity demands.
-/

namespace DegreeFalls.SecondExample
noncomputable section
open Finset Λ Module Filter

variable {k V G ι : Type} [Field k] [AddCommMonoid G] {w : V → G} {δ : ι → G} {T : Set G} {I : Ideal (Λ k V)}
  {f F : ι → Λ k V} {S : Finset ι} {N : Finset V} {ν : G}

/-! ## Polynomials in the forms -/

/-- Substitutes the forms in a polynomial, which is given by one coefficient for each set of forms. -/
def substitute (f : ι → Λ k V) (S : Finset ι) : (S.powerset → Λ k V) →ₗ[k] Λ k V :=
  (Fintype.linearCombination (Λ k V) fun R : S.powerset => ∏ i ∈ R.1, f i).restrictScalars k

theorem substitute_apply (P : S.powerset → Λ k V) : substitute f S P = ∑ R, P R * ∏ i ∈ R.1, f i := rfl

theorem substitute_eq_sum {P : S.powerset → Λ k V} (A : Finset S.powerset) (zero : ∀ R ∉ A, P R = 0) :
    substitute f S P = ∑ R ∈ A, P R * ∏ i ∈ R.1, f i :=
  (sum_subset (subset_univ A) fun R _ hR => by rw [zero R hR, zero_smul]).symm

private theorem sum_finrank_le_finrank_pi {B E : Type} [Fintype B] [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    (U : B → Submodule k E) : ∑ b, finrank k (U b) ≤ finrank k (Submodule.pi Set.univ U) := by
  let φ : (∀ b, U b) →ₗ[k] Submodule.pi Set.univ U :=
    { toFun P := ⟨fun b => P b, fun b _ => (P b).2⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  rw [← finrank_pi_fintype]
  exact LinearMap.finrank_le_finrank_of_injective (f := φ)
    fun _ _ e => funext fun b => Subtype.ext (congrFun (congrArg Subtype.val e) b)

/-! ## The flat limit -/

/-- The limit for `ζ → 0` of the ideals of the forms `fᵢ + ζ ^ nᵢ Fᵢ`, in the degrees `T`. -/
def limitIdeal (w : V → G) (T : Set G) (I : Ideal (Λ k V)) (f F : ι → Λ k V) (n : ι → ℕ) (S : Finset ι) :
    Submodule k (Λ k V) :=
  limit fun ζ : k => piece k w T ⊓ (I ⊔ idealOf (fun i => f i + ζ ^ n i • F i) S).restrictScalars k

/-- The limit contains the ideal of the old forms. -/
theorem mem_limitIdeal [DecidableEq G] (h : Graded w δ I f) (hF : ∀ i, F i ∈ forms k w (δ i)) {n : ι → ℕ}
    (hn : ∀ i, n i ≠ 0) {u : Λ k V} (hu : u ∈ piece k w T) (mem : u ∈ I ⊔ idealOf f S) :
    u ∈ limitIdeal w T I f F n S := by
  obtain ⟨c, deg, hc⟩ := h.ideal.exists_multipliers h.form hu mem
  refine ⟨fun ζ => u + ∑ i ∈ S, ζ ^ n i • (c i * F i),
    (IsCurve.const u).add (.sum (fun i => (isCurve_id.pow _).smul _) S), by simp [hn], fun ζ _ => ⟨?_, ?_⟩⟩
  · exact add_mem hu (sum_mem fun i _ => Submodule.smul_mem _ _ (mul_mem_piece (deg i) (hF i)))
  · exact mem_sup_idealOf.2 ⟨c, by simpa only [mul_add, sum_add_distrib, mul_smul_comm, add_sub_add_right_eq_sub]⟩

/-- Modulo the deformed forms we have `fᵢ = ζ ^ nᵢ Fᵢ`, and this can be substituted in a relation between the `fᵢ`. -/
theorem deformed_relation_mem [CharP k 2] (n : ι → ℕ) (ζ : k) {P : S.powerset → Λ k V}
    (relation : substitute f S P ∈ I) :
    ∑ R : S.powerset, ζ ^ (∑ i ∈ R.1, n i) • (P R * ∏ i ∈ R.1, F i) ∈ I ⊔ idealOf (fun i => f i + ζ ^ n i • F i) S := by
  rw [substitute_apply] at relation
  refine SModEq.zero.1 (.trans (.sum fun R _ => ?_) (SModEq.zero.2 (Ideal.mem_sup_left relation)))
  rw [← mul_smul_comm, ← prod_pow_eq_pow_sum, ← prod_smul]
  refine .mul .rfl (.prod fun i hi => .symm ?_)
  rw [SModEq.sub_mem, CharTwo.sub_eq_add]
  exact Ideal.mem_sup_right (mem_idealOf (f := fun i => f i + ζ ^ n i • F i) (mem_powerset.1 R.2 hi))

/-- The limit contains the initial form of each relation between the old forms, evaluated at the new forms. -/
theorem initial_mem_limitIdeal [CharP k 2] (hF : ∀ i, F i ∈ forms k w (δ i)) (n : ι → ℕ) {P : S.powerset → Λ k V}
    (deg : ∀ R, P R ∈ piece k w (shift T (∑ i ∈ R.1, δ i))) (relation : substitute f S P ∈ I) {m : ℕ}
    (least : ∀ R : S.powerset, ∑ i ∈ R.1, n i < m → P R = 0) :
    substitute F S (termsBelow (k := k) (fun R => ∑ i ∈ R.1, n i) (m + 1) P) ∈ limitIdeal w T I f F n S := by
  rw [substitute_apply]
  refine ⟨fun ζ => ∑ R : S.powerset, ζ ^ (∑ i ∈ R.1, n i - m) • (P R * ∏ i ∈ R.1, F i),
    .sum (fun R => (isCurve_id.pow _).smul _) _, sum_congr rfl fun R _ => ?_, fun ζ ne => ⟨?_, ?_⟩⟩
  · rw [termsBelow_apply]
    split_ifs with h
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ h), pow_zero, one_smul]
    · rw [zero_pow (by omega), zero_smul, zero_mul]
  · exact sum_mem fun R _ => Submodule.smul_mem _ _ (mul_mem_piece (deg R) (prod_mem_forms hF _))
  -- This curve is the relation with `ζ ^ nᵢ Fᵢ` in place of `fᵢ`, divided by `ζ ^ m`.
  have divided : ζ ^ m • ∑ R : S.powerset, ζ ^ (∑ i ∈ R.1, n i - m) • (P R * ∏ i ∈ R.1, F i) =
      ∑ R : S.powerset, ζ ^ (∑ i ∈ R.1, n i) • (P R * ∏ i ∈ R.1, F i) := by
    rw [smul_sum]
    refine sum_congr rfl fun R _ => ?_
    rcases lt_or_ge (∑ i ∈ R.1, n i) m with light | heavy
    · simp only [least R light, zero_mul, smul_zero]
    · rw [smul_smul, ← pow_add, Nat.add_sub_cancel' heavy]
  have mem := deformed_relation_mem (F := F) n ζ relation
  rwa [← divided, ← Submodule.restrictScalars_mem k, Submodule.smul_mem_iff _ (pow_ne_zero m ne)] at mem

/-! ## Counting the relations -/

variable [DecidableEq V]

/-- In the degrees `T`, the space `U` is a complement of the ideal `Q` that is made of old elements. -/
structure IsComplement (w : V → G) (N : Finset V) (Q : Ideal (Λ k V)) (T : Set G) (U : Submodule k (Λ k V)) : Prop where
  large : hilbert w Q T ≤ finrank k U
  le_piece : U ≤ piece k w T
  mem_old : ∀ u ∈ U, u ∈ old k N
  reduced : ∀ u ∈ U, u ∈ Q → u = 0

/-- The space `Z`: the polynomials with coefficients in `U` that vanish at `f` modulo `C`. -/
def relations (C : Ideal (Λ k V)) (f : ι → Λ k V) (U : S.powerset → Submodule k (Λ k V)) :
    Submodule k (S.powerset → Λ k V) :=
  Submodule.pi Set.univ U ⊓ LinearMap.ker ((C.restrictScalars k).mkQ ∘ₗ substitute f S)

variable {U : S.powerset → Submodule k (Λ k V)} {P : S.powerset → Λ k V} {C Q : Ideal (Λ k V)}

omit [DecidableEq V] in
theorem mem_relations : P ∈ relations C f U ↔ (∀ R, P R ∈ U R) ∧ substitute f S P ∈ C := by
  simp only [relations, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, true_imp_iff, LinearMap.ker_comp,
    Submodule.ker_mkQ, Submodule.mem_comap, Submodule.restrictScalars_mem]

theorem exists_isComplement [Fintype V] (w : V → G) (hQ : idealOf var N ≤ Q) (T : Set G) :
    ∃ U, IsComplement w N Q T U := by
  let A := piece k w T ⊓ supported k {s | Disjoint s N}
  obtain ⟨U, le, disjoint, spans⟩ := Submodule.exists_disjoint_sup_eq (inf_le_left : A ⊓ Q.restrictScalars k ≤ A)
  refine ⟨U, le_trans (Submodule.finrank_mono ?_) (U.finrank_map_le (Q.restrictScalars k).mkQ), le.trans inf_le_left,
    fun u hu => (le hu).2, fun u hu mem => Submodule.disjoint_def.1 disjoint u ⟨le hu, mem⟩ hu⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨u₀, hold, deg, near⟩ := exists_old_part N hu
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (spans.ge ⟨deg, hold⟩)
  have : u - b ∈ Q := by convert add_mem (hQ near) (show a ∈ Q from ha.2) using 1; ring
  exact ⟨b, hb, ((Submodule.Quotient.eq _).2 this).symm⟩

/-- There are at least `[Q] [Φ] - [C]` independent relations. -/
theorem many_relations [Fintype V] (hf : ∀ i, f i ∈ forms k w (δ i))
    (hU : ∀ R, IsComplement w N Q (shift T (∑ i ∈ R.1, δ i)) (U R)) :
    timesΦ δ S (hilbert w Q) T ≤ hilbert w C T + finrank k (relations C f U) := by
  rw [timesΦ, ← sum_coe_sort]
  refine ((sum_le_sum fun R _ => (hU R).large).trans (sum_finrank_le_finrank_pi U)).trans ?_
  rw [← Submodule.finrank_map_add_finrank_inf_ker ((C.restrictScalars k).mkQ ∘ₗ substitute f S), Submodule.map_comp]
  refine Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono ?_)) _
  rintro _ ⟨P, hP, rfl⟩
  rw [substitute_apply]
  exact sum_mem fun R _ => mul_mem_piece ((hU R).le_piece (hP R trivial)) (prod_mem_forms hf R.1)

variable [CharP k 2] [DecidableEq G] [PartialOrder G]

/-- The setting of Lemma 10.4. The new variables `N` have the degree `ν`. They do not occur in the ideal or in the forms
`f`, and occur once in each term of the forms `F`. -/
structure Deformable (w : V → G) (δ : ι → G) (I : Ideal (Λ k V)) (N : Finset V) (ν : G) (f F : ι → Λ k V) : Prop where
  graded : Graded w δ I f
  new_form : ∀ i, F i ∈ forms k w (δ i)
  new_degree : ∀ v ∈ N, w v = ν
  ne_zero : ν ≠ 0
  le_degree : ∀ i, ν ≤ δ i
  old_ideal : IsOld N I
  old_form : ∀ i, f i ∈ old k N
  linear : ∀ i, F i ∈ linearIn k N

theorem Deformable.graded_mod (h : Deformable w δ I N ν f F) : Graded w δ (I ⊔ idealOf var N) f :=
  { h.graded with ideal := h.graded.ideal.sup (isHomogeneous_idealOf (var_mem_forms w) N) }

variable [Fintype V] [CanonicallyOrderedAdd G]

/-- If the old forms are regular below the top degree, then the amount by which their quotient is too large is no
greater on `C ⊗ Λ(N)` than on `C`. -/
theorem Deformable.excess_le (h : Deformable w δ I N ν f F) (hT : IsLowerSet T)
    (all : Regular w δ (shift T ν) (I ⊔ idealOf var N) f S) :
    timesΦ δ S (hilbert w (I ⊔ idealOf f S)) T + hilbert w (I ⊔ idealOf var N) T ≤
      hilbert w I T + timesΦ δ S (hilbert w (I ⊔ idealOf var N ⊔ idealOf f S)) T := by
  have new {J : Ideal (Λ k V)} (hJ : J.IsHomogeneous (forms k w)) : Graded w (fun _ => ν) J fun v : N => var v.1 :=
    ⟨hJ, fun v => h.new_degree v v.2 ▸ var_mem_forms w v.1, fun _ => h.ne_zero⟩
  have free := (h.old_ideal.regular_var hT Subtype.val_injective (fun v : N => v.2) (new h.graded.ideal)
    univ).hilbert_eq (new h.graded.ideal) hT Set.Subset.rfl
  have quotient := timesΦ_le_timesΦ (δ := δ) (S := S) hT Set.Subset.rfl
    fun T' _ => hilbert_le_timesΦ (new (h.graded.sup_idealOf S).ideal) univ T'
  rw [idealOf_coe] at free quotient
  rw [sup_right_comm] at quotient
  rw [free]
  refine (Nat.add_le_add_right (quotient.trans_eq (timesΦ_comm _)) _).trans (timesΦ_add_le ?_)
  rintro R - ⟨v, hv⟩
  exact (all.hilbert_eq h.graded_mod (hT.shift ν)
    (shift_anti hT (single_le_sum_of_canonicallyOrdered (f := fun _ => ν) hv))).ge

/-! ## The lemma -/

/-- The conditions of Lemma 10.4, for any weights `nᵢ`. The forms `high` play the part of those with `e ≥ q`, the forms
`low` that of those with `e < q'`, and `W` that of `2 ^ q'`. -/
structure Conditions (w : V → G) (δ : ι → G) (T : Set G) (I : Ideal (Λ k V)) (N : Finset V) (ν : G) (f F : ι → Λ k V)
    (S high low : Finset ι) (n : ι → ℕ) (W : ℕ) : Prop where
  high_subset : high ⊆ S
  weight_ne_zero : ∀ i, n i ≠ 0
  /-- A product that avoids `high`, and has its degree in `T`, is light. -/
  light : ∀ R ⊆ S, (∀ i ∈ R, i ∉ high) → ∑ i ∈ R, δ i ∈ T → ∑ i ∈ R, n i < W
  mem_low : ∀ i, n i < W → i ∈ low
  /-- (a) The forms `high` are regular on `C`. -/
  regular_high : Regular w δ T (I ⊔ idealOf var N) f high
  /-- (b) One degree lower, all forms are regular on `C`. -/
  regular_all : Regular w δ (shift T ν) (I ⊔ idealOf var N) f S
  /-- (c) The new forms `low` have no syzygy modulo the old forms. -/
  no_syzygy : NoOldSyzygy w δ T N (I ⊔ idealOf f S) F low

variable {high low : Finset ι} {n : ι → ℕ} {W : ℕ} (c : Conditions w δ T I N ν f F S high low n W)
  (h : Deformable w δ I N ν f F) (hT : IsLowerSet T)
  (hU : ∀ R, IsComplement w N (I ⊔ idealOf var N ⊔ idealOf f S) (shift T (∑ i ∈ R.1, δ i)) (U R))
include c h hT hU

omit [Fintype V] in
/-- By (a) and (b), a relation without a light term is zero. -/
theorem Conditions.eq_zero_of_heavy (hP : P ∈ relations (I ⊔ idealOf var N) f U)
    (heavy : ∀ R : S.powerset, ∑ i ∈ R.1, n i < W → P R = 0) (R₀ : S.powerset) : P R₀ = 0 := by
  classical
  obtain ⟨mem, relation⟩ := mem_relations.1 hP
  by_contra nonzero
  rw [substitute_eq_sum {R | P R ≠ 0} (by simp)] at relation
  obtain ⟨R, hR, avoids⟩ := exists_low_term (P := P) (A := {R | P R ≠ 0}) h.graded_mod hT c.high_subset h.le_degree
    c.regular_high c.regular_all ⟨R₀, mem_filter.2 ⟨mem_univ _, nonzero⟩⟩ Subtype.val_injective
    (fun R => mem_powerset.1 R.2) (fun R => (hU R).le_piece (mem R))
    (fun R hR zero => (mem_filter.1 hR).2 ((hU R).reduced _ (mem R) zero)) relation
  refine (mem_filter.1 hR).2 ?_
  by_cases fits : ∑ i ∈ R.1, δ i ∈ T
  · exact heavy R (c.light R (mem_powerset.1 R.2) avoids fits)
  · exact eq_zero_of_mem_piece ((hU R).le_piece (mem R)) fun _ hd => fits (hT le_add_self hd)

omit [Fintype V] in
/-- By (c), a light polynomial that vanishes at `F` modulo the old forms is zero. -/
theorem Conditions.eq_zero_of_light (mem : ∀ R, P R ∈ U R) (light : ∀ R : S.powerset, W ≤ ∑ i ∈ R.1, n i → P R = 0)
    (relation : substitute F S P ∈ I ⊔ idealOf f S) (R₀ : S.powerset) : P R₀ = 0 := by
  obtain ⟨A, mem_A⟩ : ∃ A : Finset S.powerset, ∀ R, R ∈ A ↔ ∑ i ∈ R.1, n i < W :=
    ⟨univ.filter fun R => ∑ i ∈ R.1, n i < W, by simp⟩
  have support (R : S.powerset) (hR : R ∉ A) : P R = 0 := light R (not_lt.1 (mt (mem_A R).2 hR))
  have made_of_low (R : S.powerset) (hR : R ∈ A) : R.1 ⊆ low := fun i hi =>
    c.mem_low i ((single_le_sum_of_canonicallyOrdered hi).trans_lt ((mem_A R).1 hR))
  have old_ideal : IsOld N (I ⊔ idealOf f S) := h.old_ideal.sup (isOld_idealOf fun i _ => h.old_form i)
  rw [substitute_eq_sum A support] at relation
  have zero : ∀ R ∈ A, P R ∈ I ⊔ idealOf f S :=
    NoOldSyzygy.no_relation (R := fun R : S.powerset => R.1) c.no_syzygy hT old_ideal h.linear h.new_form
      (fun R => (hU R).mem_old _ (mem R)) (fun _ _ _ _ => Subtype.ext) made_of_low
      (fun R _ => (hU R).le_piece (mem R)) relation
  by_cases hR : R₀ ∈ A
  · refine (hU R₀).reduced _ (mem R₀) ?_
    rw [sup_right_comm]
    exact Ideal.mem_sup_left (zero R₀ hR)
  · exact support R₀ hR

/-- The limit exceeds the ideal of the old forms by the number of relations. -/
theorem Conditions.limitIdeal_large :
    finrank k (relations (I ⊔ idealOf var N) f U) +
      finrank k (piece k w T ⊓ (I ⊔ idealOf f S).restrictScalars k : Submodule k (Λ k V)) ≤
        finrank k (limitIdeal w T I f F n S) := by
  -- The initial forms of the relations are light, and their values at `F` are in the limit.
  obtain ⟨Z₀, mem_Z₀⟩ : ∃ Z₀ : Submodule k (S.powerset → Λ k V), ∀ P, P ∈ Z₀ ↔ (∀ R, P R ∈ U R) ∧
      (∀ R : S.powerset, W ≤ ∑ i ∈ R.1, n i → P R = 0) ∧ substitute F S P ∈ limitIdeal w T I f F n S :=
    ⟨.pi Set.univ U ⊓ (.pi {R | W ≤ ∑ i ∈ R.1, n i} (fun _ => ⊥) ⊓ (limitIdeal w T I f F n S).comap (substitute F S)),
      fun P => by simp [Submodule.mem_pi]⟩
  have initial : finrank k (relations (I ⊔ idealOf var N) f U) ≤ finrank k Z₀ := by
    refine finrank_le_of_initial_mem (fun R => ∑ i ∈ R.1, n i) fun P hP m least => ?_
    obtain ⟨mem, relation⟩ := mem_relations.1 hP
    refine (mem_Z₀ _).2 ⟨fun R => ?_, fun R heavy => ?_, initial_mem_limitIdeal h.new_form n
      (fun R => (hU R).le_piece (mem R)) (h.old_ideal.mem_of_old ?_ relation) least⟩
    · rw [termsBelow_apply]
      split_ifs
      exacts [mem R, zero_mem (U R)]
    · rw [termsBelow_apply, ite_eq_right_iff]
      exact fun _ => c.eq_zero_of_heavy h hT hU hP (fun R' _ => least R' (by omega)) R
    · rw [substitute_apply]
      exact sum_mem fun R _ => mul_mem ((hU R).mem_old _ (mem R)) (prod_mem fun i _ => h.old_form i)
  -- These values are independent modulo the old forms, whose ideal is also in the limit.
  rw [← Submodule.finrank_map_add_finrank_inf_ker ((I ⊔ idealOf f S).restrictScalars k).mkQ (limitIdeal w T I f F n S),
    Submodule.ker_mkQ]
  refine Nat.add_le_add (initial.trans ?_)
    (Submodule.finrank_mono fun u hu => ⟨mem_limitIdeal h.graded h.new_form c.weight_ne_zero hu.1 hu.2, hu.2⟩)
  have independent : Z₀ ⊓ LinearMap.ker (((I ⊔ idealOf f S).restrictScalars k).mkQ ∘ₗ substitute F S) = ⊥ := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.eq_bot_iff]
    simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.restrictScalars_mem, mem_Z₀, funext_iff, Pi.zero_apply]
    rintro P ⟨⟨mem, light, -⟩, relation⟩
    exact c.eq_zero_of_light h hT hU mem light relation
  rw [← Submodule.finrank_map_add_finrank_inf_ker (((I ⊔ idealOf f S).restrictScalars k).mkQ ∘ₗ substitute F S) Z₀,
    independent, finrank_bot, add_zero, Submodule.map_comp]
  exact Submodule.finrank_mono
    (Submodule.map_mono (Submodule.map_le_iff_le_comap.2 fun P hP => ((mem_Z₀ P).1 hP).2.2))

omit hU in
/-- **Lemma 10.4.** For generic `ζ`, the forms `fᵢ + ζ ^ nᵢ Fᵢ` are regular. -/
theorem Conditions.eventually_regular : ∀ᶠ ζ : k in cofinite, Regular w δ T I (fun i => f i + ζ ^ n i • F i) S := by
  choose U hU using fun R : S.powerset => exists_isComplement (Q := I ⊔ idealOf var N ⊔ idealOf f S) (N := N) w
    (le_sup_right.trans le_sup_left) (shift T (∑ i ∈ R.1, δ i))
  have graded (ζ : k) : Graded w δ I fun i => f i + ζ ^ n i • F i :=
    { h.graded with form := fun i => add_mem (h.graded.form i) (Submodule.smul_mem _ _ (h.new_form i)) }
  filter_upwards [(eventually_finrank_limit_le _).mono fun _ => (c.limitIdeal_large h hT hU).trans,
    eventually_hilbert_le graded (fun i => (IsCurve.const _).add ((isCurve_id.pow _).smul _)) S 0] with ζ top lower
  have start : (fun i => f i + (0 : k) ^ n i • F i) = f :=
    funext fun i => by rw [zero_pow (c.weight_ne_zero i), zero_smul, add_zero]
  rw [start] at lower
  -- At `ζ = 0` the quotient is too large by at most the number of relations.
  have excess := h.excess_le hT c.regular_all
  have many := many_relations (C := I ⊔ idealOf var N) h.graded.form hU
  -- For generic `ζ` it has shrunk by that number, and has grown in no degree.
  have shrunk := timesΦ_add_le (δ := δ) (S := S) (T := T) fun _ _ _ => lower _
  have before := hilbert_add_finrank w (I ⊔ idealOf f S) T
  have after := hilbert_add_finrank w (I ⊔ idealOf (fun i => f i + ζ ^ n i • F i) S) T
  exact .of_hilbert (graded ζ) hT (by omega)

end
end DegreeFalls.SecondExample
