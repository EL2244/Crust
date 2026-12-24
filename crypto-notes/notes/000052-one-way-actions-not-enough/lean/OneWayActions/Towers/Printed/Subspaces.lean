import OneWayActions.Towers.Printed.Definition
import Shared.Algebra.Counting.Subspaces

/-!
# Uniform subspaces

The number of subspaces of a given dimension between two others depends only on the three dimensions. The facts about uniform
subspaces and flags that Sections 7 and 8 use follow by counting.
-/

noncomputable section
namespace OneWayActions.Printed
open Module Submodule
open Fintype (card)

/-! ## Uniform laws on an event -/

section Uniform
variable {Ω : Type} [Finite Ω] [Nonempty Ω] {E : Ω → Prop}

theorem pr_unif_cond (possible : ∃ a, E a) (P : Ω → Prop) :
    ((unif Ω).cond E).pr P = Nat.card {a // E a ∧ P a} / Nat.card {a // E a} := by
  rw [Law.pr_cond (pr_unif_pos possible), pr_unif', pr_unif', div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

open Classical in
/-- A law with the same mass at all points of an event, and none elsewhere, is uniform on the event. -/
theorem eq_unif_cond {μ : Law Ω} {c : ℝ} (possible : ∃ a, E a) (mass : ∀ a, μ.mass a = if E a then c else 0) :
    μ = (unif Ω).cond E := by
  have := Fintype.ofFinite Ω
  have pos := pr_unif_pos possible
  have total {ν : Law Ω} {c : ℝ} (mass : ∀ a, ν.mass a = if E a then c else 0) :
      (Finset.univ.filter E).card * c = 1 := by
    rw [← ν.sum_mass, Finset.sum_congr rfl fun a _ => mass a, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have uniform (a : Ω) : ((unif Ω).cond E).mass a = if E a then 1 / card Ω / (unif Ω).pr E else 0 := by
    rw [Law.mass_cond pos, mass_unif]
  have same : c = 1 / card Ω / (unif Ω).pr E :=
    mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (total mass)) ((total mass).trans (total uniform).symm)
  exact Law.ext_mass fun a => by rw [mass, uniform, same]

end Uniform

/-! ## Counting subspaces -/

theorem gaussBinom_pos {q n k : ℕ} (hq : 2 ≤ q) (le : k ≤ n) : 0 < gaussBinom q n k :=
  (Nat.pow_pos (by omega)).trans_le (pow_le_gaussBinom hq le)

theorem pow_mul_gaussBinom_le {q n n' k : ℕ} (pos : 0 < q) (lt : n < n') : q ^ k * gaussBinom q n k ≤ gaussBinom q n' k := by
  have step (n : ℕ) : q ^ k * gaussBinom q n k ≤ gaussBinom q (n + 1) k := by
    cases k with
    | zero => simp
    | succ k => exact Nat.le_add_left _ _
  induction lt with
  | refl => exact step n
  | step _ ih => exact ih.trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos pos)).trans (step _))

theorem gaussBinom_succ_mul {q : ℕ} (hq : 2 ≤ q) (n k : ℕ) :
    (gaussBinom q (n + 1) (k + 1) : ℝ) * (q ^ (k + 1) - 1) = gaussBinom q n k * (q ^ (n + 1) - 1) := by
  have two : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have step (n : ℕ) : ∏ i ∈ Finset.range (k + 1), ((q : ℝ) ^ (n + 1) - q ^ i) =
      (∏ i ∈ Finset.range k, ((q : ℝ) ^ n - q ^ i)) * q ^ k * (q ^ (n + 1) - 1) := by
    rw [Finset.prod_range_succ', pow_zero]
    congr 1
    simp only [pow_succ, ← sub_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have nonzero : ∏ i ∈ Finset.range k, ((q : ℝ) ^ k - q ^ i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i mem =>
    (sub_pos.2 (pow_lt_pow_right₀ (by linarith) (Finset.mem_range.1 mem))).ne'
  have a := gaussBinom_mul_prod (R := ℝ) q n k
  have b := gaussBinom_mul_prod (R := ℝ) q (n + 1) (k + 1)
  rw [step, step] at b
  refine mul_left_cancel₀ (mul_ne_zero nonzero (pow_ne_zero k (by linarith : (q : ℝ) ≠ 0))) ?_
  linear_combination b - (q : ℝ) ^ k * (q ^ (n + 1) - 1) * a

variable {F : Type} [Field F]
variable {X : Type} [AddCommGroup X] [Module F X] [Finite X] {U V W : Submodule F X} {r ρ m g : ℕ}

theorem finrank_map_mkQ (le : U ≤ V) : finrank F (V.map U.mkQ) + finrank F U = finrank F V := by
  have := LinearMap.finrank_range_add_finrank_ker (U.mkQ.domRestrict V)
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ker_mkQ, (comapSubtypeEquivOfLe le).finrank_eq] at this

/-- Subspaces of the quotient by `U` correspond to subspaces that contain `U`. -/
theorem comap_mkQ_between_iff (le : U ≤ W) (lower : finrank F U ≤ r) (V : Submodule F (X ⧸ U)) :
    (U ≤ V.comap U.mkQ ∧ V.comap U.mkQ ≤ W ∧ finrank F (V.comap U.mkQ) = r) ↔
      ⊥ ≤ V ∧ V ≤ W.map U.mkQ ∧ finrank F V = r - finrank F U := by
  have contains : U ≤ V.comap U.mkQ := le_comap_mkQ U V
  have back : (V.comap U.mkQ).map U.mkQ = V := map_comap_eq_of_surjective U.mkQ_surjective V
  have dimension := finrank_map_mkQ contains
  rw [back] at dimension
  refine ⟨fun h => ⟨bot_le, back ▸ map_mono h.2.1, by omega⟩, fun h => ⟨contains, ?_, by omega⟩⟩
  exact (comap_mono h.2.1).trans_eq (by rw [comap_map_mkQ, sup_eq_right.2 le])

variable [Fintype F]

theorem card_below (W : Submodule F X) (r : ℕ) :
    Nat.card {V : Submodule F X // ⊥ ≤ V ∧ V ≤ W ∧ finrank F V = r} = gaussBinom (card F) (finrank F W) r := by
  rw [← card_submodule_finrank_eq]
  refine (Nat.card_congr (Equiv.ofBijective (fun V : {V : Submodule F W // finrank F V = r} =>
    (⟨V.1.map W.subtype, bot_le, map_subtype_le W V.1, (finrank_map_subtype_eq W V.1).trans V.2⟩ :
      {V : Submodule F X // ⊥ ≤ V ∧ V ≤ W ∧ finrank F V = r})) ⟨fun V V' eq => ?_, fun V => ?_⟩)).symm
  · exact Subtype.ext (map_injective_of_injective W.injective_subtype (congrArg Subtype.val eq))
  · exact ⟨⟨V.1.comap W.subtype, (comapSubtypeEquivOfLe V.2.2.1).finrank_eq.trans V.2.2.2⟩,
      Subtype.ext ((map_comap_subtype W V.1).trans (inf_eq_right.2 V.2.2.1))⟩

/-- The number of subspaces of dimension `r` between `U` and `W` depends only on the dimensions. -/
theorem card_between (le : U ≤ W) (lower : finrank F U ≤ r) :
    Nat.card {V : Submodule F X // U ≤ V ∧ V ≤ W ∧ finrank F V = r} =
      gaussBinom (card F) (finrank F W - finrank F U) (r - finrank F U) := by
  have : Finite (X ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
  rw [← finrank_map_mkQ le, Nat.add_sub_cancel, ← card_below]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun V : {V : Submodule F (X ⧸ U) // ⊥ ≤ V ∧ V ≤ W.map U.mkQ ∧ finrank F V = r - finrank F U} =>
      (⟨V.1.comap U.mkQ, (comap_mkQ_between_iff le lower V.1).2 V.2⟩ :
        {V : Submodule F X // U ≤ V ∧ V ≤ W ∧ finrank F V = r})) ⟨fun V V' eq => ?_, fun V => ?_⟩)).symm
  · exact Subtype.ext (comap_injective_of_surjective U.mkQ_surjective (congrArg Subtype.val eq))
  · have back : (V.1.map U.mkQ).comap U.mkQ = V := by rw [comap_map_mkQ, sup_eq_right.2 V.2.1]
    exact ⟨⟨V.1.map U.mkQ, (comap_mkQ_between_iff le lower _).1 (back.symm ▸ V.2)⟩, Subtype.ext back⟩

theorem exists_between (le : U ≤ W) (lower : finrank F U ≤ r) (upper : r ≤ finrank F W) :
    ∃ V : Submodule F X, U ≤ V ∧ V ≤ W ∧ finrank F V = r := by
  have pos := (gaussBinom_pos Fintype.one_lt_card (Nat.sub_le_sub_right upper _)).trans_eq (card_between le lower).symm
  exact (Nat.card_pos_iff.1 pos).1.elim fun V => ⟨V.1, V.2⟩

/-! ## Uniform subspaces -/

theorem mem_support_between (le : U ≤ W) (lower : finrank F U ≤ r) (upper : r ≤ finrank F W) :
    V ∈ (between U W r).support ↔ U ≤ V ∧ V ≤ W ∧ finrank F V = r := by
  rw [between, Law.mem_support_cond (pr_unif_pos (exists_between le lower upper)), and_iff_right (mem_support_unif V)]

theorem pr_between (le : U ≤ W) (lower : finrank F U ≤ r) (upper : r ≤ finrank F W) (P : Submodule F X → Prop) :
    (between U W r).pr P = Nat.card {V // (U ≤ V ∧ V ≤ W ∧ finrank F V = r) ∧ P V} /
      gaussBinom (card F) (finrank F W - finrank F U) (r - finrank F U) := by
  rw [between, pr_unif_cond (exists_between le lower upper), card_between le lower]

open Classical in
theorem mass_between (le : U ≤ W) (lower : finrank F U ≤ r) (upper : r ≤ finrank F W) (V : Submodule F X) :
    (between U W r).mass V = if U ≤ V ∧ V ≤ W ∧ finrank F V = r then
      1 / (gaussBinom (card F) (finrank F W - finrank F U) (r - finrank F U) : ℝ) else 0 := by
  rw [Law.mass, pr_between le lower upper]
  split_ifs with h
  · have : Unique {V' // (U ≤ V' ∧ V' ≤ W ∧ finrank F V' = r) ∧ V' = V} := ⟨⟨⟨V, h, rfl⟩⟩, fun V' => Subtype.ext V'.2.2⟩
    rw [Nat.card_unique, Nat.cast_one]
  · have : IsEmpty {V' // (U ≤ V' ∧ V' ≤ W ∧ finrank F V' = r) ∧ V' = V} := ⟨fun V' => h (V'.2.2 ▸ V'.2.1)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

/-- A uniform subspace of a uniform subspace is uniform. -/
theorem bind_between (lower : finrank F U ≤ ρ) (le : ρ ≤ m) (upper : m ≤ finrank F X) :
    ((between U ⊤ m).bind fun W => between U W ρ) = between U ⊤ ρ := by
  classical
  have top : m ≤ finrank F (⊤ : Submodule F X) := by rwa [finrank_top]
  refine eq_unif_cond (c := (gaussBinom (card F) (finrank F X - ρ) (m - ρ) /
      gaussBinom (card F) (finrank F X - finrank F U) (m - finrank F U)) *
      (1 / gaussBinom (card F) (m - finrank F U) (ρ - finrank F U)))
    (exists_between le_top lower (le.trans top)) fun V => ?_
  have inner (W : Submodule F X) (mem : W ∈ (between U ⊤ m).support) : (between U W ρ).mass V =
      if U ≤ V ∧ V ≤ W ∧ finrank F V = ρ then 1 / (gaussBinom (card F) (m - finrank F U) (ρ - finrank F U) : ℝ) else 0 := by
    obtain ⟨contains, -, dimension⟩ := (mem_support_between le_top (lower.trans le) top).1 mem
    rw [mass_between contains lower (le.trans dimension.ge), dimension]
  rw [Law.mass_bind, Law.ex_congr_support _ inner, Law.ex_ite, mul_zero, add_zero]
  split_ifs with h
  · rw [pr_between le_top (lower.trans le) top, finrank_top,
      Nat.card_congr (Equiv.subtypeEquivRight (q := fun W => V ≤ W ∧ W ≤ ⊤ ∧ finrank F W = m) fun W =>
        ⟨fun w => ⟨w.2.2.1, le_top, w.1.2.2⟩, fun w => ⟨⟨h.1.trans w.1, le_top, w.2.2⟩, h.1, w.1, h.2.2⟩⟩),
      card_between le_top (h.2.2.le.trans le), finrank_top, h.2.2]
  · rw [Law.pr_eq_zero _ fun W w => h ⟨w.1, le_top, w.2.2⟩, zero_mul]

/-- Given that it contains `x`, a uniform subspace is uniform among those that do. -/
theorem between_cond {x : X} (mem : x ∈ W) (ne : x ≠ 0) (pos : 1 ≤ r) (upper : r ≤ finrank F W) :
    (between ⊥ W r).cond (x ∈ ·) = between (Submodule.span F {x}) W r := by
  have same (V : Submodule F X) : ((⊥ ≤ V ∧ V ≤ W ∧ finrank F V = r) ∧ x ∈ V) ↔
      span F {x} ≤ V ∧ V ≤ W ∧ finrank F V = r := by
    rw [span_singleton_le_iff_mem]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨bot_le, h.2⟩, h.1⟩⟩
  obtain ⟨V, possible⟩ := exists_between ((span_singleton_le_iff_mem x W).2 mem) ((finrank_span_singleton ne).trans_le pos) upper
  rw [between, Law.cond_cond (pr_unif_pos ⟨V, (same V).2 possible⟩), funext fun V => propext (same V), between]

/-- The probability that it contains a given nonzero vector. -/
theorem pr_mem_between {x : X} (mem : x ∈ W) (ne : x ≠ 0) (upper : r ≤ finrank F W) :
    (between ⊥ W r).pr (x ∈ ·) = (card F ^ r - 1) / (card F ^ finrank F W - 1) := by
  have line : span F {x} ≤ W := (span_singleton_le_iff_mem x W).2 mem
  have one : finrank F (span F {x}) = 1 := finrank_span_singleton ne
  obtain _ | k := r
  · rw [pow_zero, sub_self, zero_div]
    refine Law.pr_eq_zero_iff.2 fun V support hx => ne ?_
    rwa [finrank_eq_zero.1 ((mem_support_between bot_le (by simp) upper).1 support).2.2] at hx
  obtain ⟨n, dimension⟩ : ∃ n, finrank F W = n + 1 := ⟨finrank F W - 1, by omega⟩
  have two : (2 : ℝ) ≤ card F := by exact_mod_cast Fintype.one_lt_card
  rw [pr_between bot_le (by simp) upper,
    Nat.card_congr (Equiv.subtypeEquivRight (q := fun V => span F {x} ≤ V ∧ V ≤ W ∧ finrank F V = k + 1) fun V => by
      rw [span_singleton_le_iff_mem]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨bot_le, h.2⟩, h.1⟩⟩),
    card_between line (by omega), one, finrank_bot, dimension, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.sub_zero,
    Nat.sub_zero, div_eq_div_iff (Nat.cast_ne_zero.2 (gaussBinom_pos Fintype.one_lt_card (by omega)).ne')
      (sub_pos.2 (one_lt_pow₀ (by linarith) n.succ_ne_zero)).ne', ← gaussBinom_succ_mul Fintype.one_lt_card, mul_comm]

/-- A uniform subspace `B` lies in a given proper subspace with probability at most `1 / |B|`. -/
theorem pr_between_le (proper : ¬W ≤ V) (upper : r ≤ finrank F W) : (between ⊥ W r).pr (· ≤ V) ≤ 1 / card F ^ r := by
  have smaller : finrank F (W ⊓ V : Submodule F X) < finrank F W :=
    finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun eq => proper (inf_eq_left.1 eq))
  rw [pr_between bot_le (by simp) upper,
    Nat.card_congr (Equiv.subtypeEquivRight (q := fun B => ⊥ ≤ B ∧ B ≤ W ⊓ V ∧ finrank F B = r) fun B =>
      ⟨fun h => ⟨bot_le, le_inf h.1.2.1 h.2, h.1.2.2⟩, fun h => ⟨⟨bot_le, h.2.1.trans inf_le_left, h.2.2⟩,
        h.2.1.trans inf_le_right⟩⟩),
    card_below, finrank_bot, Nat.sub_zero, Nat.sub_zero,
    div_le_div_iff₀ (Nat.cast_pos.2 (gaussBinom_pos Fintype.one_lt_card upper))
      (pow_pos (Nat.cast_pos.2 Fintype.card_pos) r), one_mul, mul_comm]
  exact_mod_cast pow_mul_gaussBinom_le Fintype.card_pos smaller

/-- The span of uniform independent vectors is a uniform subspace, since all subspaces have equally many bases. -/
theorem map_span_cond (upper : r ≤ finrank F W) :
    ((unif (Fin r → W)).cond fun s => LinearIndependent F s).map (fun s => (Submodule.span F (Set.range s)).map W.subtype) =
      between ⊥ W r := by
  classical
  have possible : ∃ s : Fin r → W, LinearIndependent F s := exists_linearIndependent_of_le_finrank upper
  refine eq_unif_cond (c := (∏ i : Fin r, (card F ^ r - card F ^ i.val) : ℕ) / Nat.card {s : Fin r → W // LinearIndependent F s})
    (exists_between bot_le (by simp) upper) fun V => ?_
  have dimension {s : Fin r → W} (h : LinearIndependent F s) : finrank F ((span F (Set.range s)).map W.subtype) = r := by
    rw [finrank_map_subtype_eq, finrank_span_eq_card h, Fintype.card_fin]
  rw [Law.mass_map, pr_unif_cond possible]
  split_ifs with h
  · have bases := card_linearIndependent (K := F) (V := V) h.2.2.ge
    rw [h.2.2] at bases
    rw [← bases]
    have basis (t : {t : Fin r → V // LinearIndependent F t}) : LinearIndependent F (inclusion h.2.1 ∘ t.1) ∧
        (span F (Set.range (inclusion h.2.1 ∘ t.1))).map W.subtype = V := by
      have independent := t.2.map' _ (ker_inclusion _ _ h.2.1)
      refine ⟨independent, eq_of_le_of_finrank_eq ?_ ((dimension independent).trans h.2.2.symm)⟩
      rw [map_le_iff_le_comap, span_le, Set.range_subset_iff]
      exact fun i => (t.1 i).2
    have same : Nat.card {t : Fin r → V // LinearIndependent F t} =
        Nat.card {s : Fin r → W // LinearIndependent F s ∧ (span F (Set.range s)).map W.subtype = V} := by
      refine Nat.card_congr (Equiv.ofBijective (fun t => ⟨inclusion h.2.1 ∘ t.1, basis t⟩) ⟨fun t t' eq => ?_, fun s => ?_⟩)
      · exact Subtype.ext (funext fun i => inclusion_injective h.2.1 (congrFun (congrArg Subtype.val eq) i))
      · have inside (i : Fin r) : (s.1 i).1 ∈ V := s.2.2.le (mem_map_of_mem (subset_span ⟨i, rfl⟩))
        exact ⟨⟨fun i => ⟨s.1 i, inside i⟩, .of_comp (inclusion h.2.1) s.2.1⟩, rfl⟩
    rw [same]
  · have : IsEmpty {s : Fin r → W // LinearIndependent F s ∧ (span F (Set.range s)).map W.subtype = V} :=
      ⟨fun s => h (s.2.2 ▸ ⟨bot_le, map_subtype_le _ _, dimension s.2.1⟩)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

/-- A uniform subspace that contains `U` comes from a uniform subspace of the quotient. -/
theorem map_comap_mkQ [Finite (X ⧸ U)] (le : U ≤ W) (lower : finrank F U ≤ r) (upper : r ≤ finrank F W) :
    (between ⊥ (W.map U.mkQ) (r - finrank F U)).map (Submodule.comap U.mkQ) = between U W r := by
  classical
  have dimension := finrank_map_mkQ le
  refine Law.ext_mass fun V => ?_
  by_cases contains : U ≤ V
  · obtain ⟨V', rfl⟩ : ∃ V', comap U.mkQ V' = V := ⟨V.map U.mkQ, by rw [comap_map_mkQ, sup_eq_right.2 contains]⟩
    rw [Law.mass_map_of_injective _ (comap_injective_of_surjective U.mkQ_surjective), mass_between le lower upper,
      mass_between bot_le (by simp) (by omega), finrank_bot, ← dimension, Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_zero]
    simp only [comap_mkQ_between_iff le lower]
  · rw [mass_between le lower upper, ite_eq_right fun h => contains h.1, Law.mass_map]
    exact Law.pr_eq_zero _ fun V' eq => contains (eq ▸ le_comap_mkQ U V')

end OneWayActions.Printed
