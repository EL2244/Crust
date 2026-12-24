import DenseCNF.Statements
import DenseCNF.Criterion
import DenseCNF.Criterion.Closures
import DenseCNF.WellSpread
import Shared.ProofSystems.Expansion.Basic
/-!
# Expanding formulas (Section 9.1)

Whenever the answers leave some clauses short of rank, the adversary answers all their forms and satisfies them. The
clauses that remain have rank to spare, so they can be satisfied in turn, by a well-spread solution. The criterion does
the rest.
-/
noncomputable section
namespace DenseCNF
open Finset ProofSystems
variable {V : Type} [DecidableEq V] [Finite V] {θ γ μ : ℝ} {m : ℕ}

/-- **The adversary for an expanding formula.** A linear assignment is good if it satisfies every clause that it
decides. The entropy `μ` is that of the well-spread extensions. -/
theorem exists_adversary_of_spread {𝓛 : Sublattice (Space (Form V))} {C : Fin m → LinearClause V} (hθ : 2 ≤ θ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hμ : 0 ≤ μ) (bot : ⊥ ∈ 𝓛) (clauses : ∀ i, span (C i) ∈ 𝓛)
    (expands : ∀ T : Finset (Fin m), #T ≤ θ → (1 + γ) * #T ≤ dim (T.sup fun i => span (C i)))
    (extend : ∀ (R : Finset (Fin m)), ∀ U ∈ 𝓛, ∀ x,
      (∀ R' ⊆ R, (1 + γ / 2) * #R' ≤ dimOver (R'.sup fun i => span (C i)) U) →
      ∃ ν : Law (Point (Form V)), (∀ y ∈ ν.support, Agree U x y ∧ ∀ i ∈ R, TrueAt y (C i)) ∧
        ∀ Q ∈ 𝓛, ∀ guess, ν.pr (Agree Q guess) ≤ Real.exp (-(μ * dimOver Q U))) :
    Nonempty (Adversary 𝓛 (List.ofFn C) (γ * θ / 4) (4 / γ) μ) := by
  set spans := fun i => span (C i)
  -- By expansion, a space `X` can leave only `2 (dim X) / γ` clauses short of rank.
  have few {X : Space (Form V)} {T : Finset (Fin m)} (small : #T ≤ θ)
      (short : 0 ≤ deficit spans (fun _ => 1 + γ / 2) X T) : γ * #T ≤ 2 * dim X := by
    rw [deficit, cast_dimOver, sum_const, nsmul_eq_mul] at short
    linarith [expands T small, Nat.cast_le (α := ℝ) |>.2 (dim_mono (le_sup_right : _ ≤ X ⊔ T.sup spans))]
  choose! T forced using fun (X : Space (Form V)) (hX : dim X ≤ γ * θ / 4) =>
    exists_forced (V := spans) (ω := fun _ => 1 + γ / 2) (X := X) (θ := θ) (by linarith)
      fun T best => le_of_mul_le_mul_left (by linarith [few best.1 best.deficit_nonneg]) hγ
  have decided {X : Space (Form V)} (hX : dim X ≤ γ * θ / 4) {i : Fin m} (h : spans i ≤ X ⊔ (T X).sup spans) :
      i ∈ T X := by
    by_contra hi
    have := (forced X hX).spare (disjoint_singleton_left.2 hi) (singleton_nonempty i) (by simp; linarith)
    rw [sum_singleton, sup_singleton, dimOver_of_le h, Nat.cast_zero] at this
    linarith
  have closed {X : Space (Form V)} (hX : X ∈ 𝓛) : X ⊔ (T X).sup spans ∈ 𝓛 :=
    𝓛.sup_mem hX (sup_induction bot (fun _ h _ h' => 𝓛.sup_mem h h') fun i _ => clauses i)
  refine ⟨{
    cl X := X ⊔ (T X).sup spans
    cl_mem _ hX := closed hX.mem
    Good W x := ∀ i, spans i ≤ W → TrueAt x (C i)
    le_cl _ _ := le_sup_left
    cl_le_cl X Y hX hY h :=
      _root_.sup_le h (le_sup_of_le_right (sup_mono ((forced X hX.dim_le).subset (forced Y hY.dim_le) h)))
    restriction _ _ _ _ _ le good i h := good i (h.trans le)
    consistency _ _ _ good := by simpa using good
    dim_cl_le X hX := ?small
    empty x i h := ?empty
    extension X Y x hX hY le good := ?extension }⟩
  case small =>
    replace hX := hX.dim_le
    have count := few (by linarith [(forced X hX).small]) (forced X hX).deficit_nonneg
    have size := (forced X hX).dim_le
    rw [sum_const, nsmul_eq_mul] at size
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    linarith [mul_le_mul_of_nonneg_right size hγ.le, mul_le_mul_of_nonneg_right count hγ.le,
      mul_le_mul_of_nonneg_right hγ1 (dim X).cast_nonneg]
  case empty =>
    have := expands {i} (by simp; linarith)
    rw [sup_singleton, le_bot_iff.1 h, dim_bot, card_singleton] at this
    push_cast at this
    linarith
  case extension =>
    obtain ⟨ν, solves, spread⟩ := extend (T Y \ T X) _ (closed hX.mem) x fun R sub => by
      obtain rfl | nonempty := R.eq_empty_or_nonempty
      · simp
      have := (forced X hX.dim_le).spare (subset_sdiff.1 sub).2 nonempty
        ((Nat.cast_le.2 (card_le_card (subset_sdiff.1 sub).1)).trans (forced Y hY.dim_le).small)
      rw [sum_const, nsmul_eq_mul, mul_comm] at this
      exact this.le
    refine ⟨ν, fun y hy => ⟨(solves y hy).1, fun i h => ?_⟩, fun Q hQ _ guess => (spread Q hQ guess).trans ?_⟩
    · by_cases old : i ∈ T X
      · have held : spans i ≤ X ⊔ (T X).sup spans := le_sup_of_le_right (le_sup old)
        exact by_contra fun hy' => (not_trueAt_iff_agree hy').2 ((solves y hy).1.symm.mono held) (good i held)
      · exact (solves y hy).2 i (mem_sdiff.2 ⟨decided hY.dim_le h, old⟩)
    · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num))
      rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
      have entropy : 0 ≤ μ * dimOver Q (X ⊔ (T X).sup spans) := mul_nonneg hμ (Nat.cast_nonneg _)
      linarith [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos two_pos) entropy]

/-- Over parities, Lemma 9.3 gives `μ = γ / 24`. -/
theorem exists_adversary_of_expansion {C : Fin m → LinearClause V} (hθ : 2 ≤ θ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (expands : ∀ T : Finset (Fin m), #T ≤ θ → (1 + γ) * #T ≤ dim (T.sup fun i => span (C i))) :
    Nonempty (Adversary ⊤ (List.ofFn C) (γ * θ / 4) (4 / γ) (γ / 24)) :=
  exists_adversary_of_spread hθ hγ hγ1 (by positivity) trivial (fun _ => trivial) expands fun R U _ x spare =>
    (exists_spread_extension C R U x (half_pos hγ) (by linarith) spare).imp fun _ h =>
      ⟨h.1, fun Q _ guess => (h.2 Q guess).trans_eq (by congr 3; ring)⟩

/-- For plain resolution, Lemma 9.2 gives `μ = γ / 6`. -/
theorem exists_resolution_adversary {C : Fin m → Clause V} (hθ : 2 ≤ θ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (expands : ∀ T : Finset (Fin m), #T ≤ θ → (1 + γ) * #T ≤ #(T.biUnion fun i => (C i).vars)) :
    Nonempty (Adversary (variableSpaces V) (List.ofFn fun i => (C i).toLinear) (γ * θ / 4) (4 / γ) (γ / 6)) := by
  refine exists_adversary_of_spread hθ hγ hγ1 (by positivity) ⟨∅, formsOn_empty⟩ (fun i => ⟨_, (span_toLinear _).symm⟩)
    (fun T small => (expands T small).trans (Nat.cast_le.2 ?_)) ?_
  · rw [← dim_formsOn]
    refine dim_mono (Submodule.span_le.2 (Set.forall_mem_image.2 fun v hv => ?_))
    obtain ⟨i, hi, hv⟩ := mem_biUnion.1 hv
    simpa using le_sup (f := fun i => span (C i).toLinear) hi (span_toLinear (C i) ▸ single_mem_formsOn hv)
  rintro R _ ⟨S, rfl⟩ x spare
  refine (exists_spread_extension_of_clauses C R S x (half_pos hγ) (by linarith) spare).imp fun _ h => ⟨h.1, ?_⟩
  rintro _ ⟨T, rfl⟩ guess
  exact (h.2 T guess).trans_eq (by congr 3; ring)

/-- **Theorem 9.4,** with the constant `1/10`. -/
theorem needsSize_of_rank {Φ : List (LinearClause V)} (hθ : 2 ≤ θ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (expands : ∀ R : List (LinearClause V), R.Sublist Φ → R.length ≤ θ → (1 + γ) * R.length ≤ rank R) :
    NeedsSize Φ (2 ^ (1 / 10 * (θ * γ ^ 3) ^ (1 / 10 : ℝ))) := by
  obtain ⟨m, C, rfl⟩ : ∃ (m : ℕ) (C : Fin m → LinearClause V), List.ofFn C = Φ := ⟨_, Φ.get, List.ofFn_get Φ⟩
  obtain ⟨adversary⟩ := exists_adversary_of_expansion (C := C) hθ hγ hγ1 fun T => by
    let R := ((List.finRange m).filter (· ∈ T)).map C
    have length : R.length = #T := by
      rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      exact congrArg _ (by ext; simp)
    have spans : span R.flatten = T.sup fun i => span (C i) := eq_of_forall_ge_iff fun _ => by
      simp only [span_le_iff, List.forall_mem_flatten, R, List.forall_mem_map, Finset.sup_le_iff]
      simp
    rw [← length, ← spans]
    exact expands R (List.ofFn_eq_map ▸ List.filter_sublist.map C)
  refine (adversary.needsSize (by positivity) ((one_le_div hγ).2 (by linarith)) (by positivity) (by linarith)).mono ?_
  have root := Real.rpow_le_rpow (z := 1 / 10) (by positivity)
    (show (1 / 2) ^ 10 * (θ * γ ^ 3) ≤ γ * θ / 4 * (γ / 24) / (4 / γ) by field_simp; norm_num) (by norm_num)
  rw [Real.mul_rpow (x := (1 / 2) ^ 10) (by positivity) (by positivity), ← Real.rpow_natCast (1 / 2),
    ← Real.rpow_mul (by positivity)] at root
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  norm_num at root ⊢
  linarith

theorem expanding_rank : ExpandingRank := ⟨1 / 10, by norm_num, fun _ _ _ _ => needsSize_of_rank⟩

/-- Distinct variables are independent forms. -/
theorem card_vars_le_rank (R : CNF V) : #R.vars ≤ rank R.toLinear := by
  have := Fintype.ofFinite V
  rw [← Fintype.card_coe, ← finrank_span_eq_card ((Pi.basisFun 𝔽₂ V).linearIndependent.comp _ Subtype.val_injective)]
  refine dim_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun ⟨v, hv⟩ => ?_))
  obtain ⟨C, hC, hv⟩ := CNF.mem_vars.1 hv
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
  simpa using form_mem_span (C := R.toLinear.flatten) (e := ([l.1], l.2))
    (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hC, List.mem_map_of_mem hl⟩)

/-- **Theorem 9.1.** -/
theorem expanding_formulas : ExpandingFormulas := by
  refine ⟨1 / 10, by norm_num, fun n Φ θ γ hθ hγ hγ1 expands => ?_⟩
  have hard := needsSize_of_rank (Φ := Φ.toLinear) hθ hγ hγ1 fun _ linear => by
    obtain ⟨R, sub, rfl⟩ := List.sublist_map_iff.1 linear
    rw [List.length_map]
    exact fun small => (expands R sub small).trans (Nat.cast_le.2 (card_vars_le_rank R))
  exact ⟨hard, hard.resolution⟩

end DenseCNF
