import Shared.Probability.Sampling
import RandomShortening.Fixed.Hybrid

/-!
# Drawing until dimension `k` is left (the end of Section 11)

The term `q⁻ᵏ⁻¹` of the theorem pays for rows that fall in the span of those before them. Here such a row is drawn again,
and the term disappears.

Down to a dimension a little above `k`, drawing again is hardly ever needed, so the theorem applies. It shows that the pool
so far is *impartial*: all short lists of independent vectors have nearly the same random relations modulo it. Each further
step keeps the pool impartial, because the few rows that the step tries can be counted among the kept vectors. In the end
we may therefore replace the kept vectors by uniform ones, and their minor is exactly a random code.
-/

noncomputable section

namespace RandomShortening

open Module Submodule

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable {ν : Law V} {μ μ' : Law (Submodule F V)} {β ε δ : ℝ} {n b z : ℕ}

/-! ## Fresh rows -/

/-- Add to `U` a random row that is not yet in it. -/
def addFresh (ν : Law V) (U : Submodule F V) : Law (Submodule F V) := (ν.cond (· ∉ U)).map fun x => U ⊔ span F {x}

variable (F) in
/-- The span of `b` rows, each drawn outside the span of those before it. -/
def freshSpan (ν : Law V) : ℕ → Law (Submodule F V)
  | 0 => .pure ⊥
  | b + 1 => (freshSpan ν b).bind (addFresh ν)

open Classical in
/-- Add to `U` the first of the vectors `x` that is not yet in it, if there is one. -/
def addFirst (U : Submodule F V) (x : Fin z → V) : Submodule F V := U ⊔ span F {((List.ofFn x).find? (· ∉ U)).getD 0}

variable (F) in
/-- A random row has a good chance of leaving any proper subspace. -/
def Escapes (ν : Law V) : Prop := ∀ U : Submodule F V, U ≠ ⊤ → ν.pr (· ∈ U) ≤ 11 / 20

/-- A few tries nearly always find a fresh row. -/
theorem Escapes.close_addFirst (h : Escapes F ν) (U : Submodule F V) (z : ℕ) :
    Close ((11 / 20) ^ z) ((ν.iid (Fin z)).map (addFirst U)) (addFresh ν U) := by
  classical
  obtain rfl | proper := eq_or_ne U ⊤
  · exact .of_eq (by unfold addFirst addFresh; simp) (by positivity)
  · refine ((ν.close_iid_find? (· ∉ U) z 0).map fun x => U ⊔ span F {x}).mono ?_
    rw [Law.pr_not, sub_sub_cancel]
    exact pow_le_pow_left₀ (ν.pr_nonneg _) (h U proper) z

/-- The outcome of the tries can be read off the relations that they satisfy modulo `U`. -/
theorem comap_addFirst (L : W →ₗ[F] V) (U : Submodule F V) (e : Fin z → W) :
    (addFirst U (L ∘ e)).comap L = addFirst (U.comap L) e := by
  have add (y : W) : (U ⊔ span F {L y}).comap L = U.comap L ⊔ span F {y} := by
    ext w
    rw [← U.span_eq, sup_comm, ← span_insert, mem_comap, mem_span_insert', U.span_eq, ← (U.comap L).span_eq, sup_comm,
      ← span_insert, mem_span_insert', span_eq]
    simp
  rw [addFirst, ← List.map_ofFn, List.find?_map, ← L.map_zero, Option.getD_map, add]
  rfl

variable [Finite V]

theorem Escapes.finrank_freshSpan (h : Escapes F ν) (hb : b ≤ finrank F V) {U : Submodule F V}
    (hU : U ∈ (freshSpan F ν b).support) : finrank F U = b := by
  induction b generalizing U with
  | zero => exact finrank_eq_zero.2 (by simpa [freshSpan] using hU)
  | succ b ih =>
    obtain ⟨U, before, step⟩ := Law.mem_support_bind.1 hU
    obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 step
    have rank := ih (by omega) before
    have pos : 0 < ν.pr (· ∉ U) := by
      have := h U (by rintro rfl; rw [finrank_top] at rank; omega)
      linarith [ν.pr_not (· ∈ U)]
    rw [finrank_sup_span_singleton ((Law.mem_support_cond pos).1 hx).2, rank]

variable [Finite F]

/-- While there is room, rows are fresh anyway. -/
theorem Flat.close_freshSpan (flat : Flat F β ν) (hβ : 0 ≤ β) (room : b + z ≤ finrank F V) :
    Close (2 * (2⁻¹ ^ z + b * β)) (randomSpan F ν b) (freshSpan F ν b) := by
  induction b generalizing z with
  | zero => exact .of_eq (randomSpan_zero ν) (by positivity)
  | succ b ih =>
    have last : Close (2 * (2⁻¹ ^ (z + 1) + β)) (randomSpan F ν (b + 1)) ((randomSpan F ν b).bind (addFresh ν)) := by
      rw [randomSpan_succ]
      refine Close.bind_support _ fun U hU => ((close_cond ν (· ∉ U)).map _).mono ?_
      have : z + 1 ≤ codim U := by have := finrank_le_of_mem_randomSpan hU; have := finrank_add_codim U; omega
      simp only [not_not]
      linarith [flat U, Bias.inv_card_pow_le F this, show (0 : ℝ) ≤ 2⁻¹ ^ (z + 1) by positivity]
    exact (last.trans ((ih (z := z + 1) (by omega)).bind_left _)).mono (le_of_eq (by push_cast; ring))

/-- A few rows are independent of the kept vectors. -/
theorem Flat.pr_append_dependent_le (flat : Flat F β ν) (hβ : 0 ≤ β) (room : n + 2 * z ≤ finrank F V) {J : Fin n → V}
    (independent : LinearIndependent F J) :
    (ν.iid (Fin z)).pr (fun x => ¬LinearIndependent F (Fin.append J x)) ≤ 2 * (2⁻¹ ^ z + z * β) := by
  have rank : finrank F (rowSpan F J) = n := (finrank_span_eq_card independent).trans (Fintype.card_fin n)
  have rare := flat.pr_dependent_le (ι := Fin z) hβ (rowSpan F J) (room := z)
    (by have := finrank_add_codim (rowSpan F J); rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin, rank] at rare
  refine (Law.pr_mono _ fun x => mt fun full => linearIndependent_iff_card_eq_finrank_span.2 ?_).trans rare
  rw [← finSumFinEquiv.surjective.range_comp, show Fin.append J x ∘ finSumFinEquiv = Sum.elim J x from
    Fin.append_comp_sumElim, Set.Sum.elim_range, Set.finrank, span_union, Fintype.card_fin]
  exact full.symm

/-! ## Impartial pools -/

/-- Up to `ε`, all lists of `n` independent vectors have the same relations modulo a random subspace drawn from `μ`. -/
def Impartial (n : ℕ) (ε : ℝ) (μ : Law (Submodule F V)) : Prop :=
  ∀ ⦃J J' : Fin n → V⦄, LinearIndependent F J → LinearIndependent F J' →
    Close ε (μ.map (relationsMod J)) (μ.map (relationsMod J'))

/-- **A fresh row keeps the pool impartial,** at the price of `z` kept vectors, which stand for the rows tried. -/
theorem Impartial.addFresh (h : Impartial (n + z) ε μ) (hε : 0 ≤ ε) (escapes : Escapes F ν) (flat : Flat F β ν)
    (hβ : 0 ≤ β) (room : n + 2 * z ≤ finrank F V) :
    Impartial n (ε + (6 * (11 / 20) ^ z + 4 * z * β)) (μ.bind (addFresh ν)) := by
  -- The relations of `J` after the step, from those of `J` and the tries before it.
  let after (R : Submodule F (Fin (n + z) → F)) :=
    relationsMod (fun j => Pi.single (Fin.castAdd z j) 1) (addFirst R fun i => Pi.single (Fin.natAdd n i) 1)
  have read (J : Fin n → V) (x : Fin z → V) (U : Submodule F V) :
      after (relationsMod (Fin.append J x) U) = relationsMod J (addFirst U x) := by
    simp only [after, relationsMod, ← comap_addFirst, ← comap_comp]
    exact congrArg₂ (fun L y => (addFirst U y).comap L) (by ext; simp) (by ext; simp)
  have tries (J : Fin n → V) : Close ((11 / 20) ^ z)
      ((ν.iid (Fin z)).bind fun x => (μ.map (relationsMod (Fin.append J x))).map after)
      ((μ.bind (RandomShortening.addFresh ν)).map (relationsMod J)) := by
    simp only [Law.map_map, read]
    exact Law.bind_comm μ (ν.iid (Fin z)) (fun U x => .pure (relationsMod J (addFirst U x))) ▸
      (Close.bind μ fun U => escapes.close_addFirst U z).map (relationsMod J)
  intro J J' hJ hJ'
  have exchange := Close.bind_of_bad (ν.iid (Fin z)) hε
    (bad := fun x => ¬LinearIndependent F (Fin.append J x) ∨ ¬LinearIndependent F (Fin.append J' x))
    fun x good => (h (not_not.1 (not_or.1 good).1) (not_not.1 (not_or.1 good).2)).map after
  refine (((tries J).symm.trans exchange).trans (tries J')).mono ?_
  have rare := (Law.pr_or_le _ _ _).trans
    (add_le_add (flat.pr_append_dependent_le hβ room hJ) (flat.pr_append_dependent_le hβ room hJ'))
  have : (2⁻¹ : ℝ) ^ z ≤ (11 / 20) ^ z := by gcongr; norm_num
  linarith only [rare, this]

theorem Impartial.freshSpan {j : ℕ} (h : Impartial (n + j * z) ε (freshSpan F ν b)) (hε : 0 ≤ ε) (escapes : Escapes F ν)
    (flat : Flat F β ν) (hβ : 0 ≤ β) (room : n + j * z + z ≤ finrank F V) :
    Impartial n (ε + j * (6 * (11 / 20) ^ z + 4 * z * β)) (freshSpan F ν (b + j)) := by
  induction j generalizing n with
  | zero => simpa using h
  | succ j ih =>
    rw [show n + (j + 1) * z = n + z + j * z by ring] at h room
    rw [Nat.cast_succ, add_one_mul, ← add_assoc ε]
    exact (ih h room).addFresh (by positivity) escapes flat hβ (by omega)

/-- An impartial pool that always leaves dimension `k` makes the minor random. -/
theorem Impartial.minor {K k : ℕ} {μ : Law (Submodule F (Fin K → F))} (h : Impartial n ε μ)
    (arrives : ∀ U ∈ μ.support, finrank F U + k = K) (room : n + z ≤ K) {J : Fin n → Fin K → F}
    (independent : LinearIndependent F J) : Close (ε + 2⁻¹ ^ z) (μ.map (minorOfSpan J)) (randomCode F n k) := by
  have := Fintype.ofFinite F
  have uniform : (unif (Fin n → Fin K → F)).bind (fun J' => μ.map (minorOfSpan J')) = randomCode F n k :=
    (Law.bind_comm ..).trans <|
      (μ.bind_congr_support fun U hU => minor_of_uniform_kept (arrives U hU)).trans (μ.bind_const _)
  rw [← uniform, ← (unif (Fin n → Fin K → F)).bind_const (μ.map (minorOfSpan J))]
  refine (Close.bind_of_bad _ (bad := (¬LinearIndependent F ·)) (h independent independent).nonneg
    fun J' good => (h independent (not_not.1 good)).map perp).mono (add_le_add le_rfl ?_)
  exact pr_not_linearIndependent_le.trans (card_pow_div_le (by simpa using room))

/-! ## The theorem without its last term -/

variable {p : Params F} {k₀ : ℕ} {ν : Law (Fin k₀ → F)}

theorem Suitable.escapes (h : Suitable p β ν) : Escapes F ν :=
  fun _ => ((h.smallBias.mono h.β_le).flat p.β_pos.le).pr_le_of_ne_top

/-- **The minor after fresh rows is random.** The last `z` steps have `z` tries each. -/
theorem Suitable.minor_fresh (h : Suitable p β ν) {n n' k z : ℕ} (hN : 12 * n ≤ p.N) (hz : z * z ≤ n) (hk : k ≤ n)
    (hn' : n' ≤ n) {J : Fin n' → Fin k₀ → F} (independent : LinearIndependent F J) :
    Close ((72 * n + 12) / p.N + (6 * z + 13) * (11 / 20) ^ z) ((freshSpan F ν (k₀ - k)).map (minorOfSpan J))
      (randomCode F n' k) := by
  have := Fintype.ofFinite F
  have large : p.N ≤ k₀ := p.N_le_two_pow.trans h.large
  have dim : finrank F (Fin k₀ → F) = k₀ := finrank_fin_fun F
  have z_le := z.le_mul_self
  obtain ⟨b, hb⟩ : ∃ b, b = k₀ - (k + z) := ⟨_, rfl⟩
  let ε : ℝ := (36 * n + 4) / p.N + 6 * 2⁻¹ ^ z
  -- At dimension `k + z`, the theorem gives the relations of every short list.
  have early {J : Fin (n' + z * z) → Fin k₀ → F} (hJ : LinearIndependent F J) :
      Close ε ((freshSpan F ν b).map (relationsMod J)) ((randomCode F _ (k + z)).map perp) := by
    have random := (h.minor (n := 2 * n) (k := k + z) (by omega) (by omega) (by omega) hJ).map perp
    simp only [Law.map_map, minorOfSpan, perp_perp, ← hb] at random
    refine (((h.flat.close_freshSpan h.β_nonneg (z := z) (by omega)).map _).symm.trans random).mono ?_
    have h₁ := h.mul_bias_le (b := b) (by omega)
    have h₂ : (2⁻¹ : ℝ) ^ (2 * n) ≤ 2⁻¹ ^ z := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h₃ := Bias.inv_card_pow_le F (by omega : z + 1 ≤ k + z + 1)
    rw [inv_pow, pow_succ _ z] at h₃
    simp only [ε, div_eq_mul_inv, Nat.cast_mul, Nat.cast_ofNat] at h₁ ⊢
    linarith only [h₁, h₂, h₃]
  have impartial : Impartial (n' + z * z) (ε + ε) (freshSpan F ν b) := fun J J' hJ hJ' => (early hJ).trans (early hJ').symm
  have late := (impartial.freshSpan (by positivity) h.escapes h.flat h.β_nonneg (by omega)).minor (k := k) (z := z)
    (fun U hU => by have := h.escapes.finrank_freshSpan (by omega) hU; omega) (by omega) independent
  rw [show k₀ - k = b + z by omega]
  refine late.mono ?_
  have h₁ := h.mul_bias_le (b := z * z) (by omega)
  have h₂ : (2⁻¹ : ℝ) ^ z ≤ (11 / 20) ^ z := by gcongr; norm_num
  simp only [ε, div_eq_mul_inv _ (p.N : ℝ), Nat.cast_mul] at h₁ ⊢
  linarith only [h₁, h₂]

end RandomShortening
