import Extraction.ReedSolomon
import Mathlib
import PolyMultipliers.CurveAgreement
/-! The coding step, and the bounds on lines and on spaces. Points are x p, p in a finite set D of positions. -/
open Finset BigOperators Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace FlatLedger.PaymentProof
open TapeTheorems
variable {F : Type} [Field F]

/-- The word u fits the code of degree below k on T. -/
def Fit (x : ℕ → F) (k : ℕ) (T : Finset ℕ) (u : ℕ → F) : Prop :=
  ∃ g : F[X], g.degree < k ∧ ∀ p ∈ T, g.eval (x p) = u p

/-- The coding step, after 2020/654. -/
def LineGap (F : Type) [Field F] : Prop :=
  ∀ (D : Finset ℕ) (x : ℕ → F), Set.InjOn x D → ∀ (k : ℕ) (δ : ℝ), δ ≤ (1 - k / #D) / 2 →
  ∀ (u u' : ℕ → F) (Y : Finset F), #D < #Y →
    (∀ y ∈ Y, ∃ g : F[X], g.degree < k ∧ (#{p ∈ D | g.eval (x p) ≠ u p + y * u' p} : ℝ) ≤ δ * #D) →
    ∃ v v' : F[X], v.degree < k ∧ v'.degree < k ∧
      (#{p ∈ D | v.eval (x p) ≠ u p ∨ v'.eval (x p) ≠ u' p} : ℝ) ≤ δ * #D

/-- The coding step holds over every field, by the agreement lemma imported from PolyMultipliers. -/
theorem line_gap : LineGap F := by
  intro D x inj k δ hδ u u' Y hY close
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, by simp, by simp, by simp⟩
  have D0 : (0 : ℝ) < #D := by exact_mod_cast hne.card_pos
  have ex : ∀ q : D.image x, ∃ p ∈ D, x p = q := fun q => mem_image.1 q.2
  choose pre hp hx using ex
  have back : ∀ p (h : p ∈ D), pre ⟨x p, mem_image_of_mem x h⟩ = p := fun p h => inj (hp _) h (hx _)
  have cd : #(univ : Finset (D.image x)) = #D := by
    rw [card_univ, Fintype.card_coe, card_image_of_injOn inj]
  obtain ⟨y0, hy0⟩ := card_pos.1 ((Nat.zero_le _).trans_lt hY)
  have δ0 : 0 ≤ δ * #D := by
    obtain ⟨g, -, h⟩ := close y0 hy0
    exact (Nat.cast_nonneg _).trans h
  have he : k + 2 * ⌊δ * #D⌋₊ ≤ #(univ : Finset (D.image x)) := by
    rw [cd]
    have h1 := Nat.floor_le δ0
    have h2 : δ * #D ≤ (#D - k) / 2 := by
      have := mul_le_mul_of_nonneg_right hδ D0.le
      refine this.trans (le_of_eq ?_); field_simp
    have : (k : ℝ) + 2 * ⌊δ * #D⌋₊ ≤ #D := by linarith
    exact_mod_cast this
  obtain ⟨bad, hb, good⟩ := PolyMultLevels.curves (B := F) (F := F) (δ := 1) (M := Unit)
    (fun l _ q => ![u, u'] l (pre q)) he
  rw [cd, mul_one] at hb
  obtain ⟨y, hy, nb⟩ := exists_mem_notMem_of_card_lt_card (hb.trans_lt hY)
  obtain ⟨g, dg, hg⟩ := close y hy
  have fit := good y nb {q | g.eval (q : F) = u (pre q) + y * u' (pre q)} (subset_univ _) (by
    rw [← card_add_card_compl {q : D.image x | g.eval (q : F) = u (pre q) + y * u' (pre q)} |>.trans card_univ.symm]
    refine Nat.add_le_add_left (le_trans ?_ (Nat.le_floor hg)) _
    refine card_le_card_of_injOn pre (fun q hq => ?_) fun q _ q' _ e => Subtype.ext (by rw [← hx q, ← hx q', e])
    simp only [coe_compl, coe_filter, mem_univ, true_and, Set.mem_compl_iff, Set.mem_setOf_eq] at hq
    simp only [coe_filter, Set.mem_setOf_eq]
    exact ⟨hp q, by rwa [hx]⟩) ⟨fun _ => g, fun _ => ⟨dg, fun q hq => by
      simpa [Fin.sum_univ_two, PolyMultLevels.ev] using (mem_filter.1 hq).2.symm⟩⟩
  obtain ⟨v, hv⟩ := fit 0
  obtain ⟨v', hv'⟩ := fit 1
  refine ⟨v (), v' (), (hv ()).1, (hv' ()).1, le_trans ?_ hg⟩
  refine Nat.cast_le.2 (card_le_card fun p h => ?_)
  obtain ⟨h1, h2⟩ := mem_filter.1 h
  refine mem_filter.2 ⟨h1, fun e => ?_⟩
  have m : (⟨x p, mem_image_of_mem x h1⟩ : D.image x) ∈
      ({q | g.eval (q : F) = u (pre q) + y * u' (pre q)} : Finset (D.image x)) :=
    mem_filter.2 ⟨mem_univ _, by rwa [back p h1]⟩
  have a := (hv ()).2 _ m
  have b := (hv' ()).2 _ m
  simp only [back p h1, PolyMultLevels.ev, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self, RingHom.id_apply] at a b
  exact h2.elim (fun n => n a.symm) fun n => n b.symm

variable {D : Finset ℕ} {x : ℕ → F} {k A : ℕ}

theorem poly_eq (inj : Set.InjOn x D) {T : Finset ℕ} (hT : T ⊆ D) {n : ℕ} (hn : n ≤ #T) {g g' : F[X]}
    (d : g.degree < n) (d' : g'.degree < n) (h : ∀ p ∈ T, g.eval (x p) = g'.eval (x p)) : g = g' :=
  eq_of_degrees_lt_of_eval_index_eq _ (inj.mono (coe_subset.mpr hT)) (PolyMultLevels.deg_lt_mono d hn) (PolyMultLevels.deg_lt_mono d' hn) h

/-- Two polynomials that fit one word on A points each are equal. -/
theorem unique (inj : Set.InjOn x D) (half : #D + k ≤ 2 * A) {T T' : Finset ℕ} (hT : T ⊆ D) (hT' : T' ⊆ D)
    (c : A ≤ #T) (c' : A ≤ #T') {u : ℕ → F} {g g' : F[X]} (d : g.degree < k) (d' : g'.degree < k)
    (h : ∀ p ∈ T, g.eval (x p) = u p) (h' : ∀ p ∈ T', g'.eval (x p) = u p) : g = g' := by
  have h1 := card_union_add_card_inter T T'
  have h2 := card_le_card (union_subset hT hT')
  exact poly_eq inj (inter_subset_left.trans hT) (n := k) (T := T ∩ T') (by omega) d d' fun p hp =>
    (h p (mem_inter.1 hp).1).trans (h' p (mem_inter.1 hp).2).symm

variable (D x k A) in
def BadLine (u u' : ℕ → F) (y : F) : Prop :=
  ∃ T ⊆ D, A ≤ #T ∧ Fit x k T (fun p => u p + y * u' p) ∧ ¬ (Fit x k T u ∧ Fit x k T u')

/-- Lines: at most |D| bad values. -/
theorem lines [Fintype F] (hP : LineGap F) (inj : Set.InjOn x D) (half : #D + k ≤ 2 * A) (u u' : ℕ → F) :
    #{y | BadLine D x k A u u' y} ≤ #D := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y0, hy0⟩ := card_pos.1 ((Nat.zero_le _).trans_lt hlt)
  obtain ⟨T0, s0, c0, -, n0⟩ := (mem_filter.1 hy0).2
  have hA : A ≤ #D := c0.trans (card_le_card s0)
  have D0 : (0 : ℝ) < #D := by
    rcases D.eq_empty_or_nonempty with rfl | hne
    · obtain rfl := subset_empty.1 s0
      exact absurd ⟨⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩⟩ n0
    · exact_mod_cast hne.card_pos
  have e : (1 - (A : ℝ) / #D) * #D = (#D - A : ℕ) := by rw [Nat.cast_sub hA]; field_simp
  obtain ⟨v, v', dv, dv', hv⟩ := hP D x inj k (1 - A / #D) (by
      have : (#D : ℝ) + k ≤ 2 * A := by exact_mod_cast half
      rw [le_div_iff₀ two_pos, ← sub_nonneg]
      have : (1 - (k:ℝ) / #D) - (1 - A / #D) * 2 = (2 * A - (#D + k)) / #D := by field_simp; ring
      rw [this]; apply div_nonneg <;> linarith) u u' _ hlt fun y hy => by
    obtain ⟨T, s, c, ⟨g, dg, hg⟩, -⟩ := (mem_filter.1 hy).2
    refine ⟨g, dg, ?_⟩
    rw [e, Nat.cast_le]
    refine (card_le_card (t := D \ T) fun p hp => ?_).trans (by rw [card_sdiff_of_subset s]; omega)
    exact mem_sdiff.2 ⟨(mem_filter.1 hp).1, fun h => (mem_filter.1 hp).2 (hg p h)⟩
  rw [e, Nat.cast_le] at hv
  set E := {p ∈ D | v.eval (x p) ≠ u p ∨ v'.eval (x p) ≠ u' p} with hE
  have sub : ({y | BadLine D x k A u u' y} : Finset F) ⊆ D.image fun p => (v.eval (x p) - u p) / (u' p - v'.eval (x p)) := by
    intro y hy
    obtain ⟨T, s, c, ⟨g, dg, hg⟩, n⟩ := (mem_filter.1 hy).2
    have off : ∀ p ∈ T, p ∉ E → v.eval (x p) = u p ∧ v'.eval (x p) = u' p := fun p hp h => by
      simpa [hE, s hp] using h
    have eg : g = v + C y * v' := poly_eq inj (sdiff_subset.trans s) (T := T \ E) (n := k)
      (by have := le_card_sdiff E T; omega) dg
      (PolyMultLevels.deg_add_lt dv (PolyMultLevels.deg_mul_lt (d := 0) (by simp) dv' le_rfl)) fun p hp => by
        obtain ⟨a, b⟩ := off p (mem_sdiff.1 hp).1 (mem_sdiff.1 hp).2
        simp [hg p (mem_sdiff.1 hp).1, a, b]
    obtain ⟨p, hp, hpE⟩ : ∃ p ∈ T, p ∈ E := by
      by_contra hn
      push Not at hn
      exact n ⟨⟨v, dv, fun p hp => (off p hp (hn p hp)).1⟩, v', dv', fun p hp => (off p hp (hn p hp)).2⟩
    have := hg p hp
    simp only [eg, eval_add, eval_mul, eval_C] at this
    have ne : u' p - v'.eval (x p) ≠ 0 := fun z => by
      have z' : v'.eval (x p) = u' p := (sub_eq_zero.1 z).symm
      rw [z'] at this
      exact (mem_filter.1 hpE).2.elim (fun n => n (add_right_cancel this)) fun n => n z'
    exact mem_image.2 ⟨p, s hp, by rw [div_eq_iff ne]; linear_combination this⟩
  exact absurd ((card_le_card sub).trans card_image_le) (not_le.2 hlt)

theorem Fit.add {T : Finset ℕ} {u u' : ℕ → F} (h : Fit x k T u) (h' : Fit x k T u') : Fit x k T fun p => u p + u' p :=
  let ⟨g, d, e⟩ := h; let ⟨g', d', e'⟩ := h'
  ⟨g + g', PolyMultLevels.deg_add_lt d d', fun p hp => by simp [e p hp, e' p hp]⟩
theorem Fit.mul {T : Finset ℕ} {u : ℕ → F} (c : F) (h : Fit x k T u) : Fit x k T fun p => c * u p :=
  let ⟨g, d, e⟩ := h
  ⟨C c * g, PolyMultLevels.deg_mul_lt (d := 0) (by simp) d le_rfl, fun p hp => by simp [e p hp]⟩
theorem Fit.sum {J : Type} {T : Finset ℕ} (s : Finset J) {u : J → ℕ → F} (h : ∀ j, Fit x k T (u j)) :
    Fit x k T fun p => ∑ j ∈ s, u j p := by
  choose g d e using h
  exact ⟨∑ j ∈ s, g j, PolyMultLevels.deg_sum_lt _ fun j _ => d j, fun p hp => by simp [eval_finset_sum, e _ p hp]⟩
theorem Fit.congr {T : Finset ℕ} {u u' : ℕ → F} (h : Fit x k T u) (e : ∀ p, u p = u' p) : Fit x k T u' :=
  funext e ▸ h

variable {J : Type} [Fintype J] [DecidableEq J]
variable (D x k A) in
/-- u_0 + sum alpha_i u_i fits the code on A or more points where some u_i (i >= 0) does not. -/
def Bad (u0 : ℕ → F) (u : J → ℕ → F) (α : J → F) : Prop :=
  ∃ T ⊆ D, A ≤ #T ∧ Fit x k T (fun p => u0 p + ∑ j, α j * u j p) ∧ (¬ Fit x k T u0 ∨ ∃ j, ¬ Fit x k T (u j))

theorem P_uniform {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) :
    (Law.uniform α).P E = #{a | E a} / Fintype.card α := by
  rw [← sum_ind, sum_div]
  exact sum_congr rfl fun a _ => by simp [Law.uniform, div_eq_inv_mul]

theorem proper [Fintype F] {T : Finset ℕ} {u : J → ℕ → F} {i : J} (h : ¬ Fit x k T (u i)) :
    #{d : J → F | Fit x k T fun p => ∑ j, d j * u j p} * Fintype.card F ≤ Fintype.card (J → F) := by
  rw [← card_univ, ← card_univ, ← card_product]
  refine card_le_card_of_injOn (fun z => z.1 + Pi.single i z.2) (by simp) ?_
  rintro ⟨d, s⟩ hz ⟨d', s'⟩ hz' e
  simp only [coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod, Set.mem_setOf_eq, Set.mem_univ,
    and_true] at hz hz' e
  by_cases hs : s = s'
  · subst hs; rw [add_right_cancel e]
  · refine absurd (((hz'.add (hz.mul (-1))).mul (s - s')⁻¹).congr fun p => ?_) h
    have : ∑ j, (d + Pi.single i s : J → F) j * u j p = ∑ j, (d' + Pi.single i s' : J → F) j * u j p := by rw [e]
    simp only [Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ,
      if_true] at this
    rw [inv_mul_eq_iff_eq_mul₀ (sub_ne_zero.2 hs)]
    linear_combination -this

/-- From lines to spaces, for any count E (after 2025/2051). -/
theorem spaces' [Fintype F] {E : ℝ} (hE : ∀ u u', (#{y | BadLine D x k A u u' y} : ℝ) ≤ E) (u0 : ℕ → F) (u : J → ℕ → F) :
    (Law.uniform (J → F)).P (Bad D x k A u0 u) ≤ E / (Fintype.card F - 1) := by
  have ex : ∀ α, Bad D x k A u0 u α → ∃ T ⊆ D, A ≤ #T ∧ Fit x k T (fun p => u0 p + ∑ j, α j * u j p) ∧
      ∃ j, ¬ Fit x k T (u j) := by
    rintro α ⟨T, s, c, f, n⟩
    refine ⟨T, s, c, f, n.elim (fun n => ?_) id⟩
    by_contra hn
    push Not at hn
    exact n ((f.add ((Fit.sum univ fun j => (hn j).mul (α j)).mul (-1))).congr fun p => by ring)
  choose! T hs hc hf hn using ex
  set q : ℝ := (Fintype.card F : ℝ) with hq
  set Q : ℝ := (Fintype.card (J → F) : ℝ) with hQ
  have q1 : 1 < q := by rw [hq]; exact_mod_cast Fintype.one_lt_card
  have Q0 : 0 < Q := by rw [hQ]; exact_mod_cast Fintype.card_pos
  let W : (J → F) → (J → F) → Prop := fun α d => Bad D x k A u0 u α ∧ ¬ Fit x k (T α) fun p => ∑ j, d j * u j p
  have low : ∀ α, ind (Bad D x k A u0 u α) * (Q * (q - 1)) ≤ ∑ d, ∑ _y : F, ind (W α d) := fun α => by
    by_cases h : Bad D x k A u0 u α
    · obtain ⟨j, hj⟩ := hn α h
      have := (Nat.cast_le (α := ℝ)).2 (proper hj)
      simp only [W, h, true_and, ind_not, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_sub_distrib, sum_ind]
      rw [ind_pos trivial]
      push_cast at this
      rw [← hq, ← hQ] at *
      nlinarith
    · rw [ind_neg h, zero_mul]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
  have up : ∑ α, ∑ d, ∑ _y : F, ind (W α d) ≤ Q * (Q * E) := by
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ (Q * E) fun d _ => ?_).trans (by simp [hQ])
    rw [sum_comm]
    have : ∀ y : F, ∑ α, ind (W α d) = ∑ α, ind (W (α + y • d) d) := fun y =>
      (Equiv.sum_comp (Equiv.addRight (y • d)) fun α => ind (W α d)).symm
    rw [sum_congr rfl fun y _ => this y, sum_comm]
    refine (sum_le_card_nsmul _ _ E fun α _ => ?_).trans (by simp [hQ])
    refine (sum_le_sum fun y _ => ind_mono (q := BadLine D x k A (fun p => u0 p + ∑ j, α j * u j p)
      (fun p => ∑ j, d j * u j p) y) fun h => ?_).trans ?_
    · refine ⟨_, hs _ h.1, hc _ h.1, (hf _ h.1).congr fun p => ?_, fun b => h.2 b.2⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc, add_assoc]
    · rw [sum_ind]; exact hE _ _
  have := (sum_le_sum fun α (_ : α ∈ univ) => low α).trans up
  rw [← sum_mul, sum_ind] at this
  rw [P_uniform, div_le_div_iff₀ Q0 (by linarith)]
  nlinarith
/-- Spaces: bad alpha have density at most |D| / (|F| - 1). -/
theorem spaces [Fintype F] (hP : LineGap F) (inj : Set.InjOn x D) (half : #D + k ≤ 2 * A) (u0 : ℕ → F) (u : J → ℕ → F) :
    (Law.uniform (J → F)).P (Bad D x k A u0 u) ≤ #D / (Fintype.card F - 1) :=
  spaces' (fun u u' => by exact_mod_cast lines hP inj half u u') u0 u
end FlatLedger.PaymentProof
