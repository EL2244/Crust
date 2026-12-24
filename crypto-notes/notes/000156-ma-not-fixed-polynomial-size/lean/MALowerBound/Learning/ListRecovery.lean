import MALowerBound.Learning.PairwiseIndependence
import Shared.Algebra.Codes.Sudan
import Shared.Algebra.MvPolynomial.Lines

/-!
# Local list recovery (Lemma 8.1)

Every point `x` has a short list `Λ x`, and for a small fraction of the points the value of a polynomial `g` is on the
list. To evaluate `g` at `p`, pass a random curve through `p` and through a point `y` whose value is known. Along the
curve, `g` hits remarkably many lists. Few polynomials of low degree do so, and the value at `y` picks out the right
one.

The paper finds these polynomials with Sudan's algorithm. Our learner has an NP oracle anyway, and simply asks it which
values they take at `p`. So only Sudan's bound on their number is needed. The fraction `γ` of the paper is `1 / G`.
-/

noncomputable section

namespace MALowerBound

open Finset Polynomial

variable {F : Type} [Field F] {M D G : ℕ}

/-- What determines a curve through a given point: it passes through `y` at the time `t₀`, and `w` is its leading
coefficient. The order is `(t₀, y, w)`. -/
abbrev Curve (F : Type) (M : ℕ) : Type := F × (Fin M → F) × (Fin M → F)

/-- The point at the time `t` of the curve that starts at `p`. -/
def curve (p : Fin M → F) (ω : Curve F M) (t : F) : Fin M → F :=
  fun i => p i + t * ω.1⁻¹ * (ω.2.1 i - p i) + t * (t - ω.1) * ω.2.2 i

/-- The same curves, described without reference to `t₀`. -/
def parabola (p : Fin M → F) (w : (Fin M → F) × (Fin M → F)) (t : F) : Fin M → F := p + (t • w.1 + t ^ 2 • w.2)

theorem curve_eq_parabola (p : Fin M → F) (w) {t₀ : F} (h : t₀ ≠ 0) :
    curve p (t₀, parabola p w t₀, w.2) = parabola p w := by
  funext t i
  simp only [curve, parabola, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Along a curve the degree at most doubles. -/
theorem exists_polynomial_on_parabola {g : (Fin M → F) → F} (hg : HasDegreeLE g D) (p : Fin M → F) (w) :
    ∃ ψ : F[X], ψ.natDegree ≤ 2 * D ∧ ∀ t, g (parabola p w t) = ψ.eval t := by
  obtain ⟨P, degree, eq⟩ := hg
  let c (i : Fin M) : F[X] := C (p i) + (C (w.1 i) * X + C (w.2 i) * X ^ 2)
  have quadratic (i) : (c i).natDegree ≤ 2 := by unfold c; compute_degree
  refine ⟨_, (P.aeval_natDegree_le degree c quadratic).trans_eq (mul_comm ..), fun t => ?_⟩
  rw [eq, MvPolynomial.polynomial_eval_aeval]
  congr
  funext i
  simp [c, parabola, mul_comm t, mul_comm (t ^ 2)]

variable [Fintype F] [DecidableEq F]

/-- The number `Δ` of lists that a polynomial may hit by chance. -/
def chanceHits (F : Type) [Fintype F] (G : ℕ) : ℕ := Fintype.card F / (20 * G) + 1

/-- The polynomial `ψ` has low degree and hits remarkably many of the lists. -/
def FitsLists (D G : ℕ) (Λ : F → Finset F) (ψ : F[X]) : Prop :=
  ψ.natDegree ≤ 2 * D ∧ chanceHits F G < #{t | ψ.eval t ∈ Λ t}

open Classical in
/-- The values at 0 of the polynomials that fit the lists and have the value `a` at `t₀`. -/
def decode (D G : ℕ) (t₀ a : F) (Λ : F → Finset F) : Finset F :=
  {σ | ∃ ψ, FitsLists D G Λ ψ ∧ ψ.eval t₀ = a ∧ ψ.eval 0 = σ}

/-- These polynomials can be written down by their `2 D + 1` coefficients. -/
theorem exists_fits_iff (D G : ℕ) (Λ : F → Finset F) (P : F[X] → Prop) : (∃ ψ, FitsLists D G Λ ψ ∧ P ψ) ↔
    ∃ c, chanceHits F G < #{t | (ofFn (2 * D + 1) c).eval t ∈ Λ t} ∧ P (ofFn (2 * D + 1) c) := by
  refine ⟨fun ⟨ψ, ⟨low, hits⟩, h⟩ => ⟨toFn _ ψ, ?_⟩,
    fun ⟨c, hits, h⟩ => ⟨_, ⟨Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) c), hits⟩, h⟩⟩
  rw [ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le low)]
  exact ⟨hits, h⟩

/-- Sudan's bound (Fact 6.3): few polynomials fit short lists. -/
theorem card_fits_le {Λ : F → Finset F} (hD : 0 < D) (hG : 0 < G)
    (short : ∀ t, 1600 * D * G ^ 2 * #(Λ t) ≤ Fintype.card F) {L : Finset F[X]} (fit : ∀ ψ ∈ L, FitsLists D G Λ ψ) :
    2 * D * #L ≤ chanceHits F G := by
  let Z := univ.biUnion fun t => (Λ t).image (Prod.mk t)
  refine Sudan.mul_card_le (Z := Z) (by omega) ?_ fun ψ h => ⟨(fit ψ h).1, _, (fit ψ h).2, by simp [Z]⟩
  have few : #Z ≤ ∑ t, #(Λ t) := card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have rounded : Fintype.card F ≤ 20 * G * chanceHits F G := (Nat.lt_mul_div_succ _ (by omega)).le
  refine Nat.le_of_mul_le_mul_left (c := (20 * G) ^ 2) ?_ (by positivity)
  calc (20 * G) ^ 2 * (2 * (2 * D) * #Z) = 1600 * D * G ^ 2 * #Z := by ring
    _ ≤ ∑ t, 1600 * D * G ^ 2 * #(Λ t) := (Nat.mul_le_mul_left _ few).trans_eq (mul_sum ..)
    _ ≤ Fintype.card F * Fintype.card F := (sum_le_sum fun t _ => short t).trans (by simp)
    _ ≤ _ := (Nat.mul_le_mul rounded rounded).trans_eq (by ring)

/-- **Uniqueness.** Its value at a random time tells a polynomial that fits from all the others that do. -/
theorem pr_decode_ne_le {Λ : F → Finset F} (hD : 0 < D) (hG : 0 < G)
    (short : ∀ t, 1600 * D * G ^ 2 * #(Λ t) ≤ Fintype.card F) {ψ : F[X]} (fits : FitsLists D G Λ ψ) :
    ((unif F).pr fun t => decode D G t (ψ.eval t) Λ ≠ {ψ.eval 0}) ≤ chanceHits F G / Fintype.card F := by
  classical
  let bad : Finset F := {t | decode D G t (ψ.eval t) Λ ≠ {ψ.eval 0}}
  have confused (t : bad) : ∃ φ, FitsLists D G Λ φ ∧ φ.eval t.1 = ψ.eval t.1 ∧ φ ≠ ψ := by
    by_contra! none
    refine (mem_filter.1 t.2).2 (Finset.ext fun σ => ?_)
    simp only [decode, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun ⟨φ, h, same, eq⟩ => by rw [← eq, none φ h same], fun eq => ⟨ψ, fits, rfl, eq.symm⟩⟩
  choose rival fit same other using confused
  have count : #bad ≤ chanceHits F G :=
    calc #bad ≤ #((univ.image rival).biUnion fun φ => {t | φ.eval t = ψ.eval t}) :=
          card_le_card fun t h => mem_biUnion.2 ⟨_, mem_image_of_mem _ (mem_univ ⟨t, h⟩), by simpa using same ⟨t, h⟩⟩
      _ ≤ #(univ.image rival) * (2 * D) := card_biUnion_le_card_mul _ _ _ <| forall_mem_image.2 fun t _ =>
          card_filter_eval_eq_eval_le (other t) (fit t).1 fits.1 _
      _ ≤ _ := (mul_comm ..).trans_le (card_fits_le hD hG short (forall_mem_image.2 fun t _ => fit t))
  rw [pr_unif]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 count) (Nat.cast_nonneg _)

omit [Field F] [DecidableEq F] in
theorem chanceHits_le (large : 41 * G ≤ Fintype.card F) : 10 * (G * chanceHits F G) ≤ Fintype.card F := by
  have := Nat.mul_div_le (Fintype.card F) (20 * G)
  rw [mul_assoc] at this
  rw [chanceHits, mul_add]
  omega

variable {g : (Fin M → F) → F} {Λ : (Fin M → F) → Finset F}

/-- **Agreement.** Along most curves, `g` hits remarkably many of the lists. -/
theorem pr_hits_le (hG : 0 < G) (large : 41 * G ≤ Fintype.card F) (often : 1 / G ≤ (unif _).pr fun x => g x ∈ Λ x)
    (p : Fin M → F) :
    ((unif _).pr fun w => #{t | g (parabola p w t) ∈ Λ (parabola p w t)} ≤ chanceHits F G) ≤ 1 / 10 := by
  have expected {n : ℕ} (h : n * G < Fintype.card F) : n ≤ (#(univ.erase (0 : F)) * (1 / G) : ℝ) := by
    rw [mul_one_div, le_div_iff₀ (Nat.cast_pos.2 hG), card_erase_of_mem (mem_univ _), card_univ]
    exact_mod_cast Nat.le_sub_one_of_lt h
  have many := expected (n := 40) (by omega)
  have twice := expected (n := 2 * chanceHits F G) (by have := chanceHits_le large; linarith)
  push_cast at many twice
  refine (Law.pr_mono _ fun w few => ?_).trans <| (pr_few_hits_le (s := univ.erase (0 : F)) (a := fun t => t)
    (b := fun t => t ^ 2) (δ := 1 / 2) (fun _ => ne_of_mem_erase) ?_ (fun x => g (p + x) ∈ Λ (p + x))
    (often.trans (pr_unif_comp (law_add_left p) _).ge) (by linarith) (by norm_num)).trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  · exact (Nat.cast_le.2 ((card_le_card (filter_subset_filter _ (erase_subset ..))).trans few)).trans (by linarith)
  · exact fun t ht t' ht' ne eq => ne <|
      mul_left_cancel₀ (mul_ne_zero (ne_of_mem_erase ht) (ne_of_mem_erase ht')) (by linear_combination -eq)

/-- **Lemma 8.1.** If the lists are short and a fraction `1 / G` of them contain the value of `g`, then for every point
`p`, three quarters of the curves through `p` give the value `g p` and no other. -/
theorem list_recovery (hD : 0 < D) (hG : 0 < G) (large : 41 * G ≤ Fintype.card F) (degree : HasDegreeLE g D)
    (short : ∀ x, 1600 * D * G ^ 2 * #(Λ x) ≤ Fintype.card F) (often : 1 / G ≤ (unif _).pr fun x => g x ∈ Λ x)
    (p : Fin M → F) :
    3 / 4 ≤ (unif (Curve F M)).pr fun ω => decode D G ω.1 (g ω.2.1) (fun t => Λ (curve p ω t)) = {g p} := by
  let Wrong (w) (t₀ : F) := t₀ = 0 ∨ decode D G t₀ (g (parabola p w t₀)) (fun t => Λ (parabola p w t)) ≠ {g p}
  -- The curve may be drawn before the time `t₀`.
  have redraw (t₀ : F) : ((unif _).pr fun w => ¬decode D G t₀ (g w.1) (fun t => Λ (curve p (t₀, w) t)) = {g p}) ≤
      (unif _).pr (Wrong · t₀) := by
    rcases eq_or_ne t₀ 0 with zero | ne
    · exact (Law.pr_le_one ..).trans (Law.pr_eq_one _ fun _ => .inl zero).ge
    have uniform := law_bijective (e := fun w => (parabola p w t₀, w.2)) <| Finite.surjective_iff_bijective.1 fun w =>
      ⟨(t₀⁻¹ • (w.1 - p - t₀ ^ 2 • w.2), w.2), by simp [parabola, smul_inv_smul₀ ne]⟩
    rw [← pr_unif_comp uniform]
    exact Law.pr_mono _ fun w h => .inr (by rwa [curve_eq_parabola p w ne] at h)
  -- On a curve with many hits, few times are wrong.
  have rare (w) (many : ¬#{t | g (parabola p w t) ∈ Λ (parabola p w t)} ≤ chanceHits F G) :
      (unif F).pr (Wrong w) ≤ 1 / 41 + 1 / 10 := by
    obtain ⟨ψ, low, eq⟩ := exists_polynomial_on_parabola degree p w
    have start : g p = ψ.eval 0 := by simpa [parabola] using eq 0
    simp only [Wrong, eq, start, not_le] at many ⊢
    refine (Law.pr_or_le ..).trans (add_le_add ((pr_unif_eq 0).trans_le ?_)
      ((pr_decode_ne_le hD hG (fun _ => short _) ⟨low, many⟩).trans ?_))
    · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 41 ≤ Fintype.card F))
    · have := chanceHits_le large
      have := Nat.le_mul_of_pos_left (chanceHits F G) hG
      rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by norm_num)]
      exact_mod_cast (by omega : chanceHits F G * 10 ≤ 1 * Fintype.card F)
  have wrong := calc
    ((unif (Curve F M)).pr fun ω => ¬decode D G ω.1 (g ω.2.1) (fun t => Λ (curve p ω t)) = {g p})
      ≤ (unif F).ex fun t₀ => (unif _).pr (Wrong · t₀) := (pr_unif_prod _).trans_le (Law.ex_mono _ redraw)
    _ = (unif _).ex fun w => (unif F).pr (Wrong w) := Law.ex_comm ..
    _ ≤ _ := Law.ex_le_add_pr _ (by norm_num) (fun _ => Law.pr_le_one ..) rare
  rw [Law.pr_not] at wrong
  linarith [pr_hits_le hG large often p]

end MALowerBound
