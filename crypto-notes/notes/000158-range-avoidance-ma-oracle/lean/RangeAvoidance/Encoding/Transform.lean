import RangeAvoidance.Layers.Rules
import RangeAvoidance.Proximity.Arithmetic

/-!
# The additive Fourier transform (Lemma 10.8)

A multilinear polynomial is evaluated at `2 ^ h` points at once by substituting for one variable at a time, from the last
to the first. This needs the points to be *triangular*: coordinate `t` of the point number `a` depends only on the bits of
`a` from `t` on. Then every substitution combines the two ends of each edge of the cube in one direction, and so is one
layer. Undoing the substitutions, from the first to the last, interpolates.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Polynomial Function

section
variable {h : ℕ} {σ F : Type} [Field F]

/-- The rule whose layer number `l` combines, by `f`, the two ends of the edge in the direction `order l`. -/
def alongEdges (order : Fin h → Fin h) (f : Fin h → Str h → σ → σ → σ) (l : ℕ) (a : Str h) (v : Around h σ) : σ :=
  if hl : l < h then
    f (order ⟨l, hl⟩) a (v (if a (order ⟨l, hl⟩) = 0 then none else some (order ⟨l, hl⟩)))
      (v (if a (order ⟨l, hl⟩) = 1 then none else some (order ⟨l, hl⟩)))
  else v none

theorem layer_alongEdges_succ (order : Fin h → Fin h) (f : Fin h → Str h → σ → σ → σ) (T : Str h → σ) (l : Fin h)
    (a : Str h) : layer (alongEdges order f) T (l.val + 1) a = f (order l) a
      (layer (alongEdges order f) T l.val (update a (order l) 0))
      (layer (alongEdges order f) T l.val (update a (order l) 1)) := by
  have edge (t : Fin h) (c : F2) : neighbour a (if a t = c then none else some t) = update a t c := by
    funext k
    by_cases hk : k = t
    · subst hk
      by_cases hc : a k = c
      · simp [hc]
      · simpa [neighbour, hc] using F2.add_one_eq_of_ne (Ne.symm hc)
    · simp [neighbour, hk, Ne.symm hk]
  simp only [layer, alongEdges, dite_eq_left l.2, around, Fin.eta, edge]

/-- Coordinate `t` of the point `Φ a` depends only on the bits of `a` from `t` on. -/
def Triangular (Φ : Str h → Fin h → F) : Prop := ∀ t, DependsOn (Φ · t) (Set.Ici t)

/-- Substitute `y` for the variables from `t` on, and take the coefficient of the monomial named by the first `t` bits of `a`. -/
def substituted (M : Str h → F) (t : ℕ) (a : Str h) (y : Fin h → F) : F :=
  ∑ x : Str h, M x * ∏ k : Fin h, if k.val < t then (if x k = a k then 1 else 0) else if x k = 1 then y k else 1

theorem substituted_zero (M : Str h → F) (a : Str h) (y : Fin h → F) : substituted M 0 a y = multilinear M y := by
  simp only [substituted, multilinear, Nat.not_lt_zero, ite_false]

theorem substituted_none (M : Str h → F) (a : Str h) (y : Fin h → F) : substituted M h a y = M a := by
  rw [substituted, Finset.sum_eq_single a (fun x _ ne => ?_) (by simp)]
  · rw [Finset.prod_eq_one fun k _ => by simp, mul_one]
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 ne
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), mul_zero]

/-- One substitution. -/
theorem substituted_step {Φ : Str h → Fin h → F} (hΦ : Triangular Φ) (M : Str h → F) (t : Fin h) (a : Str h) :
    substituted M t.val a (Φ a) = substituted M (t.val + 1) (update a t 0) (Φ (update a t 0)) +
      Φ a t * substituted M (t.val + 1) (update a t 1) (Φ (update a t 1)) := by
  rw [substituted, substituted, substituted, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have others (c : F2) : (∏ k ∈ Finset.univ.erase t,
        if k.val < t.val + 1 then (if x k = update a t c k then 1 else 0) else if x k = 1 then Φ (update a t c) k else 1) =
      ∏ k ∈ Finset.univ.erase t, if k.val < t.val then (if x k = a k then 1 else 0) else if x k = 1 then Φ a k else 1 := by
    refine Finset.prod_congr rfl fun k mem => ?_
    have ne := Finset.ne_of_mem_erase mem
    have := Fin.val_ne_of_ne ne
    by_cases lt : k.val < t.val
    · rw [ite_eq_left lt, ite_eq_left (by omega), update_of_ne ne]
    · have same : Φ (update a t c) k = Φ a k :=
        hΦ k fun j (le : k.val ≤ j.val) => update_of_ne (Fin.ne_of_val_ne (by omega)) _ _
      rw [ite_eq_right lt, ite_eq_right (by omega), same]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t), others, others]
  generalize ∏ k ∈ Finset.univ.erase t, (_ : F) = rest
  rcases F2.eq_zero_or_one (x t) with eq | eq <;> simp [eq]
  ring

/-- The rule that substitutes, from the last variable to the first. -/
def evaluationRule (Φ : Str h → Fin h → F) : ℕ → Str h → Around h F → F :=
  alongEdges (fun l => ⟨h - (l.val + 1), by omega⟩) fun t a u v => u + Φ a t * v

theorem layer_evaluationRule {Φ : Str h → Fin h → F} (hΦ : Triangular Φ) (M : Str h → F) (a : Str h) :
    layer (evaluationRule Φ) M h a = multilinear M (Φ a) := by
  suffices ∀ l ≤ h, ∀ a, layer (evaluationRule Φ) M l a = substituted M (h - l) a (Φ a) by
    rw [this h le_rfl, Nat.sub_self, substituted_zero]
  intro l
  induction l with
  | zero => exact fun _ a => (substituted_none M a _).symm
  | succ l ih =>
    intro lt a
    unfold evaluationRule at *
    rw [layer_alongEdges_succ _ _ _ ⟨l, lt⟩, ih (by omega), ih (by omega), show h - l = h - (l + 1) + 1 by omega]
    exact (substituted_step hΦ M ⟨h - (l + 1), by omega⟩ a).symm

/-- The rule that undoes the substitutions, from the first variable to the last: it finds the line through two points. -/
def interpolationRule (Φ : Str h → Fin h → F) : ℕ → Str h → Around h F → F :=
  alongEdges (fun l => l) fun t a u v =>
    if a t = 1 then (u + v) * (Φ (update a t 0) t + Φ (update a t 1) t)⁻¹
    else u + Φ (update a t 0) t * ((u + v) * (Φ (update a t 0) t + Φ (update a t 1) t)⁻¹)

variable [Algebra F2 F]

theorem layer_interpolationRule {Φ : Str h → Fin h → F} (hΦ : Triangular Φ)
    (distinct : ∀ a t, Φ (update a t 0) t + Φ (update a t 1) t ≠ 0) (T : Str h → F) (a : Str h) :
    multilinear (layer (interpolationRule Φ) T h) (Φ a) = T a := by
  suffices ∀ n t, t + n = h → ∀ a, substituted (layer (interpolationRule Φ) T h) t a (Φ a) = layer (interpolationRule Φ) T t a by
    rw [← substituted_zero _ a, this h 0 (Nat.zero_add h)]; rfl
  intro n
  induction n with
  | zero => rintro t rfl a; exact substituted_none _ a _
  | succ n ih =>
    intro t eq a
    obtain ⟨t, rfl⟩ : ∃ k : Fin h, k.val = t := ⟨⟨t, by omega⟩, rfl⟩
    rw [substituted_step hΦ, ih _ (by omega), ih _ (by omega)]
    unfold interpolationRule
    simp only [layer_alongEdges_succ, update_self, update_idem, zero_ne_one, ite_true, ite_false]
    generalize layer _ T t.val = U
    have inv := mul_inv_cancel₀ (distinct a t)
    generalize (Φ (update a t 0) t + Φ (update a t 1) t)⁻¹ = z at inv
    have self : update a t (a t) = a := update_eq_self t a
    rcases F2.eq_zero_or_one (a t) with bit | bit <;> rw [bit] at self <;> rw [self] at inv ⊢
    · linear_combination CharTwo.add_self_eq_zero (Φ a t * ((U a + U (update a t 1)) * z))
    · linear_combination (U (update a t 0) + U a) * inv + CharTwo.add_self_eq_zero (U (update a t 0))

omit [Algebra F2 F] in
/-- A multilinear polynomial in the first `h` vanishing polynomials has degree less than `2 ^ h`. -/
theorem exists_polynomial_multilinear (b : ℕ → F) (M : Str h → F) :
    ∃ P : F[X], P.natDegree < 2 ^ h ∧ ∀ x, multilinear M (fun t => (vanishing b t.val).eval x) = P.eval x := by
  have total : ∑ t : Fin h, 2 ^ t.val < 2 ^ h :=
    (Finset.sum_range _).symm.trans_lt (Nat.geomSum_lt le_rfl fun _ => Finset.mem_range.1)
  refine ⟨∑ x : Str h, C (M x) * ∏ t : Fin h, if x t = 1 then vanishing b t.val else 1, ?_, fun x => ?_⟩
  · refine lt_of_le_of_lt ?_ total
    refine natDegree_sum_le_of_forall_le _ _ fun x _ => (natDegree_C_mul_le _ _).trans
      ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun t _ => ?_))
    split
    · exact natDegree_vanishing_le b _
    · simp
  · simp only [multilinear, eval_finsetSum, eval_mul, eval_C, eval_prod, apply_ite (Polynomial.eval x), eval_one]

/-- The points at which the multilinear polynomial gives the values on the coset `s`. -/
def cosetPoints (b : ℕ → F) (s : Str 3) (a : Str h) (t : Fin h) : F := (vanishing b t.val).eval (point b (Fin.append a s))

/-- Interpolation finds the coefficients of the extension. -/
theorem multilinear_interpolation {b : ℕ → F} (hb : Independent b (h + 3)) (s : Str 3) (T : Str h → F) (x : F) :
    multilinear (layer (interpolationRule (cosetPoints b s)) T h) (fun t => (vanishing b t.val).eval x) =
      (extension b s T).eval x := by
  have triangular : Triangular (cosetPoints (h := h) b s) := fun t a a' same => eval_vanishing_congr fun k => by
    induction k using Fin.addCases with
    | left k => exact fun le => by simpa using same k le
    | right k => simp
  have distinct (a : Str h) (t : Fin h) : cosetPoints b s (update a t 0) t + cosetPoints b s (update a t 1) t ≠ 0 :=
    fun zero => by simpa using hb.eq_of_vanishing (CharTwo.add_eq_zero.1 zero) (Fin.castAdd 3 t) le_rfl
  obtain ⟨P, deg, eq⟩ := exists_polynomial_multilinear b (layer (interpolationRule (cosetPoints b s)) T h)
  have values : (fun a => P.eval (point b (Fin.append a s))) = T :=
    funext fun a => (eq _).symm.trans (layer_interpolationRule triangular distinct T a)
  rw [eq, ← values, extension_eval hb s deg]

end

variable {α : Type} {e : α → Tree} {h : α → ℕ} {F ι : α → Type} [∀ p, Coded (F p)] [∀ p, Field (F p)] {b : ∀ p, ℕ → F p}

/-- **Evaluation.** The values at triangular families of points are computed in layers from the coefficients. -/
theorem inLayers_multilinear [∀ p, Coded (ι p)] [∀ p, Finite (ι p)] (hF : Arithmetic e b) (hh : PTime e h) (hι : Listed e ι)
    (Φ : ∀ p, ι p → Str (h p) → Fin (h p) → F p)
    (hΦ : PTime (ext e fun p => ι p × Str (h p) × Fin (h p)) fun x => Φ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (triangular : ∀ p i, Triangular (Φ p i)) :
    InLayers e fun p (M : Str (h p) → F p) a i => multilinear M (Φ p i a) := by
  obtain ⟨_, _, -, -, _⟩ := hF
  exact .pi (F := fun p i M a => multilinear M (Φ p i a))
    ((InLayers.iterate (e := ext e ι) (σ := fun x => F x.1) hh.weaken (by ptime) hh.weaken
      (fun x => evaluationRule (Φ x.1 x.2)) (by unfold evaluationRule alongEdges; ptime)).congr
        fun x M a => (layer_evaluationRule (triangular x.1 x.2) M a).symm) hh hι

/-- **Interpolation.** The coefficients of the extension of a table are computed in layers. -/
theorem exists_coefficients [∀ p, Algebra F2 (F p)] (hF : Arithmetic e b) (hh : PTime e h)
    (hb : ∀ p, Independent (b p) (h p + 3)) (s : Str 3) :
    ∃ coeffs : ∀ p, (Str (h p) → F p) → Str (h p) → F p, InLayers e coeffs ∧
      ∀ p T x, multilinear (coeffs p T) (fun t => (vanishing (b p) t.val).eval x) = (extension (b p) s T).eval x := by
  have ⟨_, _, _, _, packed⟩ := hF
  have : PTime (ext e fun p => Str (h p) × Fin (h p)) fun x => cosetPoints (b x.1) s x.2.1 x.2.2 := by
    unfold cosetPoints; ptime
  exact ⟨_, .iterate hh packed hh (fun p => interpolationRule (cosetPoints (b p) s))
    (by unfold interpolationRule alongEdges; polytime), fun p => multilinear_interpolation (hb p) s⟩

end RangeAvoidance
