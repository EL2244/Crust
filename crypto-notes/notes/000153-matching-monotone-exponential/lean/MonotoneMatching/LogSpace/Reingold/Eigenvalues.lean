import Shared.Algebra.Graphs.Families
import Shared.Algebra.Graphs.Walks

/-!
# Three bounds on eigenvalues

A regular graph is given by a family `π` of permutations, and `IsExpandingFamily π ε` says that its nontrivial singular values
are at most `ε` times the degree. A connected graph has an inverse polynomial gap. Products multiply the bounds. The
derandomized square of Rozenman and Vadhan, whose second step is a neighbor of its first in an expander, is nearly as good as
the square.
-/

namespace MonotoneMatching.Reingold

open Finset Equiv Fintype

variable {ι κ V : Type} [Fintype ι] [Fintype κ] [Fintype V] {π : ι → Perm V} {ε μ : ℝ}

/-! ## A connected graph -/

/-- A function with mean zero that changes by at most `δ` along each edge of a connected graph is at most `|V| δ`. -/
theorem abs_le_of_connected {G : SimpleGraph V} (connected : G.Preconnected) {f : V → ℝ} (mean : ∑ v, f v = 0) {δ : ℝ}
    (hδ : 0 ≤ δ) (edge : ∀ a b, G.Adj a b → |f a - f b| ≤ δ) (v : V) : |f v| ≤ Fintype.card V * δ := by
  have along {a b : V} (p : G.Walk a b) : f a - f b ≤ p.length * δ := by
    induction p with
    | nil => simp
    | cons adj p ih => rw [SimpleGraph.Walk.length, Nat.cast_succ]; linarith [(abs_le.1 (edge _ _ adj)).2]
  have apart (a b : V) : f a - f b ≤ Fintype.card V * δ :=
    let ⟨p, path⟩ := (connected a b).exists_isPath
    (along p).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 path.length_lt.le) hδ)
  obtain ⟨low, -, nonpos⟩ := exists_le_of_sum_le ⟨v, mem_univ v⟩ (f := f) (g := fun _ => 0) (by simp [mean])
  obtain ⟨high, -, nonneg⟩ := exists_le_of_sum_le ⟨v, mem_univ v⟩ (f := fun _ => 0) (g := f) (by simp [mean])
  exact abs_le.2 ⟨by linarith [apart high v], by linarith [apart v low]⟩

/-- If `q²` permutations include the identity, and follow all the edges of a connected graph with at most `q` vertices, then
their gap is at least `1 / (4 q⁷)`. -/
theorem isExpandingFamily_of_connected {G : SimpleGraph V} (connected : G.Preconnected) {i₀ : ι} (lazy : ∀ v, π i₀ v = v)
    (follows : ∀ a b, G.Adj a b → ∃ i, π i a = b) {q : ℕ} (pos : 0 < q) (vertices : Fintype.card V ≤ q)
    (degree : Fintype.card ι = q * q) : IsExpandingFamily π (1 - 1 / (4 * q ^ 7)) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 pos
  refine .of_poincare (γ := 1 / q ^ 3) lazy ?_ fun f mean => ?_
  · have square : ((1 - 1 / (4 * q ^ 7)) * (q * q) : ℝ) ^ 2 = (q * q) ^ 2 - 1 / q ^ 3 / 2 + (1 / (4 * q ^ 5)) ^ 2 := by
      field_simp; ring
    rw [degree, Nat.cast_mul, square]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have edge (a b : V) (adj : G.Adj a b) : (f a - f b) ^ 2 ≤ ∑ i, ∑ v, (f v - f (π i v)) ^ 2 := by
    obtain ⟨i, rfl⟩ := follows a b adj
    rw [← sum_prod_type']
    exact single_le_sum (f := fun p : ι × V => (f p.2 - f (π p.1 p.2)) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ (i, a))
  have nonneg : 0 ≤ ∑ i, ∑ v, (f v - f (π i v)) ^ 2 := by positivity
  generalize ∑ i, ∑ v, (f v - f (π i v)) ^ 2 = energy at edge nonneg ⊢
  have hV : (Fintype.card V : ℝ) ≤ q := Nat.cast_le.2 vertices
  have small (v : V) : f v ^ 2 ≤ q ^ 2 * energy := by
    have := (abs_le_of_connected connected mean (Real.sqrt_nonneg _) (fun a b adj => Real.abs_le_sqrt (edge a b adj)) v).trans
      (mul_le_mul_of_nonneg_right hV (Real.sqrt_nonneg _))
    simpa only [sq_abs, mul_pow, Real.sq_sqrt nonneg] using pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  calc ∑ v, f v ^ 2 ≤ Fintype.card V * (q ^ 2 * energy) := by simpa using sum_le_sum (s := univ) fun v _ => small v
    _ ≤ q * (q ^ 2 * energy) := mul_le_mul_of_nonneg_right hV (by positivity)
    _ = q ^ 3 * energy := by ring

/-! ## Products -/

/-- A step of one graph followed by an independent step of another. -/
theorem isExpandingFamily_product {σ : κ → Perm V} (hπ : IsExpandingFamily π ε) (hσ : IsExpandingFamily σ μ) :
    IsExpandingFamily (fun p : κ × ι => σ p.1 * π p.2) (ε * μ) := fun f mean =>
  calc ∑ v, (∑ p : κ × ι, f ((σ p.1 * π p.2) v)) ^ 2
      = ∑ v, (∑ i, ∑ k, f (σ k (π i v))) ^ 2 := Finset.sum_congr rfl fun v _ => by rw [sum_prod_type, Finset.sum_comm]; rfl
    _ ≤ (ε * Fintype.card ι) ^ 2 * ∑ v, (∑ k, f (σ k v)) ^ 2 :=
      hπ (fun v => ∑ k, f (σ k v)) (by rw [Finset.sum_comm]; simp [Equiv.sum_comp, mean])
    _ ≤ (ε * Fintype.card ι) ^ 2 * ((μ * Fintype.card κ) ^ 2 * ∑ v, f v ^ 2) :=
      mul_le_mul_of_nonneg_left (hσ f mean) (sq_nonneg _)
    _ = _ := by rw [card_prod, Nat.cast_mul]; ring

/-! ## The derandomized square -/

/-- It is enough to bound the bilinear form. -/
theorem isExpandingFamily_of_bilinear [Nonempty ι] (pos : 0 < ε) (h : ∀ g f : V → ℝ, ∑ v, g v = 0 → ∑ v, f v = 0 →
    ∑ i, ∑ v, g v * f (π i v) ≤ ε * Fintype.card ι * ((∑ v, g v ^ 2 + ∑ v, f v ^ 2) / 2)) : IsExpandingFamily π ε := by
  intro f mean
  have hc : 0 < ε * Fintype.card ι := mul_pos pos (Nat.cast_pos.2 Fintype.card_pos)
  generalize ε * Fintype.card ι = c at h hc ⊢
  have := h (fun v => ∑ i, f (π i v)) (fun v => c * f v) (by rw [Finset.sum_comm]; simp [Equiv.sum_comp, mean])
    (by rw [← mul_sum, mean, mul_zero])
  rw [Finset.sum_comm] at this
  simp only [← mul_sum, mul_pow, mul_left_comm _ c, ← pow_two] at this
  linarith [le_of_mul_le_mul_left this hc]

/-- An expander behaves like the complete graph with the weight `1 - μ`, and like some contraction with the weight `μ`. -/
theorem bilinear_le [Nonempty ι] {H : κ → Perm ι} (hH : IsExpandingFamily H μ) (hμ : 0 ≤ μ) (X Y : ι → ℝ) :
    ∑ a, ∑ i, X i * Y (H a i) ≤ Fintype.card κ / 2 *
      (((1 - μ) / Fintype.card ι * (∑ i, X i) ^ 2 + μ * ∑ i, X i ^ 2) +
        ((1 - μ) / Fintype.card ι * (∑ i, Y i) ^ 2 + μ * ∑ i, Y i ^ 2)) := by
  have hD : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨x, hx⟩ : ∃ x : ℝ, ∑ i, X i = Fintype.card ι * x := ⟨_, (mul_div_cancel₀ _ hD.ne').symm⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, ∑ i, Y i = Fintype.card ι * y := ⟨_, (mul_div_cancel₀ _ hD.ne').symm⟩
  -- The mixing lemma is applied to the two functions minus their means.
  have mixing := (abs_le.1 (hH.abs_sub_le hμ (fun i => X i - x) fun i => Y i - y)).2
  simp only [sub_sq, sub_mul (X _), mul_sub, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, Equiv.sum_comp, sum_const,
    nsmul_eq_mul, card_univ, hx, hy, sub_self, mul_zero, zero_div] at mixing
  have cancel (z : ℝ) : (1 - μ) / Fintype.card ι * (Fintype.card ι * z) ^ 2 = (1 - μ) * Fintype.card ι * z ^ 2 := by field_simp
  rw [hx, hy, cancel, cancel]
  linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card κ)) hD.le) (sq_nonneg (x - y))]

/-- **The derandomized square** takes a step with the label `i`, and then a step whose label is a neighbor of `i` in `H`. -/
theorem isExpandingFamily_derandomizedSquare [Nonempty ι] [Nonempty κ] {H : κ → Perm ι} (hπ : IsExpandingFamily π ε)
    (hH : IsExpandingFamily H μ) (hμ : 0 < μ) (hμ' : μ ≤ 1) :
    IsExpandingFamily (fun p : κ × ι => π (H p.1 p.2) * π p.2) ((1 - μ) * ε ^ 2 + μ) := by
  have hD : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have one_side {σ : ι → Perm V} (hσ : IsExpandingFamily σ ε) {f : V → ℝ} (mean : ∑ v, f v = 0) :
      ∑ u, ((1 - μ) / Fintype.card ι * (∑ i, f (σ i u)) ^ 2 + μ * ∑ i, f (σ i u) ^ 2) ≤
        ((1 - μ) * ε ^ 2 + μ) * Fintype.card ι * ∑ v, f v ^ 2 := by
    have norm : ∑ u, ∑ i, f (σ i u) ^ 2 = Fintype.card ι * ∑ v, f v ^ 2 := by
      rw [Finset.sum_comm]; simp [Equiv.sum_comp _ (f · ^ 2)]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, norm]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hσ f mean) (div_nonneg (sub_nonneg.2 hμ') hD.le)) le_rfl).trans_eq ?_
    field_simp
  refine isExpandingFamily_of_bilinear (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hμ') (sq_nonneg ε)) hμ) ?_
  intro g f hg hf
  -- Sum over the vertex `u` in the middle of the two steps.
  have middle : ∑ p : κ × ι, ∑ v, g v * f ((π (H p.1 p.2) * π p.2) v) = ∑ u, ∑ a, ∑ i, g ((π i).symm u) * f (π (H a i) u) := by
    rw [Finset.sum_congr rfl fun (p : κ × ι) _ => ((π p.2).symm.sum_comp _).symm, Finset.sum_comm]
    simp only [sum_prod_type, Perm.mul_apply, apply_symm_apply]
  rw [middle]
  refine (sum_le_sum fun u _ => bilinear_le hH hμ.le (fun i => g ((π i).symm u)) fun i => f (π i u)).trans ?_
  rw [← mul_sum, sum_add_distrib, card_prod, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (one_side hπ.symm hg) (one_side hπ hf))
    (div_nonneg (Nat.cast_nonneg _) zero_le_two)).trans_eq ?_
  ring

end MonotoneMatching.Reingold
