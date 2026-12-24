import CollisionMemory.Dial.Coefficients

/-!
# A segment at real settings (Lemma 6.13, Steps 1 and 2)

A segment `U` takes the past `G` to the state `G'`. We expand its matrix element `F(β, θ, α) = ∑ p_ki(θ) β^k α^i`, so that
`p_ki(θ)` is the inner product of `G'_k` with `U[θ] G_i`: the dial turns for the segment, and the past is held still. For real `θ`
the operator `U[θ]` is an isometry, whatever the memory holds.
-/

noncomputable section
namespace CollisionMemory.Dial
open Matrix Shared.Quantum Finset ComplexConjugate
variable {I L O E : Type} [Fintype L] [Fintype O] [Fintype E] (dial : Dial I)
variable (G' : I → Ket (O × E)) (U : I → Matrix O L ℂ) (G : I → Ket (L × E))

/-- The function `p_ki`. -/
def segmentCoeff (k i : ℕ) (θ : ℂ) : ℂ := taylorCoeff₂ k i fun β α => dial.matrixElement G' U G β θ α

theorem entire_matrixElement {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {a b c : Z → ℂ} (ha : Entire a)
    (hb : Entire b) (hc : Entire c) : Entire fun z => dial.matrixElement G' U G (a z) (b z) (c z) :=
  .sum fun _ _ => .sum fun _ _ => .sum fun _ _ => dial.entire_triple ha hb hc _ _ _

theorem entire_coeff_matrixElement (k : ℕ) : Entire₂ fun α θ => taylorCoeff k fun β => dial.matrixElement G' U G β θ α :=
  entire_taylorCoeff (F := fun (w : ℂ × ℂ) β => dial.matrixElement G' U G β w.2 w.1)
    (dial.entire_matrixElement G' U G contDiff_snd contDiff_fst.snd contDiff_fst.fst) k

theorem entire_segmentCoeff (k i : ℕ) : Entire (dial.segmentCoeff G' U G k i) :=
  (dial.entire_coeff_matrixElement G' U G k).coeff i

/-- When the dial turns for the past as well, the segment produces the new state. -/
theorem matrixElement_self (β θ : ℂ) : dial.matrixElement G' U G β θ θ = dial.overlap G' (extend U G) β θ := by
  rw [overlap, Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => sum_comm.trans (sum_congr rfl fun e _ => ?_)
  simp only [dial.triple_self]
  rw [← map_sum]
  exact congrArg _ (funext fun f => Finset.sum_apply _ _ _)

/-- **The product rule** (equation 6.5). -/
theorem product_rule (k n : ℕ) : taylorCoeff₂ k n (dial.overlap G' (extend U G)) =
    ∑ i ∈ range (n + 1), taylorCoeff (n - i) (dial.segmentCoeff G' U G k i) := by
  refine Eq.trans ?_ ((dial.entire_coeff_matrixElement G' U G k).taylorCoeff_diagonal n)
  simp only [taylorCoeff₂, matrixElement_self]

variable {U} [Finite I] [DecidableEq L]

/-- For real `θ`, the vectors `G'_k` and `U[θ] G_i` lie in one Hilbert space, and `U[θ]` preserves inner products. They are
indexed by `(k, false)` and `(i, true)`. -/
theorem exists_gram (isometry : ∀ f, IsIsometry (U f)) (θ : ℝ) : ∃ K : ℕ × Bool → ℕ × Bool → ℂ, IsGram K ∧
    (∀ k i, K (k, false) (i, false) = taylorCoeff₂ k i (dial.overlap G' G')) ∧
    (∀ k i, K (k, false) (i, true) = dial.segmentCoeff G' U G k i θ) ∧
    ∀ k i, K (k, true) (i, true) = taylorCoeff₂ k i (dial.overlap G G) := by
  -- The term `none` is a component of `G'[α]`, and the terms `some a` add up to that component of `U[θ] G[α]`.
  let u (o : O) (x : Option L) : I → ℂ := x.elim 1 fun a f => U f o a
  let g (o : O) (e : E) (x : Option L) : I → ℂ := x.elim (fun f => G' f (o, e)) fun a f => G f (a, e)
  let c (b : Bool) (x : Option L) : ℂ := if x.isSome = b then 1 else 0
  let K (b b' : Bool) (β α : ℂ) : ℂ :=
    ∑ o, ∑ e, ∑ x, ∑ y, conj (c b x) * c b' y * dial.triple β θ α (star (g o e x)) (star (u o x) * u o y) (g o e y)
  have gram : IsGram fun p q : ℂ × Bool => K p.2 q.2 (conj p.1) q.1 :=
    IsGram.sum _ fun o _ => IsGram.sum _ fun e _ =>
      (dial.isGram_triple θ).combination (fun p : ℂ × Bool => c p.2) fun p x => (p.1, u o x, g o e x)
  have entire (b b' : Bool) : Entire₂ (K b b') :=
    ContDiff.sum fun _ _ => .sum fun _ _ => .sum fun _ _ => .sum fun _ _ =>
      contDiff_const.mul (dial.entire_triple contDiff_fst contDiff_const contDiff_snd _ _ _)
  refine ⟨_, gram.taylorCoeff₂ entire, ?_, ?_, ?_⟩ <;>
    refine fun k i => congrArg (taylorCoeff₂ k i) (funext fun β => funext fun α => ?_)
  · simp [K, c, u, g, Fintype.sum_option, dial.triple_one, overlap, Fintype.sum_prod_type]
  · refine sum_congr rfl fun o _ => Eq.trans ?_ sum_comm
    simp [c, u, g, Fintype.sum_option]
  · have orthonormal (a a' : L) : ∑ o, (star fun f => U f o a) * (fun f => U f o a') = if a = a' then 1 else 0 := by
      funext f
      rw [Finset.sum_apply]
      exact (congrFun (congrFun (isometry f) a) a').trans (by rw [Matrix.one_apply]; split_ifs <;> rfl)
    calc _ = ∑ o, ∑ e, ∑ a, ∑ a', dial.triple β θ α (star fun f => G f (a, e))
            ((star fun f => U f o a) * fun f => U f o a') fun f => G f (a', e) := by simp [K, c, u, g, Fintype.sum_option]
      _ = ∑ e, ∑ a, dial.pair β α (star fun f => G f (a, e)) fun f => G f (a, e) := by
          refine sum_comm.trans (sum_congr rfl fun e _ => sum_comm.trans (sum_congr rfl fun a _ => sum_comm.trans ?_))
          simp only [← LinearMap.sum_apply, ← map_sum, orthonormal]
          rw [sum_eq_single a (fun a' _ ne => by simp [ne.symm]) (by simp), ite_eq_left rfl, dial.triple_one]
      _ = _ := by rw [overlap, Fintype.sum_prod_type]; exact sum_comm

/-- **On the real axis, `|p_ki| ≤ ‖G'_k‖ ‖G_i‖`.** -/
theorem norm_segmentCoeff_le (isometry : ∀ f, IsIsometry (U f)) (k i : ℕ) (θ : ℝ) :
    ‖dial.segmentCoeff G' U G k i θ‖ ≤ dial.coeffNorm G' k * dial.coeffNorm G i := by
  obtain ⟨K, gram, new, mixed, old⟩ := dial.exists_gram G' G isometry θ
  have := gram.cauchy_schwarz (k, false) (i, true)
  rwa [new, mixed, old] at this

end CollisionMemory.Dial
