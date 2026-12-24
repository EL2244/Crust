import CliqueToHypergraph.Forgery.Products
import CliqueToHypergraph.Forgery.Reflection
import CliqueToHypergraph.Prediction.Rows

/-!
# The forgery is scored from independent rows, which can be reflected

Once the edges between `B` and `C` are fixed, the weighted rows of the vertices of `A` on the parts `B i` are
independent. So the forgery has the shape to which the argument of Nisan and Wigderson applies.
-/

noncomputable section

namespace CliqueToHypergraph.Forgery

open Finset

variable {A C E : Type} {t n : ℕ}

open Classical in
/-- The positions where the row of the vertex `u.2` on the part `B u.1` is forced to be +1. -/
def forced (YA : Finset A) (YB : Fin t → Finset (Fin n)) (u : Fin t × A) : Finset (Fin n) :=
  if u.2 ∈ YA then YB u.1 else ∅

/-- The mean of the sign that the weighted row `ξ` at `u` gives to the product of rows `w`. -/
def tunedMean (α : ℝ) (YB : Fin t → Finset (Fin n)) (w : Fin t → Fin n → ℝ) (u : Fin t × A) (ξ : Fin n → ℝ) : ℝ :=
  tuning α n (YB u.1).card * rowMean α ξ (w u.1)

/-- The means that the row at `u` gives to all entries of the table. -/
def rows (α : ℝ) (verts : E → Finset C) (YA : Finset A) (YB : Fin t → Finset (Fin n)) (cb : CrossEdges t n C)
    (u : Fin t × A) : Law (E → ℝ) :=
  (weightedRow (forced YA YB u)).map fun ξ J => tunedMean α YB (products cb (verts J)) u ξ

variable [Fintype A] {α : ℝ} {YA : Finset A} {YB : Fin t → Finset (Fin n)}

/-- All the weighted rows. -/
def weightedRows (YA : Finset A) (YB : Fin t → Finset (Fin n)) : Law (Fin t × A → Fin n → ℝ) :=
  Law.pi fun u => weightedRow (forced YA YB u)

theorem pi_rows (verts : E → Finset C) (cb : CrossEdges t n C) : Law.pi (rows α verts YA YB cb)
    = (weightedRows YA YB).map fun ξ u J => tunedMean α YB (products cb (verts J)) u (ξ u) :=
  Law.pi_map _ fun u ξ J => tunedMean α YB (products cb (verts J)) u ξ

theorem forged_eq_scoredTable [Fintype C] [Fintype E] (verts : E → Finset C) (φ : (Fin t × A → Bool) → ℝ)
    (YC : Finset C) : forged α verts φ YA YB YC
      = (crossEdges YC YB).bind fun cb => scoredTable (rows α verts YA YB cb) φ fun _ => True := by
  classical
  have weighted : weightedRows YA YB = (crossEdges YA YB).bind fun ab =>
      ((weight n).iid ((Fin t × A) × Fin n)).map fun ω u q => sgn (ab (u, q)) * ω (u, q) := by
    have entries := Law.pi_uncurry fun x : (Fin t × A) × Fin n =>
      weightedSign n (if x.2 ∈ forced YA YB x.1 then 1 else 0)
    have inside (x : (Fin t × A) × Fin n) : x.1.2 ∈ YA ∧ x.2 ∈ YB x.1.1 ↔ x.2 ∈ forced YA YB x.1 := by
      unfold forced; split_ifs with h <;> simp [h]
    refine Law.ext' fun F => (congrArg (·.ex fun ξ => F fun u q => ξ (u, q)) entries).symm.trans ?_
    simp only [weightedSign, Law.pi_bind, Law.pi_map, Law.ex_bind, Law.ex_map, crossEdges, inside, planted_eq, signs]
  rw [forged, Law.bind_comm]
  simp only [scoredTable, pi_rows, weighted, Law.map_bind, Law.bind_bind, ite_true]
  rfl

section

variable (bounds : ForgeryBounds α YA YB)
include bounds

theorem size_pos : 0 < n := by have := bounds.large; omega

theorem card_forced_le (u : Fin t × A) : (forced YA YB u).card ≤ 2 * √n := by
  unfold forced
  split_ifs
  exacts [bounds.sparse _, by simp]

theorem lean_bounds (i : Fin t) : 0 < α ^ 3 ∧ α ^ 3 ≤ lean α (YB i) :=
  ⟨pow_pos bounds.pos 3, le_lean bounds.pos bounds.small (size_pos bounds) (bounds.dense i) (bounds.sparse i)⟩

theorem abs_tuning_le (i : Fin t) : |tuning α n (YB i).card| ≤ 1 := by
  obtain ⟨pos, le⟩ := lean_bounds bounds i
  rwa [tuning_card, abs_of_pos (div_pos pos (pos.trans_le le)), div_le_one (pos.trans_le le)]

theorem abs_tunedMean_le (w : Fin t → Fin n → ℝ) (u : Fin t × A) (ξ : Fin n → ℝ) : |tunedMean α YB w u ξ| ≤ 1 / 2 :=
  (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (abs_tuning_le bounds _)).trans (abs_rowMean_le _ _ _))

end

/-- Errors that are small multiples of one well-behaved number `y i` for each part add up to little. -/
private theorem ex_exp_sum_le {Ω : Type} {μ : Law Ω} (ht : 1 ≤ t) {error : Ω → Fin t × A → ℝ} {y : Fin t → Ω → ℝ}
    (moment : ∀ i, (μ.ex fun ω => Real.exp (y i ω)) ≤ 12) (nonneg : ∀ i ω, 0 ≤ y i ω) (c : A → ℝ)
    (total : 2 * t * ∑ v, c v ≤ 1) (each : ∀ ω u, error ω u ≤ c u.2 * (1 + y u.1 ω)) :
    (μ.ex fun ω => Real.exp (2 * ∑ u, error ω u)) ≤ 36 := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  calc _ ≤ μ.ex fun ω => (unif (Fin t)).ex fun i => Real.exp (1 + y i ω) := by
        refine μ.ex_mono fun ω => le_trans (Real.exp_le_exp.2 ?_) (Law.jensen_exp _ _)
        have sum : ∑ u, error ω u ≤ (∑ v, c v) * ∑ i, (1 + y i ω) :=
          (sum_le_sum fun u _ => each ω u).trans_eq (by rw [Fintype.sum_prod_type, sum_comm, sum_mul_sum])
        have nonneg : 0 ≤ ∑ i, (1 + y i ω) := sum_nonneg fun i _ => by linarith [nonneg i ω]
        rw [ex_unif, Fintype.card_fin, le_div_iff₀ (Nat.cast_pos.2 ht)]
        linarith [mul_le_mul_of_nonneg_right sum t.cast_nonneg, mul_le_mul_of_nonneg_right total nonneg]
    _ ≤ 3 * 12 := by
        rw [Law.ex_comm]
        refine Law.ex_le_const _ fun i => ?_
        simp only [Real.exp_add, Law.ex_const_mul]
        exact mul_le_mul Real.exp_one_lt_three.le (moment i) (μ.ex_nonneg _ fun _ => (Real.exp_pos _).le) (by norm_num)
    _ = 36 := by norm_num

/-- The rows can be reflected at every entry that is not inside the clique. The other entries move little because their
products are nearly orthogonal. The entry itself is negated exactly, except in the few rows of clique vertices. -/
theorem reflectable [Fintype C] (bounds : ForgeryBounds α YA YB) {verts : E → Finset C}
    (distinct : Function.Injective verts) {YC : Finset C} {J : E} (outside : ¬ verts J ⊆ YC) {Q : ℝ} (hQ : 36 ≤ Q) :
    Reflectable (crossEdges YC YB) (rows α verts YA YB) Q J := by
  classical
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (size_pos bounds)
  have root : 0 < √n := Real.sqrt_pos.2 hn
  choose π coupling negated steady using fun (cb : CrossEdges t n C) (u : Fin t × A) =>
    exists_reflection α (le_trans (by norm_num) bounds.large) (card_forced_le bounds u) (abs_products cb (verts J) u.1)
  let means (cb : CrossEdges t n C) (u : Fin t × A) (ξ : Fin n → ℝ) (J : E) :=
    tunedMean α YB (products cb (verts J)) u ξ
  have untuned (i : Fin t) (x : ℝ) : (tuning α n (YB i).card * x) ^ 2 ≤ x ^ 2 :=
    sq_le_sq.2 ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) (abs_tuning_le bounds i)))
  refine ⟨fun cb u => (π cb u).map fun ξ => (means cb u ξ.1, means cb u ξ.2), fun cb u =>
    ⟨congrArg (·.map (means cb u)) (coupling cb u).1, congrArg (·.map (means cb u)) (coupling cb u).2⟩,
    fun J' => le_trans ?_ hQ⟩
  by_cases same : J' = J
  · refine ex_exp_sum_le bounds.parts (fun i => ex_exp_balance_le outside i (by positivity) (bounds.sparse i))
      (fun _ _ => by positivity) (fun v => if v ∈ YA then 8 * α ^ 2 / √n else 0) ?_ fun cb u => ?_
    · rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← mul_div_assoc, ← mul_div_assoc, div_le_one root]
      linarith [bounds.few_clique_rows]
    simp only [reflectionError, same, ite_true, Law.ex_map, means, tunedMean, sub_neg_eq_add, ← mul_add]
    refine (Law.ex_mono _ fun _ => untuned _ _).trans ((negated cb u).trans ?_)
    unfold forced
    split_ifs
    · generalize (∑ q ∈ YB u.1, products cb (verts J) u.1 q) ^ 2 = z
      calc _ ≤ α ^ 2 * ((8 * √n + z) / (√n * √n)) := by
            rw [Real.mul_self_sqrt hn.le]; gcongr; linarith [bounds.sparse u.1]
        _ = _ := by field_simp; ring
    · simp
  · refine ex_exp_sum_le bounds.parts (ex_exp_overlap_le (distinct.ne (Ne.symm same)) (size_pos bounds))
      (fun _ _ => by positivity) (fun _ => 50 * α ^ 2 / n) ?_ fun cb u => ?_
    · rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, ← mul_div_assoc, div_le_one hn]
      linarith [bounds.few_rows]
    simp only [reflectionError, ite_eq_right same, Law.ex_map, means, tunedMean, ← mul_sub]
    refine (Law.ex_mono _ fun _ => untuned _ _).trans ((steady cb u _ (abs_products _ _ _)).trans ?_)
    have near := sum_sub_sum_compl_sq_le (bounds.sparse u.1)
      (a := fun q => products cb (verts J) u.1 q * products cb (verts J') u.1 q) (by simp [abs_mul, abs_products])
    generalize ∑ q, products cb (verts J) u.1 q * products cb (verts J') u.1 q = all at *
    generalize ∑ q ∈ (YB u.1)ᶜ, products cb (verts J) u.1 q * products cb (verts J') u.1 q = out at *
    calc _ = α ^ 2 / (n : ℝ) ^ 2 * (4 * all ^ 2 + 18 * n) := by field_simp
      _ ≤ α ^ 2 / (n : ℝ) ^ 2 * (50 * n + 50 / 4 * out ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (all - 2 * out), sq_nonneg out]) (by positivity)
      _ = _ := by field_simp

end CliqueToHypergraph.Forgery
