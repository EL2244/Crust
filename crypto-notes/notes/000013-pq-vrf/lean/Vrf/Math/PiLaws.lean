import Vrf.Math.SteadyLaws
/-! # Independent draws: splitting, one random place, and exchange of indices -/
noncomputable section
namespace Vrf.Math
open Classical Common Common.Subgaussian
open scoped ENNReal
variable {Q ι κ α β : Type} {R : Q → Type}

/-- Independent draws inside and outside a set of places. -/
theorem mean_pi_split [Fintype ι] (p : ι → Prop) [DecidablePred p] [Fintype {i // p i}] [Fintype {i // ¬ p i}] (P : ι → PMF β)
    (φ : (ι → β) → ℝ≥0∞) : mean (pi P) φ = mean (pi fun i : {i // ¬ p i} => P i) fun a => mean (pi fun i : {i // p i} => P i)
      fun b => φ fun i => if h : p i then b ⟨i, h⟩ else a ⟨i, h⟩ := by
  unfold mean
  rw [← (Equiv.piEquivPiSubtypeProd p fun _ => β).symm.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  have e : pi P ((Equiv.piEquivPiSubtypeProd p fun _ => β).symm (b, a)) =
      pi (fun i : {i // ¬ p i} => P i) a * pi (fun i : {i // p i} => P i) b := by
    rw [pi_apply, pi_apply, pi_apply, ← Fintype.prod_subtype_mul_prod_subtype p, mul_comm]
    congr 1 <;> exact Finset.prod_congr (by congr; exact Subsingleton.elim _ _) fun i _ => by simp [i.2]
  rw [e, mul_assoc]; rfl
/-- All places but one are fixed. -/
theorem pi_one_place [Fintype ι] [DecidableEq ι] (f : ι) (P : ι → PMF β) (z : ι → β) (h : ∀ i, i ≠ f → P i = .pure (z i)) :
    pi P = (P f).map (Function.update z f) := by
  ext y
  rw [pi_apply, PMF.map_apply, tsum_eq_single (y f), ← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
  swap
  · exact fun b hb => if_neg fun e => hb (by rw [e, Function.update_self])
  split
  · rename_i e
    rw [Finset.prod_eq_one, mul_one]
    intro i hi
    have hi := Finset.ne_of_mem_erase hi
    rw [h i hi, e, Function.update_of_ne hi]; simp
  · rename_i e
    obtain ⟨i, hi⟩ := Function.ne_iff.1 e
    have n : i ≠ f := by rintro rfl; simp at hi
    rw [Function.update_of_ne n] at hi
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨n, Finset.mem_univ i⟩) (by rw [h i n]; simp [hi]), mul_zero]
theorem mean_pi_swap [Fintype ι] [Fintype κ] (P : ι → κ → PMF β) (φ : (ι → κ → β) → ℝ≥0∞) :
    mean (pi fun i => pi (P i)) φ = mean (pi fun j => pi fun i => P i j) fun v => φ fun i j => v j i := by
  rw [← mean_map (f := fun (v : κ → ι → β) i j => v j i)]
  congr 1; ext z
  have := map_equiv_apply (pi fun j => pi fun i => P i j) (Equiv.piComm fun _ _ => β) z
  refine Eq.trans ?_ this.symm
  simp only [pi_apply]; exact Finset.prod_comm
theorem mean_pi_map [Fintype ι] (P : ι → PMF α) (f : ι → α → β) (φ : (ι → β) → ℝ≥0∞) :
    mean (pi fun i => (P i).map (f i)) φ = mean (pi P) fun y => φ fun i => f i (y i) := by rw [pi_map, mean_map]
theorem mean_pi_bind [Fintype ι] (P : ι → PMF α) (f : ι → α → PMF β) (φ : (ι → β) → ℝ≥0∞) :
    mean (pi fun i => (P i).bind (f i)) φ = mean (pi P) fun y => mean (pi fun i => f i (y i)) φ := by rw [pi_bind, mean_bind]
theorem fx_each' (g : (x : Q) → R x) {n : ℕ} (f : Fin n → Prog Q R α) : fixed g (each n f) = pi fun i => fixed g (f i) := by
  rw [fx_each, pi_eq_each]
/-- The chance that some place differs from a given value. -/
theorem mean_pi_ne [Fintype ι] (P : ι → PMF β) (y : ι → β) :
    mean (pi P) (fun v => ind (v ≠ y)) ≤ ∑ i, mean (P i) fun b => ind (b ≠ y i) := by
  refine (mean_mono _ fun v _ => (ind_mono fun h => ?_).trans (ind_exists_mem_le Finset.univ fun i => v i ≠ y i)).trans ?_
  · simpa using Function.ne_iff.1 h
  · rw [mean_sum]; exact Finset.sum_le_sum fun i _ => (mean_pi_one P i fun b => ind (b ≠ y i)).le
theorem pr_not_bind (E : Env Q R) (p : Prog Q R α) (D : α → Prog Q R Prop) :
    E.Pr (p >>= fun a => Not <$> D a) = 1 - E.Pr (p >>= D) := by rw [← Env.pr_not, map_bind]
end Vrf.Math
