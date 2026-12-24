import BlockFoldMonic

/-! Lemmas for round-by-round knowledge soundness: the extractor's output is unique, the event Good, honest quotients. -/
open Polynomial Finset
namespace PinRoundKnowledge
open Fold PinProtocolCounts
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
set_option linter.unusedSectionVars false

section Uniq
variable {F ι R : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]

lemma red_dvd {π π' : PG F R} (h : Red π) (hc : cross π π' = 0) : π.1 ∣ π'.1 := by
  obtain ⟨-, a, b, e⟩ := h
  refine ⟨a * π'.1 + ∑ i, b i * π'.2 i, ?_⟩
  have : ∀ i, π.1 * (b i * π'.2 i) = b i * π.2 i * π'.1 := fun i => by
    have : π.2 i * π'.1 - π'.2 i * π.1 = 0 := congrFun hc i
    linear_combination (-b i) * this
  rw [mul_add, mul_sum]; simp only [this]; rw [← sum_mul]
  linear_combination (-π'.1) * e

lemma red_eq {π π' : PG F R} (h : Red π) (h' : Red π') (hc : cross π π' = 0) : π = π' := by
  have c : ∀ i, π.2 i * π'.1 - π'.2 i * π.1 = 0 := congrFun hc
  have e : π.1 = π'.1 := eq_of_monic_of_associated h.1 h'.1 (associated_of_dvd_dvd (red_dvd h hc)
    (red_dvd h' (funext fun i => by
      show π'.2 i * π.1 - π.2 i * π'.1 = 0
      linear_combination -c i)))
  refine Prod.ext e (funext fun i => mul_right_cancel₀ h'.1.ne_zero ?_)
  have := c i; rw [e] at this; exact sub_eq_zero.1 this

/-- the linear-algebra extractor has a unique output -/
theorem ker_unique {A : Type} [AddCommGroup A] [Module F A] {x : ι → F} {v : ι → R → F} {κ : ℕ}
    {W : ι → A} {E : Finset ι} (hE : Tr x E) {π π' : PG F R} (h : Red π) (h' : Red π')
    (k : Ker x v κ W E π) (k' : Ker x v κ W E π') : π = π' := by
  obtain ⟨l, hl, l0, hk⟩ := k.1
  obtain ⟨s, hs⟩ := Function.ne_iff.1 l0
  have sE : s ∈ E := by_contra fun n => hs (hl.1 s n)
  have hp : (pg x v E l).1 ≠ 0 := fun e => by
    have := congrArg (eval (x s)) e
    simp only [pg, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_zero] at this
    rw [sum_eq_single_of_mem s sE fun s' _ n => by
      rw [prod_eq_zero (mem_erase.2 ⟨n.symm, sE⟩) (sub_self _), mul_zero]] at this
    refine mul_ne_zero hs (prod_ne_zero_iff.2 fun s' h => sub_ne_zero.2 fun e => ?_) this
    exact (mem_erase.1 h).1 (hE (mem_erase.1 h).2 sE e.symm)
  refine red_eq h h' (funext fun i => mul_right_cancel₀ hp ?_)
  have a := congrFun (k.2 l hl hk) i
  have b := congrFun (k'.2 l hl hk) i
  simp only [cross, Pi.zero_apply] at a b ⊢
  linear_combination π'.1 * a - π.1 * b

/-- Extraction succeeds with property Pw: the points passing the column check contain a transversal
a-set, and on EVERY such set the kernel extractor outputs a reduced π with Pw π. -/
def Good {A : Type} [AddCommGroup A] [Module F A] (x : ι → F) (v : ι → R → F) (κ a : ℕ) (W : ι → A)
    (ok : ι → Prop) (Pw : PG F R → Prop) : Prop :=
  (∃ E, Tr x E ∧ E.card = a ∧ ∀ s ∈ E, ok s) ∧
  ∀ E, Tr x E → E.card = a → (∀ s ∈ E, ok s) → ∃ π, Red π ∧ Ker x v κ W E π ∧ Pw π

open Classical in
lemma few {x : ι → F} {a : ℕ} {ok : ι → Prop} (h : ¬ ∃ E, Tr x E ∧ E.card = a ∧ ∀ s ∈ E, ok s) :
    ((univ.filter ok).image x).card < a := by
  by_contra hc
  obtain ⟨A, h1, h2⟩ := exists_subset_card_eq (not_lt.1 hc)
  obtain ⟨E, e1, e2, e3⟩ := exists_subset_injOn_image_eq_of_surjOn (f := x) {s | ok s} A fun a ha => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 (h1 ha)
    exact ⟨s, UniformProbability.mf hs, rfl⟩
  exact h ⟨E, e2, by rw [← card_image_of_injOn e2, e3, h2], fun s hs => e1 hs⟩

lemma quo_poly {B : Type} [CommRing B] [Algebra F B] {κ : ℕ} (hκ : 1 ≤ κ) (θ : B) (hθ : Gen F θ 2)
    (ψ : R → B) (f : R → F[X]) (hf : ∀ i, (f i).natDegree ≤ κ) : ∃ c : Fin κ → B, ∀ a : F,
    quo θ ψ (∑ i, ψ i * aeval θ (f i)) a (fun i => (f i).eval a) = ∑ t : Fin κ, a ^ (t : ℕ) • c t := by
  nontriviality B using exists_const
  set P : B[X] := ∑ i, C (ψ i) * (f i).map (algebraMap F B) with hP
  have hd : P.natDegree ≤ κ := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hf i))
  have hq : (P /ₘ (X - C θ)).natDegree < κ := by
    rw [natDegree_divByMonic _ (monic_X_sub_C θ), natDegree_X_sub_C]; omega
  refine ⟨fun t => (P /ₘ (X - C θ)).coeff t, fun a => ?_⟩
  have ev : ∀ u, P.eval u = ∑ i, ψ i * aeval u (f i) := fun u => by
    simp [hP, eval_finsetSum, eval_map_algebraMap]
  have hu : IsUnit (algebraMap F B a - θ) := by
    have := (hθ (X - C a) (X_sub_C_ne_zero a) (by simp)).neg
    simpa using this
  have e := congrArg (eval (algebraMap F B a)) (modByMonic_add_div P (X - C θ))
  rw [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_C, eval_mul, eval_eq_sum_range' hq, Finset.sum_range,
    ev, ev] at e
  simp only [aeval_algebraMap_apply_eq_algebraMap_eval, eval_sub, eval_X, eval_C] at e
  simp only [quo, Algebra.smul_def, map_pow, mul_comm (algebraMap F B _) (ψ _), ← e,
    mul_comm (algebraMap F B a ^ _)]
  rw [add_sub_cancel_left, mul_right_comm, Ring.mul_inverse_cancel _ hu, one_mul]
end Uniq
end PinRoundKnowledge
