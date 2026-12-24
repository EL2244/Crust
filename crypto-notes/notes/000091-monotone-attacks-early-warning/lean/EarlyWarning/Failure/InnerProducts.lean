import EarlyWarning.Failure.Supports

/-!
# Inner products with an error vector

Given the positions of the errors of `e`, the inner product `⟨e, f⟩` is zero if they avoid the support of `f`, and
uniform otherwise. The inner products with `f` and `f'` are independent as soon as some error lies in just one of the
two supports.
-/

noncomputable section
namespace EarlyWarning.Failure
open Finset
open scoped Classical symmDiff

/-- The sum of errors with the given positions and independent uniform values. -/
def withPositions : List Position → Law ErrorVector
  | [] => .pure 0
  | i :: L => (unif 𝔽).bind fun a => (withPositions L).map (Pi.single i a + ·)

theorem χ_eq_bind (v : ℕ) : χ v = (randomList Position v).bind withPositions := by
  induction v with
  | zero => simp [withPositions]
  | succ v ih =>
    rw [χ_succ, ih, randomList_succ, unif_prod]
    simp only [Law.bind_bind, Law.map_bind, Law.bind_map, withPositions]
    exact Law.bind_congr _ fun i => Law.bind_comm _ _ _

/-- None of the positions lies in `S`. -/
def Avoids (L : List Position) (S : Finset Position) : Prop := ∀ i ∈ L, i ∉ S

/-- The probability that `t` errors avoid `m` given positions. -/
def η (m : ℕ) : ℝ := (1 - m / n) ^ t

theorem pr_avoids (S : Finset Position) : (randomList Position t).pr (Avoids · S) = η #S := by
  refine (pr_randomList_forall (· ∉ S) t).trans ?_
  rw [Law.pr_not, pr_unif_mem, card_position_eq, η]

variable {L : List Position} {i : Position} {f f' : ErrorVector}

theorem avoids_union {S T : Finset Position} : Avoids L (S ∪ T) ↔ Avoids L S ∧ Avoids L T := by
  simp only [Avoids, mem_union, not_or, imp_and, forall_and]

protected theorem Avoids.symmDiff {S T : Finset Position} (h : Avoids L (S ∪ T)) : Avoids L (S ∆ T) :=
  fun i hi mem => h i hi (symmDiff_subset_union mem)

theorem card_symmDiff {ι : Type} [DecidableEq ι] (S T : Finset ι) : #(S ∆ T) = #S + #T - 2 * #(S ∩ T) := by
  rw [two_mul, ← Nat.sub_sub, ← card_union, symmDiff_eq_sup_sdiff_inf]
  exact card_sdiff_of_subset inter_subset_union

/-! ## Given the positions -/

/-- The entry at a position of an error is uniform, whatever the other entries are. -/
theorem ex_single_add (h : i ∈ L) (a : 𝔽) (φ : ErrorVector → ℝ) :
    ((withPositions L).ex fun e => φ (Pi.single i a + e)) = (withPositions L).ex φ := by
  induction h generalizing φ with
  | head L =>
    simp only [withPositions, Law.ex_bind, Law.ex_map, ← add_assoc, ← Pi.single_add]
    exact ex_unif_comp (law_add_left a) fun b => (withPositions L).ex fun e => φ (Pi.single i b + e)
  | tail j _ ih =>
    simp only [withPositions, Law.ex_bind, Law.ex_map]
    exact Law.ex_congr _ fun b =>
      (Law.ex_congr _ fun e => congrArg φ (add_left_comm ..)).trans (ih fun e => φ (Pi.single j b + e))

theorem ex_unif_affine {F : Type} [Field F] [Finite F] {c : F} (hc : c ≠ 0) (x : F) (φ : F → ℝ) :
    ((unif F).ex fun a => φ (a * c + x)) = (unif F).ex φ :=
  ex_unif_equiv ((Equiv.mulRight₀ c hc).trans (Equiv.addRight x)) φ

/-- An error in the support of `f` alone makes `⟨e, f⟩` uniform and independent of `⟨e, f'⟩`. -/
theorem ex_fresh (h : i ∈ L) (hf : f i ≠ 0) (hf' : f' i = 0) (φ : 𝔽 → 𝔽 → ℝ) :
    ((withPositions L).ex fun e => φ (e ⬝ᵥ f) (e ⬝ᵥ f')) =
      (withPositions L).ex fun e => (unif 𝔽).ex fun x => φ x (e ⬝ᵥ f') := by
  rw [← (unif 𝔽).ex_const ((withPositions L).ex fun e => φ (e ⬝ᵥ f) (e ⬝ᵥ f')),
    ← Law.ex_congr _ fun a => ex_single_add h a fun e => φ (e ⬝ᵥ f) (e ⬝ᵥ f'), Law.ex_comm]
  simp only [add_dotProduct, single_dotProduct, hf', mul_zero, zero_add]
  exact Law.ex_congr _ fun e => ex_unif_affine hf (e ⬝ᵥ f) fun x => φ x (e ⬝ᵥ f')

theorem ex_dotProduct (L : List Position) (f : ErrorVector) (φ : 𝔽 → ℝ) :
    ((withPositions L).ex fun e => φ (e ⬝ᵥ f)) = if Avoids L (supp f) then φ 0 else (unif 𝔽).ex φ := by
  split_ifs with h
  · induction L with
    | nil => simp only [withPositions, Law.ex_pure, zero_dotProduct]
    | cons i L ih =>
      obtain ⟨first, rest⟩ := List.forall_mem_cons.1 h
      rw [mem_supp, not_not] at first
      simp only [withPositions, Law.ex_bind, Law.ex_map, add_dotProduct, single_dotProduct, first, mul_zero, zero_add, ih rest,
        Law.ex_const]
  · simp only [Avoids, not_forall, not_not] at h
    obtain ⟨i, hi, mem⟩ := h
    exact (ex_fresh (f' := 0) hi (mem_supp.1 mem) rfl fun x _ => φ x).trans (Law.ex_const _ _)

theorem pr_dotProduct (L : List Position) (f : ErrorVector) :
    ((withPositions L).pr fun e => e ⬝ᵥ f = 0) = if Avoids L (supp f) then 1 else 1 / (q : ℝ) := by
  rw [Law.pr_eq, ex_dotProduct L f fun x => if x = 0 then 1 else 0, ← Law.pr_eq, pr_unif_eq, card_field, ite_eq_left rfl]

/-- Unless the errors avoid the symmetric difference of the supports, the two inner products are independent. -/
theorem ex_independent (h : ¬Avoids L (supp f ∆ supp f')) (φ : 𝔽 → 𝔽 → ℝ) :
    ((withPositions L).ex fun e => φ (e ⬝ᵥ f) (e ⬝ᵥ f')) =
      (withPositions L).ex fun e' => (withPositions L).ex fun e => φ (e ⬝ᵥ f) (e' ⬝ᵥ f') := by
  simp only [Avoids, not_forall, not_not] at h
  obtain ⟨i, hi, mem⟩ := h
  have first {f f' : ErrorVector} (hf : f i ≠ 0) (hf' : f' i = 0) (φ : 𝔽 → 𝔽 → ℝ) :
      ((withPositions L).ex fun e => φ (e ⬝ᵥ f) (e ⬝ᵥ f')) =
        (withPositions L).ex fun e' => (withPositions L).ex fun e => φ (e ⬝ᵥ f) (e' ⬝ᵥ f') :=
    (ex_fresh hi hf hf' φ).trans (Law.ex_congr _ fun e' => by
      rw [ex_dotProduct L f fun x => φ x (e' ⬝ᵥ f'), ite_eq_right fun avoids => avoids i hi (mem_supp.2 hf)])
  simp only [mem_symmDiff, mem_supp] at mem
  by_cases hf : f i = 0
  · exact (first (by tauto) hf fun y x => φ x y).trans (Law.ex_comm ..)
  · exact first hf (by tauto) φ

/-! ## The probability that inner products vanish -/

/-- `p_m`, the probability that the inner product with a vector of weight `m` vanishes. -/
def vanishes (m : ℕ) : ℝ := η m + (1 - η m) / q

theorem pr_vanishes (f : ErrorVector) : ((χ t).pr fun e => e ⬝ᵥ f = 0) = vanishes #(supp f) := by
  simp only [χ_eq_bind, Law.pr_bind, pr_dotProduct]
  rw [Law.ex_ite, pr_avoids, vanishes]
  ring

/-- The probability that the errors avoid two supports, of sizes `m` and `m'`, that share `o` positions. -/
def ζ (m m' o : ℕ) : ℝ := η (m + m' - o)

/-- The probability that they avoid the symmetric difference of the supports, but not their union. -/
def ξ (m m' o : ℕ) : ℝ := η (m + m' - 2 * o) - ζ m m' o

/-- A bound on the probability that both inner products vanish. -/
def ζ' (m m' o : ℕ) : ℝ := ζ m m' o + (η m + η m' - 2 * ζ m m' o + ξ m m' o) / q + 1 / q ^ 2

/-- One if the errors avoid `S`, and zero otherwise. -/
def avoided (S : Finset Position) (L : List Position) : ℝ := if Avoids L S then 1 else 0

theorem ex_avoided (S : Finset Position) : (randomList Position t).ex (avoided S) = η #S := by
  rw [← pr_avoids, Law.pr_eq]
  rfl

theorem pr_both_vanish_le (f f' : ErrorVector) :
    ((χ t).pr fun e => e ⬝ᵥ f = 0 ∧ e ⬝ᵥ f' = 0) ≤ ζ' #(supp f) #(supp f') #(supp f ∩ supp f') := by
  have given (L : List Position) : ((withPositions L).pr fun e => e ⬝ᵥ f = 0 ∧ e ⬝ᵥ f' = 0) ≤ avoided (supp f ∪ supp f') L +
      (avoided (supp f) L + avoided (supp f') L + avoided (supp f ∆ supp f') L - 3 * avoided (supp f ∪ supp f') L) / q +
      1 / q ^ 2 := by
    have left := ((withPositions L).pr_mono fun e (h : e ⬝ᵥ f = 0 ∧ e ⬝ᵥ f' = 0) => h.1).trans_eq (pr_dotProduct L f)
    have right := ((withPositions L).pr_mono fun e (h : e ⬝ᵥ f = 0 ∧ e ⬝ᵥ f' = 0) => h.2).trans_eq (pr_dotProduct L f')
    have size : (q : ℝ) = 65521 := by norm_num [q_eq]
    by_cases line : Avoids L (supp f ∆ supp f')
    · generalize ((withPositions L).pr fun e => e ⬝ᵥ f = 0 ∧ e ⬝ᵥ f' = 0) = both at left right ⊢
      by_cases hf : Avoids L (supp f) <;> by_cases hf' : Avoids L (supp f') <;>
        norm_num [avoided, avoids_union, line, hf, hf', size] at left right ⊢ <;> linarith
    · have product : ((withPositions L).pr fun e => e ⬝ᵥ f = 0 ∧ e ⬝ᵥ f' = 0) =
          ((withPositions L).pr fun e => e ⬝ᵥ f = 0) * (withPositions L).pr fun e => e ⬝ᵥ f' = 0 := by
        rw [← Law.pr_prod_and, Law.pr_eq, Law.pr_eq, Law.ex_prod']
        exact ex_independent line fun x y => if x = 0 ∧ y = 0 then 1 else 0
      have hit : ¬(Avoids L (supp f) ∧ Avoids L (supp f')) := fun h => line (avoids_union.2 h).symmDiff
      rw [product, pr_dotProduct, pr_dotProduct]
      by_cases hf : Avoids L (supp f) <;> by_cases hf' : Avoids L (supp f')
      · exact (hit ⟨hf, hf'⟩).elim
      all_goals norm_num [avoided, avoids_union, line, hf, hf', size]
  rw [χ_eq_bind, Law.pr_bind]
  refine (Law.ex_mono _ given).trans_eq ?_
  simp only [Law.ex_add, Law.ex_sub, Law.ex_div_const, Law.ex_const_mul, Law.ex_const, ex_avoided, card_union, card_symmDiff, ζ', ξ, ζ]
  ring

end EarlyWarning.Failure
