import FeistelBeyondBirthday.Middle.Patterns

/-! # Patterns with few collisions

A plaintext that is alone in two rounds in a row gets shifts of its own, one on each half of the block. Together they all but erase
any function of mean zero. So each such plaintext shrinks the operator norm (Step 2 in the proof of Proposition 12.1). -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

namespace Middle
variable {G : Type} [AddCommGroup G] {t : ℕ} {β : ℝ}

/-- The shift `e`, for a plaintext outside `C` only. -/
def ownShift (C : Finset (Fin t)) (a : Fin t) (e : G) : G := if a ∈ C then 0 else e

/-- Shift the left halves of the plaintexts outside `C` independently. -/
def shiftLeft (U : Law G) (C : Finset (Fin t)) (φ : (Fin t → G × G) → ℝ) (X : Fin t → G × G) : ℝ :=
  (U.iid (Fin t)).ex fun e => φ fun a => X a + (ownShift C a (e a), 0)

/-- Shift the right halves of the plaintexts outside `C` independently. -/
def shiftRight (U : Law G) (C : Finset (Fin t)) (φ : (Fin t → G × G) → ℝ) (X : Fin t → G × G) : ℝ :=
  (U.iid (Fin t)).ex fun e => φ fun a => X a + (0, ownShift C a (e a))

variable [Fintype G] {U : Law G}

/-- Averaging over shifts from `U` leaves the mean of a function, and at most a fraction `β` of its energy besides. -/
def Smooths (U : Law G) (β : ℝ) : Prop :=
  ∀ u : G → ℝ, energy (fun x => U.ex fun e => u (x + e)) ≤ β * energy u + (unif G).ex u ^ 2

/-! ## Shifting both halves -/

theorem Smooths.both_halves (hU : Smooths U β) (hβ : 0 ≤ β) (u : G × G → ℝ) :
    energy (fun x => (U.prod U).ex fun e => u (x + (e.2, e.1))) ≤ 2 * β * energy u + (unif (G × G)).ex u ^ 2 := by
  let v (x : G × G) : ℝ := U.ex fun e => u (x + (e, 0))
  let mean (x : G) : ℝ := (unif G).ex fun y => u (x, y)
  have right : energy (fun x => (U.prod U).ex fun e => u (x + (e.2, e.1))) ≤
      β * energy v + energy fun x => U.ex fun e => mean (x + e) := by
    simp only [energy, ex_unif_pair, ← Law.ex_const_mul (unif G) β fun x => Law.ex _ _, ← Law.ex_add]
    refine Law.ex_mono _ fun x => ?_
    simpa [energy, v, mean, Law.ex_prod, Law.ex_comm (unif G) U] using hU fun y => v (x, y)
  have hv : energy v ≤ energy u := energy_ex_le U (fun _ => add_left_injective _) u
  have hmean : energy mean ≤ energy u := by
    simp only [energy, ex_unif_pair]
    exact Law.ex_mono _ fun x => Law.ex_sq_le _ _
  rw [ex_unif_pair u]
  nlinarith [hU mean]

theorem energy_shift_centre_shift (hU : Smooths U β) (hβ : 0 ≤ β) (C C' : Finset (Fin t)) (φ : (Fin t → G × G) → ℝ) :
    energy (shiftRight U C (centre (shiftLeft U C' φ))) ≤ (2 * β) ^ #(C ∪ C')ᶜ * energy φ := by
  have tensor := energy_tensor_le (U.prod ((unif (Kick (G × G))).prod U)) (fun k => kickWeight k.2.1)
    (fun a k x => kick k.2.1 (x + (0, ownShift C a k.1)) + (ownShift C' a k.2.2, 0))
    (fun a => if a ∈ (C ∪ C')ᶜ then 2 * β else 1) (fun a => by split_ifs <;> positivity) (fun a u => ?_) φ
  · simp only [Law.iid, Law.pi_prod, Law.ex_map, Law.ex_prod, ← unif_pi, Law.ex_const_mul] at tensor
    rwa [prod_ite_mem, univ_inter, prod_const] at tensor
  -- On one plaintext, the operator shifts and then subtracts the mean.
  let v (x : G × G) : ℝ := (U.prod U).ex fun e => u (x + (ownShift C' a e.2, ownShift C a e.1))
  have mean : (unif _).ex v = (unif _).ex u := ex_ex_injective _ (fun _ => add_left_injective _) u
  calc _ = (unif _).variance v := by
        refine Law.ex_congr _ fun x => congrArg (· ^ 2) ?_
        simp only [Law.ex_prod, Law.ex_const_mul, ex_kick fun x => U.ex fun e => u (x + (ownShift C' a e, 0))]
        rw [Law.ex_sub, Law.ex_const, mean, ex_ex_injective U (fun _ => add_left_injective _) u]
        simp [v, Law.ex_prod, add_assoc]
    _ = energy v - (unif _).ex u ^ 2 := by rw [Law.variance_eq, mean, energy]
    _ ≤ _ := by
        split_ifs with ha
        · rw [mem_compl, mem_union, not_or] at ha
          simp only [v, ownShift, ite_eq_right ha.1, ite_eq_right ha.2]
          linarith [hU.both_halves hβ u]
        · have : energy v ≤ energy u := energy_ex_le _ (fun _ => add_left_injective _) u
          linarith [sq_nonneg ((unif _).ex u)]

/-! ## A plaintext that is alone has a shift of its own -/

/-- A round in which only the plaintexts of `C` are shifted by `ψ`. -/
def sharedRound (g ψ : G → G) (C : Finset (Fin t)) (X : Fin t → G × G) (a : Fin t) : G × G :=
  feistelRound (if a ∈ C then g + ψ else g) (X a)

variable [DecidableEq G] (U)

theorem ex_round_eq (g : G → G) (φ : (Fin t → G × G) → ℝ) {X : Fin t → G × G} {C : Finset (Fin t)}
    (hC : (colliding fun a => (X a).2) = C) :
    ((U.iid G).ex fun ψ => φ fun a => feistelRound (g + ψ) (X a)) =
      (U.iid G).ex fun ψ => shiftRight U C φ (sharedRound g ψ C X) := by
  -- Take the shift of an entry from a separate supply if a single plaintext reads it.
  let source (y : G) : G ⊕ Fin t := if h : ∃ a, a ∉ C ∧ (X a).2 = y then .inr h.choose else .inl y
  have injective : Injective source := LeftInverse.injective (g := Sum.elim id fun a => (X a).2) fun y => by
    simp only [source]
    split_ifs with h
    exacts [h.choose_spec.2, rfl]
  have alone {a a' : Fin t} (ha : a ∉ C) (h : (X a').2 = (X a).2) : a' = a :=
    by_contra fun ne => ha (hC ▸ mem_filter.2 ⟨mem_univ _, a', ne, h⟩)
  have source_eq (a : Fin t) : source (X a).2 = if a ∈ C then .inl (X a).2 else .inr a := by
    simp only [source]
    split_ifs with h ha ha
    · exact (h.choose_spec.1 (alone h.choose_spec.1 h.choose_spec.2.symm ▸ ha)).elim
    · rw [alone ha h.choose_spec.2]
    · rfl
    · exact (h ⟨a, ha, rfl⟩).elim
  conv_lhs => rw [Law.iid, ← Law.pi_map_comp (fun _ => U) injective, Law.pi_sumElim]
  refine Law.ex_congr (U.iid G) fun ψ => Law.ex_congr (U.iid (Fin t)) fun e => congrArg φ (funext fun a => ?_)
  by_cases ha : a ∈ C <;> simp [feistelRound, sharedRound, ownShift, source_eq, ha, add_assoc]

/-- What is left of a step without the shifts of the plaintexts that are alone, and without the centring. -/
def sharedStep (g : G → G) (C : Finset (Fin t)) (φ : (Fin t → G × G) → ℝ) (X : Fin t → G × G) : ℝ :=
  if (colliding fun a => (X a).2) = C then (U.iid G).ex fun ψ => φ (sharedRound g ψ C X) else 0

variable (g g' : G → G) (C C' : Finset (Fin t)) (φ : (Fin t → G × G) → ℝ)

/-- The shifts of their own can be added to the right halves after the round, -/
theorem step_eq_shiftRight : step U g C φ = sharedStep U g C (shiftRight U C (centre φ)) :=
  funext fun _ => ite_congr rfl (ex_round_eq U g _) fun _ => rfl

/-- or to the left halves before it. -/
theorem step_eq_shiftLeft : step U g C φ = shiftLeft U C (sharedStep U g C (centre φ)) := by
  funext X
  simp only [step_eq_shiftRight, sharedStep, shiftLeft, shiftRight, Prod.snd_add, add_zero]
  split_ifs
  · rw [Law.ex_comm]
    refine Law.ex_congr _ fun e => Law.ex_congr _ fun ψ => congrArg _ (funext fun a => ?_)
    simp [sharedRound, feistelRound, add_right_comm]
  · rw [Law.ex_const]

theorem energy_sharedStep_le : energy (sharedStep U g C φ) ≤ energy φ := by
  refine le_trans (Law.ex_mono _ fun X => ?_) (energy_ex_le (U.iid G) (e := fun ψ => sharedRound g ψ C)
    (fun ψ X Y h => funext fun a => Equiv.injective _ (congrFun h a)) φ)
  rw [sharedStep]
  split_ifs
  exacts [le_rfl, by simpa using sq_nonneg _]

variable {U}

/-- Each plaintext that is alone in both of two rounds gains a factor `2β`. -/
theorem energy_two_steps (hU : Smooths U β) (hβ : 0 ≤ β) :
    energy (step U g C (step U g' C' φ)) ≤ (2 * β) ^ #(C ∪ C')ᶜ * energy φ := by
  rw [step_eq_shiftRight, step_eq_shiftLeft]
  refine (energy_sharedStep_le ..).trans ((energy_shift_centre_shift hU hβ ..).trans ?_)
  exact mul_le_mul_of_nonneg_left ((energy_sharedStep_le ..).trans (energy_centre_le φ)) (by positivity)

/-- **Few collisions give a small norm.** In `2n` rounds there are `nt` gains, and each collision spoils at most one. -/
theorem energy_term_le (hU : Smooths U β) (hβ : 0 ≤ β) (hβ1 : 2 * β ≤ 1) {s n : ℕ} (hs : s = 2 * n) (g : Fin s → G → G)
    (C : Fin s → Finset (Fin t)) : energy (term U g C φ) ≤ (2 * β) ^ (n * t - ∑ h, #(C h)) * energy φ := by
  induction n generalizing s with
  | zero => obtain rfl : s = 0 := hs; simp [term]
  | succ n ih =>
    obtain rfl : s = 2 * n + 1 + 1 := hs
    refine (energy_two_steps _ _ _ _ _ hU hβ).trans ((mul_le_mul_of_nonneg_left (ih rfl _ _) (by positivity)).trans ?_)
    rw [← mul_assoc, ← pow_add]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hβ1 ?_) (energy_nonneg φ)
    have := card_union_le (C 0) (C (Fin.succ 0))
    simp only [Fin.sum_univ_succ, card_compl, Fintype.card_fin, Fin.tail, add_mul]
    omega

end Middle

end FeistelBeyondBirthday
