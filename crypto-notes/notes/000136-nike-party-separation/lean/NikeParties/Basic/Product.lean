import Shared.Cryptography.Ideal.Adaptive

/-!
# Random functions with independent values

The fact that the paper uses "without comment": what has not been looked at can be drawn again (`IsProduct.resample`).
-/

noncomputable section

namespace NikeParties

open Cryptography

variable {ι V α β : Type}

open Classical in
/-- The function that agrees with `T` on `S`, and with `T'` elsewhere. -/
def splice (S : Set ι) (T T' : ι → V) : ι → V := S.piecewise T T'

@[simp] theorem splice_of_mem {S : Set ι} {T T' : ι → V} {p : ι} (h : p ∈ S) : splice S T T' p = T p := ite_eq_left h

@[simp] theorem splice_of_notMem {S : Set ι} {T T' : ι → V} {p : ι} (h : p ∉ S) : splice S T T' p = T' p := ite_eq_right h

/-- The values of the random function are independent. We use the form that two independent samples may exchange their
values on any set. -/
def IsProduct (μ : Law (ι → V)) : Prop :=
  ∀ S T T', μ.mass (splice S T T') * μ.mass (splice S T' T) = μ.mass T * μ.mass T'

/-- `F T` is determined by the values of `T` on the set `S T`. -/
def Determines (S : (ι → V) → Set ι) (F : (ι → V) → α) : Prop :=
  ∀ ⦃T T'⦄, (∀ p ∈ S T, T' p = T p) → F T' = F T

/-- The set `S T` is determined by the values of `T` on it, as the set of points that an algorithm reads is. -/
abbrev IsStoppingSet (S : (ι → V) → Set ι) : Prop := Determines S S

variable {μ : Law (ι → V)} {S S' : (ι → V) → Set ι} {F : (ι → V) → α}

namespace Determines

theorem splice (h : Determines S F) (T T' : ι → V) : F (splice (S T) T T') = F T := h fun _ => splice_of_mem

theorem mono (h : Determines S F) (sub : ∀ T, S T ⊆ S' T) : Determines S' F :=
  fun T _ same => h fun p hp => same p (sub T hp)

theorem comp (h : Determines S F) (g : α → β) : Determines S fun T => g (F T) := fun _ _ same => congrArg g (h same)

theorem pair {G : (ι → V) → β} (hF : Determines S F) (hG : Determines S G) : Determines S fun T => (F T, G T) :=
  fun _ _ same => Prod.ext (hF same) (hG same)

/-- First `F` is found, and then something that depends on it. -/
theorem bind {R : α → (ι → V) → Set ι} {G : α → (ι → V) → β} (hF : Determines S F) (hG : ∀ a, Determines (R a) (G a)) :
    Determines (fun T => S T ∪ R (F T) T) fun T => G (F T) T := fun T T' same => by
  dsimp only
  rw [hF fun p hp => same p (.inl hp)]
  exact hG _ fun p hp => same p (.inr hp)

end Determines

theorem IsStoppingSet.bind {R : α → (ι → V) → Set ι} (hS : IsStoppingSet S) (hF : Determines S F)
    (hR : ∀ a, IsStoppingSet (R a)) : IsStoppingSet fun T => S T ∪ R (F T) T := fun _ _ same =>
  congrArg₂ (· ∪ ·) (hS fun p hp => same p (.inl hp)) (hF.bind hR same)

/-- Prescribing some values and then some more. -/
theorem given_given {v v' : List (ι × V)} (h : Possible μ (v ++ v')) : given (given μ v) v' = given μ (v ++ v') := by
  have pos := h.pos
  simp only [given, agrees_append] at pos ⊢
  exact Law.cond_cond pos

namespace IsProduct

/-- **The values outside a stopping set can be drawn again.** -/
theorem resample (hμ : IsProduct μ) (hS : IsStoppingSet S) (φ : (ι → V) → ℝ) :
    μ.ex φ = μ.ex fun T => μ.ex fun T' => φ (splice (S T) T T') := by
  let exchange (w : (ι → V) × (ι → V)) := (splice (S w.1) w.1 w.2, splice (S w.1) w.2 w.1)
  have twice (w) : exchange (exchange w) = w := by
    simp only [exchange, hS.splice]
    refine Prod.ext (funext fun p => ?_) (funext fun p => ?_) <;> by_cases h : p ∈ S w.1 <;> simp [h]
  have same : μ.prod μ = (μ.prod μ).map exchange :=
    Law.eq_map_of_mass_equiv ⟨exchange, exchange, twice, twice⟩ fun w => by
      rw [Law.mass_prod, Law.mass_prod]
      exact hμ ..
  simpa [Law.ex_prod] using congrArg (·.ex fun w => φ w.1) same

theorem pr_resample (hμ : IsProduct μ) (hS : IsStoppingSet S) (hF : Determines S F) (E : α → (ι → V) → Prop) :
    (μ.pr fun T => E (F T) T) = μ.ex fun T => μ.pr fun T' => E (F T) (splice (S T) T T') :=
  (hμ.resample hS _).trans (μ.ex_congr fun T => μ.pr_congr fun T' => by simp only [hF.splice])

/-- A condition that concerns each value separately is kept by an exchange of values. -/
theorem _root_.NikeParties.forall_splice_iff (E : ι → V → Prop) (S : Set ι) (T T' : ι → V) :
    ((∀ p, E p (splice S T T' p)) ∧ ∀ p, E p (splice S T' T p)) ↔ (∀ p, E p (T p)) ∧ ∀ p, E p (T' p) := by
  simp only [← forall_and]
  refine forall_congr' fun p => ?_
  by_cases h : p ∈ S <;> simp [h, and_comm]

theorem _root_.NikeParties.agrees_iff {T : ι → V} {fixed : List (ι × V)} :
    Agrees T fixed ↔ ∀ p, ∀ v, (p, v) ∈ fixed → T p = v := Prod.forall

variable {fixed : List (ι × V)}

/-- The values stay independent when some of them are prescribed. -/
protected theorem given (hμ : IsProduct μ) (h : Possible μ fixed) : IsProduct (given μ fixed) := fun S T T' => by
  classical
  have both := forall_splice_iff (fun p w => ∀ v, (p, v) ∈ fixed → w = v) S T T'
  simp only [← agrees_iff] at both
  simp only [given, Law.mass_cond h.pos, ite_zero_mul_ite_zero, both, div_mul_div_comm, hμ S T T']

/-- Prescribing some values does not change the probability of an event that concerns only the others. -/
theorem pr_given (hμ : IsProduct μ) (h : Possible μ fixed) {E : (ι → V) → Prop}
    (elsewhere : ∀ T T', (∀ p, p ∉ fixed.map Prod.fst → T' p = T p) → (E T' ↔ E T)) :
    (given μ fixed).pr E = μ.pr E := by
  have apart : (μ.pr fun T => Agrees T fixed ∧ E T) = μ.pr (Agrees · fixed) * μ.pr E := by
    rw [← Law.pr_prod_and, Law.pr_prod]
    refine (hμ.resample (S := fun _ => {p | p ∈ fixed.map Prod.fst}) (fun _ _ _ => rfl) _).trans
      (μ.ex_congr fun T => μ.pr_congr fun T' => and_congr ?_ (elsewhere _ _ fun p hp => splice_of_notMem hp))
    exact forall₂_congr fun e he => by rw [splice_of_mem (by exact List.mem_map_of_mem he)]
  rw [given, Law.pr_cond h.pos, apart, mul_div_cancel_left₀ _ h.pos.ne']

end IsProduct

end NikeParties
